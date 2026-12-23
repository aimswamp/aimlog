#!/usr/bin/env python3
"""
海外AIM＆マウス界隈 集合知キュレーション＆自動アフィリエイトDB パイプライン (Phase 1)
- Reddit 3大サブレ (r/FPSAimTrainer, r/MouseReview, r/MousepadReview) から議論スレを厳選収集
- Gemini API (gemini-4-hydrogen / gemini-3.8-flash) で集合知まとめ・登場デバイス評判・X投稿文・ショート動画台本を一括生成
- Amazon直 / 楽天 / もしもアフィリエイトの検索リンク自動生成 ＋ 商品マスター表キャッシュ解決
- Googleスプレッドシート連携 (GAS Webhook または ローカルJSON/CSV)
- 特化型Webサイト＆「海外Reddit話題度ランキング」静的HTML出力 + Xツリー投稿
"""

from __future__ import annotations

import base64
import csv
import datetime as dt
import hashlib
import hmac
import html
import json
import os
import secrets
import shutil
import sys
import time
import urllib.error
import urllib.parse
import urllib.request
import xml.etree.ElementTree as ET
from collections import Counter
from pathlib import Path
from typing import Any

# --- 定数・設定 ---
SUBREDDITS = ["FPSAimTrainer", "MouseReview", "MousepadReview"]
MIN_COMMENTS = 15
MAX_DRAFTS_PER_RUN = 5
# Reddit公式ガイドライン準拠のBot形式User-Agent（Mozilla偽装によるFastly 403 Blockedを回避）
USER_AGENT = "windows:com.svngs.aimcurator:v1.1.0 (by /u/aimcurator_jp)"
GEMINI_MODEL = "gemini-4-hydrogen"

DATA_DIR = Path("data")
ARTICLES_FILE = DATA_DIR / "articles.json"
PRODUCTS_FILE = DATA_DIR / "products.csv"
GLOSSARY_FILE = DATA_DIR / "glossary.csv"
OGP_ASSETS_DIR = Path("assets") / "ogp"
DIST_DIR = Path("dist")
X_POSTER_FILE = Path("x_poster.html")
ENV_FILE = Path(".env")


def load_dotenv(env_path: Path = ENV_FILE) -> None:
    """外部ライブラリ不要でプロジェクト直下の `.env` ファイルを読み込み環境変数に反映する。"""
    if not env_path.exists():
        return
    for raw_line in env_path.read_text(encoding="utf-8").splitlines():
        line = raw_line.strip()
        if not line or line.startswith("#") or "=" not in line:
            continue
        key, _, val = line.partition("=")
        key = key.strip()
        val = val.strip().strip("'").strip('"')
        if key and key not in os.environ:
            os.environ[key] = val


# ============================================================================
# 1. アフィリエイトリンク解決エンジン（Amazon直 / 楽天 / もしも 両対応）
# ============================================================================

import re

# 海外表記 → 日本国内Amazon/楽天でヒットしやすい表記への正規化ルール
JP_NAME_RULES: list[tuple[re.Pattern[str], str]] = [
    (re.compile(r"\bLogitech\b", re.IGNORECASE | re.ASCII), "Logicool"),
    (re.compile(r"\bG\s*Pro\s*(?:X\s*)?Superlight\s*2\b", re.IGNORECASE | re.ASCII), "G PRO X SUPERLIGHT 2"),
    (re.compile(r"\bG\s*Pro\s*X\s*Superlight\b", re.IGNORECASE | re.ASCII), "G PRO X SUPERLIGHT"),
    (re.compile(r"\bArtisan\s+Raiden\b", re.IGNORECASE | re.ASCII), "ARTISAN 雷電"),
    (re.compile(r"\bArtisan\s+Zero\b", re.IGNORECASE | re.ASCII), "ARTISAN 零"),
    (re.compile(r"\bArtisan\s+(?:Hayate\s*)?Otsu\b", re.IGNORECASE | re.ASCII), "ARTISAN 疾風乙"),
    (re.compile(r"\bArtisan\s+Hien\b", re.IGNORECASE | re.ASCII), "ARTISAN 飛燕"),
    (re.compile(r"\bArtisan\s+(?:Type[-\s]*99\b|99式+|99\b(?!式))", re.IGNORECASE | re.ASCII), "ARTISAN 99式"),
    (re.compile(r"\bArtisan\s+(?:Key[-\s]*83|結\s*83|キ\s*83)\b", re.IGNORECASE | re.ASCII), "ARTISAN キ83"),
    (re.compile(r"\bXraypad\b", re.IGNORECASE | re.ASCII), "X-raypad"),
]


def normalize_product_name_jp(name: str) -> str:
    """海外表記のデバイス名を日本のAmazon/楽天で検索・成約しやすい名称に正規化する。"""
    cleaned = name.strip()
    for pattern, repl in JP_NAME_RULES:
        cleaned = pattern.sub(repl, cleaned)
    # "Logicool Logicool" のような重複を防止
    cleaned = re.sub(r"\b(Logicool)\s+\1\b", r"\1", cleaned, flags=re.IGNORECASE)
    return cleaned


# 表記統一辞書（data/glossary.csv）が無い場合の最低限フォールバックルール
JA_TERM_FIX_RULES: list[tuple[re.Pattern[str], str]] = [
    (re.compile(r"ローシノ（ローシノ・ローセンシ）"), "ローセンシ"),
    (re.compile(r"ロー(?:シノ|シロ|シモ|シアン(?:ダー)?|シックス(?:ピード)?)"), "ローセンシ"),
    (re.compile(r"ハイ(?:シノ|シロ|シモ|シアン(?:ダー)?|シックス(?:ピード)?)"), "ハイセンシ"),
    (re.compile(r"ミドル(?:シノ|シロ|シモ|シアン(?:ダー)?|シックス(?:ピード)?)"), "ミドルセンシ"),
    (re.compile(r"ゲーemicマウス"), "ゲーミングマウス"),
]

_GLOSSARY_CACHE: dict[str, tuple[float, list[tuple[re.Pattern[str], str, str, str]]]] = {}
_URL_PROTECT_RE = re.compile(r"https?://[^\s<>\"'\)\]）]+")


def load_glossary_rules(
    csv_path: Path = GLOSSARY_FILE,
) -> list[tuple[re.Pattern[str], str, str, str]]:
    """
    表記統一辞書 CSV (`data/glossary.csv`) を読み込み、
    `(compiled_regex, replacement, category, prompt_hint)` の一覧を返す。
    ファイル更新時刻 (mtime) を見て自動再読込するため、編集後すぐ反映される。
    """
    if not csv_path.exists():
        return [(pat, repl, "typo", "") for pat, repl in JA_TERM_FIX_RULES]

    key = str(csv_path.resolve())
    try:
        mtime = csv_path.stat().st_mtime
    except OSError:
        mtime = 0.0

    cached = _GLOSSARY_CACHE.get(key)
    if cached and cached[0] == mtime:
        return cached[1]

    loaded: list[tuple[re.Pattern[str], str, str, str]] = []
    with csv_path.open("r", encoding="utf-8-sig", newline="") as f:
        for row_num, row in enumerate(csv.DictReader(f), start=2):
            pat_raw = (row.get("pattern") or "").strip()
            if not pat_raw or pat_raw.startswith("#"):
                continue
            repl = row.get("replacement") if row.get("replacement") is not None else ""
            category = (row.get("category") or "general").strip()
            is_regex = (row.get("is_regex") or "").strip().lower() in ("true", "1", "yes")
            prompt_hint = (row.get("prompt_hint") or "").strip()
            try:
                # 日本語文字（助詞の「の」「を」等）が隣接しても \b が英語単語境界として機能するよう re.ASCII を指定
                compiled = re.compile(pat_raw if is_regex else re.escape(pat_raw), re.ASCII)
            except re.error as e:
                print(
                    f"[WARN] glossary.csv {row_num}行目の正規表現が無効のためスキップしました ({pat_raw}): {e}",
                    file=sys.stderr,
                )
                continue
            loaded.append((compiled, repl, category, prompt_hint))

    if not loaded:
        loaded = [(pat, repl, "typo", "") for pat, repl in JA_TERM_FIX_RULES]

    _GLOSSARY_CACHE[key] = (mtime, loaded)
    return loaded


def build_glossary_prompt_section(csv_path: Path = GLOSSARY_FILE) -> str:
    """
    `data/glossary.csv` の `prompt_hint` 列から、Gemini翻訳プロンプトへ注入する
    「表記統一ガイドライン」テキストを自動生成する。
    """
    hints: list[str] = []
    seen: set[str] = set()
    for _, _, _, hint in load_glossary_rules(csv_path):
        if hint and hint not in seen:
            seen.add(hint)
            hints.append(f"- {hint}")
    if not hints:
        return ""
    return "【表記統一ガイドライン（必ず厳守）】:\n" + "\n".join(hints)


def clean_ja_terminology(text: Any, csv_path: Path = GLOSSARY_FILE) -> Any:
    """
    日本語テキストに表記統一辞書 (`data/glossary.csv`) を適用する。
    本文中のURL (`https://...`) は一時退避して保護するためリンクを破壊しない。
    """
    if not isinstance(text, str) or not text:
        return text

    rules = load_glossary_rules(csv_path)
    protected_urls: list[str] = []

    def _stash_url(m: re.Match[str]) -> str:
        u = m.group(0)
        # 記事本文内に直貼りされた Overclock.net / Blur Busters の生URLは隠蔽ルールへ通す
        if re.search(r"(?:overclock\.net|blurbusters\.com)", u, re.IGNORECASE):
            return u
        protected_urls.append(u)
        return f"\x00URL{len(protected_urls) - 1}\x00"

    work = _URL_PROTECT_RE.sub(_stash_url, text)
    for pat, repl, _, _ in rules:
        work = pat.sub(repl, work)

    for idx, u in enumerate(protected_urls):
        work = work.replace(f"\x00URL{idx}\x00", u)
    return work


def clean_article_terminology(article: dict[str, Any], csv_path: Path = GLOSSARY_FILE) -> dict[str, Any]:
    """
    記事オブジェクトの日本語フィールドおよびデバイス名のみに表記統一辞書を適用する。
    英語原文 (`title_en`, `selftext_en`, `body_en`, `comments`) やURL類は一切変更しない。
    """
    if not isinstance(article, dict):
        return article

    for k in ("title_ja", "hook_ja", "op_post_ja", "detailed_analysis_ja", "x_main_post", "x_reply_post"):
        if isinstance(article.get(k), str):
            article[k] = clean_ja_terminology(article[k], csv_path)

    if isinstance(article.get("consensus_points"), list):
        article["consensus_points"] = [
            clean_ja_terminology(c, csv_path) if isinstance(c, str) else c
            for c in article["consensus_points"]
        ]

    if isinstance(article.get("comment_tree"), list):
        for node in article["comment_tree"]:
            if isinstance(node, dict) and isinstance(node.get("body_ja"), str):
                node["body_ja"] = clean_ja_terminology(node["body_ja"], csv_path)

    if isinstance(article.get("dialogue"), list):
        for d in article["dialogue"]:
            if isinstance(d, dict) and isinstance(d.get("text"), str):
                d["text"] = clean_ja_terminology(d["text"], csv_path)

    if isinstance(article.get("devices"), list):
        for dev in article["devices"]:
            if isinstance(dev, dict):
                if isinstance(dev.get("name"), str):
                    dev["name"] = normalize_product_name_jp(clean_ja_terminology(dev["name"], csv_path))
                if isinstance(dev.get("comment_ja"), str):
                    dev["comment_ja"] = clean_ja_terminology(dev["comment_ja"], csv_path)

    if isinstance(article.get("short_script"), list):
        for line in article["short_script"]:
            if isinstance(line, dict):
                if isinstance(line.get("text"), str):
                    line["text"] = clean_ja_terminology(line["text"], csv_path)
                if isinstance(line.get("caption"), str):
                    line["caption"] = clean_ja_terminology(line["caption"], csv_path)

    if article.get("x_main_post") and article.get("article_url"):
        article["x_intent_url"] = build_x_intent_url(str(article["x_main_post"]), str(article["article_url"]))

    return article


def load_product_master(csv_path: Path = PRODUCTS_FILE) -> dict[str, dict[str, str]]:
    """商品マスター表（CSV）を読み込む。キーは小文字正規化した製品名。"""
    master: dict[str, dict[str, str]] = {}
    if not csv_path.exists():
        return master
    with csv_path.open("r", encoding="utf-8-sig", newline="") as f:
        for row in csv.DictReader(f):
            name = (row.get("name") or "").strip()
            if name:
                master[name.lower()] = row
    return master


def build_affiliate_urls(
    product_name: str,
    master: dict[str, dict[str, str]] | None = None,
    env: dict[str, str] | None = None,
) -> dict[str, str]:
    """
    製品名からAmazon・楽天のアフィリエイトURLを生成する。
    1. 商品マスター表に個別URLが登録されていればそれを優先使用
    2. 未登録なら、API審査不要で初日から使える「製品名検索アフィリエイトURL」を自動生成
       - Amazonアソシエイト直 (AMAZON_ASSOC_TAG)
       - 楽天アフィリエイト直 (RAKUTEN_AFFILIATE_ID)
       - もしもアフィリエイト経由 (MOSHIMO_AMAZON_AID / MOSHIMO_RAKUTEN_AID)
    """
    cfg = env if env is not None else os.environ
    norm_name = normalize_product_name_jp(product_name)
    master_row = (master or {}).get(norm_name.lower(), {}) or (master or {}).get(product_name.strip().lower(), {})

    # 検索キーワード（日本国内のECでヒットしやすい正規化済み製品名）
    q_encoded = urllib.parse.quote_plus(norm_name)
    amazon_search_raw = f"https://www.amazon.co.jp/s?k={q_encoded}"
    rakuten_search_raw = f"https://search.rakuten.co.jp/search/mall/{urllib.parse.quote(norm_name)}/"

    # 1. Amazon URLの決定
    custom_amazon = (master_row.get("amazon_url") or "").strip()
    amazon_tag = (cfg.get("AMAZON_ASSOC_TAG") or "").strip()
    moshimo_amzn_aid = (cfg.get("MOSHIMO_AMAZON_AID") or "").strip()

    if custom_amazon:
        base_amzn = custom_amazon
    else:
        base_amzn = amazon_search_raw

    if moshimo_amzn_aid:
        # もしもアフィリエイト経由のAmazonリンク形式
        amazon_url = (
            f"https://af.moshimo.com/af/c/click?a_id={urllib.parse.quote(moshimo_amzn_aid)}"
            f"&p_id=170&pc_id=185&pl_id=4062&url={urllib.parse.quote(base_amzn, safe='')}"
        )
    elif amazon_tag:
        sep = "&" if "?" in base_amzn else "?"
        amazon_url = f"{base_amzn}{sep}tag={urllib.parse.quote(amazon_tag)}"
    else:
        amazon_url = base_amzn

    # 2. 楽天 URLの決定
    custom_rakuten = (master_row.get("rakuten_url") or "").strip()
    rakuten_id = (cfg.get("RAKUTEN_AFFILIATE_ID") or "").strip()
    moshimo_rakuten_aid = (cfg.get("MOSHIMO_RAKUTEN_AID") or "").strip()

    base_rktn = custom_rakuten if custom_rakuten else rakuten_search_raw

    if moshimo_rakuten_aid:
        # もしもアフィリエイト経由の楽天リンク形式
        rakuten_url = (
            f"https://af.moshimo.com/af/c/click?a_id={urllib.parse.quote(moshimo_rakuten_aid)}"
            f"&p_id=54&pc_id=54&pl_id=616&url={urllib.parse.quote(base_rktn, safe='')}"
        )
    elif rakuten_id:
        rakuten_url = (
            f"https://hb.afl.rakuten.co.jp/hgc/{urllib.parse.quote(rakuten_id)}/"
            f"?pc={urllib.parse.quote(base_rktn, safe='')}"
        )
    else:
        rakuten_url = base_rktn

    return {
        "amazon_url": amazon_url,
        "rakuten_url": rakuten_url,
    }


# ============================================================================
# 2. Reddit スレッド収集＆フィルタリング
# ============================================================================

def is_meaningful_thread(post: dict[str, Any], min_comments: int = MIN_COMMENTS) -> bool:
    """
    単なる「新しいマウス買った！（写真1枚のみ）」の自慢スレや固定メタスレを除外し、
    議論・質問・比較・レビュー・エイム理論が盛り上がっているスレッドのみを通す。
    """
    if post.get("stickied") or post.get("over_18"):
        return False
    num_comments = int(post.get("num_comments") or 0)
    if num_comments < min_comments:
        return False

    selftext = (post.get("selftext") or "").strip()
    is_self = bool(post.get("is_self"))
    # 画像直リンク等で本文が短すぎる投稿は、コメント数が非常に多い議論（40件以上）でない限り除外
    if not is_self and len(selftext) < 40 and num_comments < 40:
        return False
    return True


def fetch_json(url: str) -> Any:
    """
    Reddit等からJSONを取得する共通ヘルパー。
    1. Reddit規約準拠のUser-Agentで urllib から取得
    2. ブロック時やHTML応答時は OS標準の curl で再試行
    """
    headers = {
        "User-Agent": USER_AGENT,
        "Accept": "application/json",
    }
    first_err_desc = ""
    try:
        req = urllib.request.Request(url, headers=headers)
        with urllib.request.urlopen(req, timeout=20) as resp:
            raw = resp.read().decode("utf-8", errors="replace").strip()
            if raw.startswith("{") or raw.startswith("["):
                return json.loads(raw)
            first_err_desc = f"非JSON応答 ({len(raw)}B)"
    except urllib.error.HTTPError as e:
        first_err_desc = f"HTTP {e.code} {e.reason or ''}".strip()
        if e.code not in (403, 429):
            raise
    except Exception as e:
        first_err_desc = f"{type(e).__name__}: {e}"

    # フォールバック: OS標準の curl コマンド経由で取得
    import subprocess
    cmd = [
        "curl",
        "-sL",
        "--max-time", "20",
        "-A", USER_AGENT,
        "-H", "Accept: application/json",
        url,
    ]
    proc = subprocess.run(cmd, capture_output=True, text=True, encoding="utf-8", errors="replace")
    out = (proc.stdout or "").strip()
    if proc.returncode == 0 and (out.startswith("{") or out.startswith("[")):
        return json.loads(out)
    detail = f" [{first_err_desc}]" if first_err_desc else ""
    raise RuntimeError(f"JSON取得失敗{detail} ({url})")


def _extract_comment_tree(raw_data: Any, max_comments: int = 35) -> list[dict[str, Any]]:
    """
    Reddit本体・Arctic Shift (tree / search) のJSON構造から、
    実際の親子関係 (id, parent_id)・投稿者名 (author)・フレア (flair)・スレ主判定 (is_op)・スコアを保った
    コメントツリー配列を抽出する（水増し・捏造なしの100%実在コメントのみ）。
    """
    nodes: list[dict[str, Any]] = []
    seen_ids: set[str] = set()

    def _walk(node: Any) -> None:
        if len(nodes) >= max_comments:
            return
        if isinstance(node, list):
            for item in node:
                _walk(item)
        elif isinstance(node, dict):
            # Reddit T1 comment object の判定
            is_t1 = (node.get("kind") == "t1" and isinstance(node.get("data"), dict))
            d = node["data"] if is_t1 else node

            if isinstance(d, dict) and "body" in d and "id" in d:
                cid = str(d.get("id") or "").strip()
                body = (d.get("body") or "").strip()
                # 削除済みや画像URL単体のコメントは除外し、通常の短文リプライはすべて保持する
                is_pure_image = body.startswith("https://preview.redd.it/") and "\n" not in body and " " not in body
                if cid and cid not in seen_ids and body and body not in ("[deleted]", "[removed]") and not is_pure_image:
                    seen_ids.add(cid)
                    raw_parent = str(d.get("parent_id") or "").strip()
                    parent_id = raw_parent[3:] if raw_parent.startswith("t1_") else None
                    author = str(d.get("author") or "redditor").strip()
                    flair = str(d.get("author_flair_text") or "").strip()
                    # リッチテキスト配列からフレア文字列を補完
                    if not flair and isinstance(d.get("author_flair_richtext"), list):
                        flair = " ".join(
                            str(part.get("t") or "").strip()
                            for part in d["author_flair_richtext"]
                            if isinstance(part, dict) and part.get("t")
                        ).strip()
                    nodes.append({
                        "id": cid,
                        "parent_id": parent_id,
                        "author": author,
                        "flair": flair,
                        "is_op": bool(d.get("is_submitter")),
                        "score": int(d.get("score") if d.get("score") is not None else 1),
                        "body_en": _truncate_cleanly(body, 4000),
                    })

            # 子要素の走査
            if is_t1:
                replies = d.get("replies")
                if isinstance(replies, dict):
                    _walk(replies)
                elif isinstance(replies, list):
                    _walk(replies)
            else:
                for key in ("data", "children", "comments", "replies"):
                    if key in node and isinstance(node[key], (dict, list)):
                        _walk(node[key])

    if isinstance(raw_data, list) and len(raw_data) == 2 and isinstance(raw_data[1], dict):
        _walk(raw_data[1])
    else:
        _walk(raw_data)

    # 親コメントが抽出範囲外または削除済みの場合はトップレベル (parent_id=None) に正規化し、階層 depth を計算
    id_map = {n["id"]: n for n in nodes}
    for n in nodes:
        pid = n.get("parent_id")
        if pid and pid not in id_map:
            n["parent_id"] = None
    for n in nodes:
        depth = 0
        curr_p = n.get("parent_id")
        visited: set[str] = set()
        while curr_p and curr_p in id_map and curr_p not in visited and depth < 6:
            visited.add(curr_p)
            depth += 1
            curr_p = id_map[curr_p].get("parent_id")
        n["depth"] = depth

    return _anonymize_comment_tree(nodes)


def _anonymize_comment_tree(nodes: list[dict[str, Any]]) -> list[dict[str, Any]]:
    """
    トラブル防止のため、実在のRedditユーザー名をスレッド内で一貫した匿名表記
    （スレ主は『スレ主』、他ユーザーは登場順に『海外ユーザー1』『海外ユーザー2』…）へ変換する。
    """
    anon_map: dict[str, str] = {}
    counter = 1
    out: list[dict[str, Any]] = []
    for n in nodes:
        raw_au = str(n.get("author") or "anonymous").removeprefix("u/").strip()
        is_op = bool(n.get("is_op")) or raw_au in ("スレ主", "OP", "OriginalPoster")
        if is_op:
            anon_name = "スレ主"
        elif re.match(r"^海外ユーザー\d+$", raw_au):
            anon_name = raw_au
        else:
            if raw_au not in anon_map:
                anon_map[raw_au] = f"海外ユーザー{counter}"
                counter += 1
            anon_name = anon_map[raw_au]
        out.append({
            **n,
            "author": anon_name,
            "is_op": is_op,
        })
    return out


def _truncate_cleanly(text: str, max_chars: int) -> str:
    """長文を上限文字数で切る際、単語の途中でぶつ切りにせず段落・文末境界で自然に丸める。"""
    t = (text or "").strip()
    if len(t) <= max_chars:
        return t
    cut = t[:max_chars]
    # なるべく段落境界または文末（. ! ? 改行）で切る
    for sep in ("\n\n", "\n", ". ", "! ", "? "):
        idx = cut.rfind(sep)
        if idx >= int(max_chars * 0.65):
            return cut[: idx + (0 if sep.startswith("\n") else 1)].rstrip()
    sp = cut.rfind(" ")
    if sp >= int(max_chars * 0.8):
        return cut[:sp].rstrip()
    return cut.rstrip()


def _extract_comment_list(raw_data: Any) -> list[str]:
    """後方互換用のテキストリスト抽出ヘルパー。"""
    tree = _extract_comment_tree(raw_data, max_comments=35)
    return [f"[+{c['score']}] {_truncate_cleanly(c['body_en'], 1200)}" for c in tree]


def _is_video_url(u: str) -> bool:
    """URLが動画リンク（v.redd.it / YouTube / Streamable / mp4等）かどうかを判定する。"""
    low = u.lower()
    return (
        "v.redd.it/" in low
        or "packaged-media.redd.it/" in low
        or "youtube.com/watch" in low
        or "youtu.be/" in low
        or "streamable.com/" in low
        or bool(re.search(r"\.(?:mp4|webm|mov)(?:\?.*)?$", low))
    )


def _extract_post_image_urls(post: dict[str, Any]) -> list[str]:
    """スレ主が投稿に添付した画像・動画（単一画像・Reddit動画・ギャラリー・本文内メディアURL）を抽出する。"""
    urls: list[str] = []

    def _add(u: str) -> None:
        clean_u = html.unescape(str(u or "").strip())
        if clean_u and clean_u.startswith("http") and clean_u not in urls:
            urls.append(clean_u)

    # 1. ギャラリー投稿 (media_metadata)
    media_meta = post.get("media_metadata")
    if isinstance(media_meta, dict) and media_meta:
        gallery_items = (post.get("gallery_data") or {}).get("items") if isinstance(post.get("gallery_data"), dict) else None
        ordered_ids: list[str] = []
        if isinstance(gallery_items, list):
            for g in gallery_items:
                if isinstance(g, dict) and g.get("media_id"):
                    ordered_ids.append(str(g["media_id"]))
        for mid in list(ordered_ids) + [k for k in media_meta.keys() if k not in ordered_ids]:
            m_obj = media_meta.get(mid)
            if not isinstance(m_obj, dict):
                continue
            s_obj = m_obj.get("s")
            if isinstance(s_obj, dict):
                img_u = s_obj.get("u") or s_obj.get("gif") or s_obj.get("mp4")
                if img_u:
                    m_ext = str(m_obj.get("m") or "image/jpeg").split("/")[-1]
                    if "i.redd.it/" in str(img_u) or "v.redd.it/" in str(img_u):
                        _add(str(img_u))
                    elif mid:
                        ext = "jpg" if m_ext == "jpg" else ("png" if m_ext == "png" else "jpeg")
                        _add(f"https://i.redd.it/{mid}.{ext}")

    # 2. 単一画像・動画リンク (post["url"] / is_video)
    post_url = str(post.get("url") or "").strip()
    post_hint = str(post.get("post_hint") or "").strip()
    is_video = bool(post.get("is_video"))
    if post_url and (
        post_hint in ("image", "hosted:video", "rich:video")
        or is_video
        or re.search(r"\.(?:jpg|jpeg|png|webp|gif|mp4|webm)(?:\?.*)?$", post_url, re.IGNORECASE)
        or post_url.startswith("https://i.redd.it/")
        or post_url.startswith("https://v.redd.it/")
        or post_url.startswith("https://i.imgur.com/")
        or "youtube.com/watch" in post_url
        or "youtu.be/" in post_url
        or "streamable.com/" in post_url
    ):
        _add(post_url)
    elif is_video:
        media_obj = post.get("media") or post.get("secure_media") or {}
        if isinstance(media_obj, dict) and isinstance(media_obj.get("reddit_video"), dict):
            rv = media_obj["reddit_video"]
            if rv.get("fallback_url"):
                _add(str(rv["fallback_url"]))

    # 3. 本文 (selftext) 内の直画像・動画URL
    selftext = str(post.get("selftext") or post.get("selftext_en") or "")
    for m in re.finditer(
        r"https?://(?:i\.redd\.it|v\.redd\.it|preview\.redd\.it|i\.imgur\.com|(?:www\.)?youtube\.com/watch|youtu\.be|streamable\.com)/[^\s\)\]\>\"']+",
        selftext,
    ):
        _add(m.group(0))

    return urls


def fetch_thread_comment_tree(sub: str, post_id: str, max_comments: int = 35) -> list[dict[str, Any]]:
    """指定スレッドIDの実際のコメントツリーをRedditまたはArctic Shiftから取得する。"""
    urls = [
        f"https://arctic-shift.photon-reddit.com/api/comments/tree?link_id=t3_{urllib.parse.quote(post_id)}&limit=100",
        f"https://www.reddit.com/r/{urllib.parse.quote(sub)}/comments/{urllib.parse.quote(post_id)}.json?limit=80&sort=top&raw_json=1",
        f"https://arctic-shift.photon-reddit.com/api/comments/search?link_id=t3_{urllib.parse.quote(post_id)}&limit=80",
    ]
    for c_url in urls:
        try:
            c_data = fetch_json(c_url)
            tree = _extract_comment_tree(c_data, max_comments=max_comments)
            if tree:
                return tree
        except Exception:
            continue
    return []


def _fetch_arctic_shift_threads(sub: str, existing_ids: set[str], needed: int) -> list[dict[str, Any]]:
    """
    Reddit本体が403を返す場合の公式ミラーアーカイブ (Arctic Shift API) フォールバック。
    ※Arctic Shiftでは直近投稿の `num_comments` スナップショットが 0 になる仕様があるため、
      本文のあるディスカッション投稿を対象にコメントAPIを直接引いて判定する。
    """
    results: list[dict[str, Any]] = []
    listing: dict[str, Any] = {}
    # 議論が成熟している1〜3日前のスレッドおよび最新スレッドを順に走査
    posts_pool: list[dict[str, Any]] = []
    as_errors: list[str] = []
    for query_suffix in (
        f"?subreddit={urllib.parse.quote(sub)}&before=1d&limit=15",
        f"?subreddit={urllib.parse.quote(sub)}&before=2d&limit=15",
        f"?subreddit={urllib.parse.quote(sub)}&limit=15",
    ):
        try:
            listing = fetch_json(f"https://arctic-shift.photon-reddit.com/api/posts/search{query_suffix}")
            rows = listing.get("data") if isinstance(listing, dict) else []
            if isinstance(rows, list) and rows:
                posts_pool.extend(rows)
                if len(posts_pool) >= 15:
                    break
        except urllib.error.HTTPError as e:
            err_msg = f"HTTP {e.code}"
            as_errors.append(err_msg)
            print(f"[WARN] Arctic Shift APIエラー (r/{sub}, {query_suffix}): {err_msg}", file=sys.stderr)
            # 530(オリジン停止)など明確なサーバーダウン時は同サブレの無駄な連打を避けて即切り上げる
            if e.code in (502, 503, 504, 520, 521, 522, 523, 524, 530):
                break
            time.sleep(1.0)
        except Exception as e:
            err_msg = f"{type(e).__name__}: {e}"
            as_errors.append(err_msg)
            print(f"[WARN] Arctic Shift APIエラー (r/{sub}, {query_suffix}): {err_msg}", file=sys.stderr)
            time.sleep(1.0)

    if not posts_pool and as_errors:
        print(
            f"[WARN] Arctic Shift から r/{sub} のスレッドを取得できませんでした ({', '.join(as_errors)})",
            file=sys.stderr,
        )
        return results

    for post in posts_pool:
        if len(results) >= needed:
            break
        post_id = str(post.get("id") or "").strip()
        if not post_id or post_id in existing_ids:
            continue
        existing_ids.add(post_id)
        if post.get("stickied") or post.get("over_18"):
            continue
        selftext = (post.get("selftext") or "").strip()
        if selftext in ("[deleted]", "[removed]"):
            selftext = ""
        image_urls = _extract_post_image_urls(post)
        # 本文30文字以上、または添付画像・動画があるスレッドを対象にする
        if len(selftext) < 30 and not image_urls:
            continue

        # コメントツリー取得（t3_ プレフィックス付き link_id で tree / search を試行）
        comment_tree = fetch_thread_comment_tree(sub, post_id, max_comments=32)
        if len(comment_tree) < 4:
            continue

        top_comments = [f"[+{c['score']}] {_truncate_cleanly(c['body_en'], 1200)}" for c in comment_tree]
        permalink = post.get("permalink") or f"/r/{sub}/comments/{post_id}/"
        results.append({
            "id": post_id,
            "subreddit": sub,
            "op_author": "スレ主",
            "op_flair": str(post.get("author_flair_text") or "").strip(),
            "title_en": post.get("title", ""),
            "selftext_en": _truncate_cleanly(selftext, 12000),
            "image_urls": image_urls,
            "score": int(post.get("score") or 0),
            "num_comments": max(int(post.get("num_comments") or 0), len(comment_tree)),
            "permalink": f"https://www.reddit.com{permalink}",
            "comments": top_comments[:32],
            "comment_tree": comment_tree,
        })
        print(f"[INFO] ミラーから良スレ発見: [r/{sub}] {post.get('title', '')[:55]} (実コメント{len(comment_tree)}件)")
        time.sleep(0.8)
    return results


# --- 外部フォーラム公式RSSフォールバック（Overclock.net マウス板 / Blur Busters フォーラム） ---

OVERCLOCK_NET_MICE_RSS = "https://www.overclock.net/forums/mice.375/index.rss"
BLURBUSTERS_FEEDS = (
    "https://forums.blurbusters.com/feed.php?f=10",         # Input Lag / Display Lag / Network Lag
    "https://forums.blurbusters.com/feed.php?mode=topics",  # アクティブトピック全般（関連語フィルタ併用）
)
_BLURBUSTERS_RELEVANCE_RE = re.compile(
    r"\b(?:mouse|mice|mousepad|skates?|polling|4000hz|8000hz|4khz|8khz|dpi|sensor|"
    r"aim(?:ing|bot|lab|labs)?|kovaak|voltaic|sensitivity|input\s*lag|click\s*latency|"
    r"floaty|desync|valorant|cs2|apex|overwatch|fps|micro\s*adjust|tracking)\b",
    re.IGNORECASE,
)
_MOUSEPAD_TOPIC_RE = re.compile(
    r"\b(?:mousepad|mouse\s*pad|glass\s*pad|glasspad|skates?|mouse\s*feet|ptfe|"
    r"artisan|wallhack|skypad|qck|saturn|hayate|hien|raiden|type-99|key-83)\b",
    re.IGNORECASE,
)
_AIM_TOPIC_RE = re.compile(
    r"\b(?:aim(?:ing|labs?)?|kovaak|voltaic|sensitivity|cm/360|input\s*lag|latency|"
    r"desync|tracking|flick|straf|crosshair|valorant|cs2|apex|overwatch)\b",
    re.IGNORECASE,
)


def _fetch_text(url: str, timeout: int = 15) -> str:
    """公開RSS/AtomフィードおよびフォーラムスレッドHTMLを取得する共通ヘルパー。"""
    req = urllib.request.Request(
        url,
        headers={
            "User-Agent": USER_AGENT,
            "Accept": "application/rss+xml, application/atom+xml, application/xml, text/html;q=0.9, */*;q=0.8",
        },
    )
    with urllib.request.urlopen(req, timeout=timeout) as resp:
        return resp.read().decode("utf-8", errors="replace")


def _html_to_clean_forum_text(raw_html: str, strip_quotes: bool = True) -> str:
    """XenForo / phpBB の投稿HTMLから引用ブロックやフッターを除いた読みやすいプレーンテキストを返す。"""
    s = str(raw_html or "")
    if not s:
        return ""
    # phpBB Atomフィード末尾の統計フッター（<p>Statistics: Posted by ...</p> 等）を除去
    s = re.sub(r"<p>\s*Statistics:\s*Posted by.*?</p>", "", s, flags=re.IGNORECASE | re.S)
    if strip_quotes:
        no_q = re.sub(r"<blockquote\b[^>]*>.*?</blockquote>", " ", s, flags=re.IGNORECASE | re.S)
        no_q_check = re.sub(r"<[^>]+>", " ", no_q)
        if re.sub(r"\s+", "", html.unescape(no_q_check)):
            s = no_q
    s = re.sub(r"<script\b[^>]*>.*?</script>", " ", s, flags=re.IGNORECASE | re.S)
    s = re.sub(r"<style\b[^>]*>.*?</style>", " ", s, flags=re.IGNORECASE | re.S)
    s = re.sub(r"<br\s*/?>", "\n", s, flags=re.IGNORECASE)
    s = re.sub(r"</(?:p|div|li|h[1-6]|tr)>", "\n", s, flags=re.IGNORECASE)
    s = re.sub(r"<[^>]+>", " ", s)
    s = html.unescape(s)
    # プレーンテキストに残った phpBB 統計行も念のため除去
    s = re.sub(r"\n*\s*Statistics:\s*Posted by.*$", "", s, flags=re.IGNORECASE | re.S)
    lines = [re.sub(r"[ \t]+", " ", ln).strip() for ln in s.splitlines()]
    cleaned = "\n".join(ln for ln in lines if ln)
    return cleaned.strip()


def _classify_forum_subreddit(title: str, body: str, default_sub: str = "MouseReview") -> str:
    """外部フォーラムスレッドを既存の3カテゴリ（MouseReview / MousepadReview / FPSAimTrainer）へ振り分ける。"""
    combined = f"{title}\n{body[:600]}"
    pad_hits = len(_MOUSEPAD_TOPIC_RE.findall(combined))
    aim_hits = len(_AIM_TOPIC_RE.findall(combined))
    if pad_hits >= 2 or (pad_hits >= 1 and default_sub == "MouseReview" and "mousepad" in combined.lower()):
        return "MousepadReview"
    if default_sub == "FPSAimTrainer" and aim_hits >= 1:
        return "FPSAimTrainer"
    return default_sub


def _parse_overclock_net_posts(
    thread_html: str,
    op_author: str,
    op_text: str,
    max_comments: int = 32,
) -> list[dict[str, Any]]:
    """Overclock.net (XenForo) スレッドHTMLから返信コメント一覧を抽出し匿名化ツリー化する。"""
    nodes: list[dict[str, Any]] = []
    seen_ids: set[str] = set()
    op_norm = re.sub(r"\s+", "", (op_text or "")[:60]).lower()
    op_author_low = (op_author or "").strip().lower()

    article_pat = re.compile(
        r'<article\b([^>]*data-content="post-(\d+)"[^>]*)>(.*?)</article>',
        re.IGNORECASE | re.S,
    )
    for m in article_pat.finditer(thread_html):
        if len(nodes) >= max_comments:
            break
        open_attrs, post_num, block = m.group(1), m.group(2), m.group(3)
        if post_num in seen_ids:
            continue
        m_auth = re.search(r'data-author="([^"]+)"', open_attrs, re.IGNORECASE)
        author = html.unescape(m_auth.group(1)).strip() if m_auth else f"member_{post_num}"

        m_bb = re.search(
            r'<div class="bbWrapper">(.*?)</div>\s*<div class="js-selectToQuoteEnd">',
            block,
            re.IGNORECASE | re.S,
        )
        if not m_bb:
            m_bb = re.search(r'<div class="bbWrapper">(.*?)</div>', block, re.IGNORECASE | re.S)
        if not m_bb:
            continue
        body_clean = _html_to_clean_forum_text(m_bb.group(1), strip_quotes=True)
        if not body_clean or len(body_clean) < 8:
            continue

        # 先頭投稿にスレ主本文(OP)自体が含まれている場合は重複を避けて除外する
        if not nodes and op_norm and author.lower() == op_author_low:
            if re.sub(r"\s+", "", body_clean[:60]).lower() == op_norm:
                continue

        seen_ids.add(post_num)
        nodes.append({
            "id": f"ocn_p{post_num}",
            "parent_id": None,
            "depth": 0,
            "author": author,
            "flair": "",
            "is_op": bool(op_author_low and author.lower() == op_author_low),
            "score": 1,
            "body_en": _truncate_cleanly(body_clean, 4000),
        })

    return _anonymize_comment_tree(nodes)


def _fetch_overclock_net_threads(existing_ids: set[str], needed: int) -> list[dict[str, Any]]:
    """Overclock.net マウス板の公式RSSから活発なスレッドと返信一覧を取得する。"""
    results: list[dict[str, Any]] = []
    if needed <= 0:
        return results
    try:
        rss_xml = _fetch_text(OVERCLOCK_NET_MICE_RSS, timeout=15)
        root = ET.fromstring(rss_xml)
    except Exception as e:
        print(f"[WARN] Overclock.net 公式RSS取得失敗: {type(e).__name__}: {e}", file=sys.stderr)
        return results

    ns_content = "{http://purl.org/rss/1.0/modules/content/}encoded"
    ns_dc_creator = "{http://purl.org/dc/elements/1.1/}creator"
    ns_slash_comments = "{http://purl.org/rss/1.0/modules/slash/}comments"

    for item in root.findall(".//item"):
        if len(results) >= needed:
            break
        link = (item.findtext("link") or "").strip()
        title = html.unescape((item.findtext("title") or "").strip())
        m_tid = re.search(r"\.(\d+)/?$", link)
        if not link or not title or not m_tid:
            continue
        post_id = f"ocn_{m_tid.group(1)}"
        if post_id in existing_ids:
            continue

        # 返信数が3件未満のスレッドは中身が薄いためスキップ
        try:
            slash_cnt = int((item.findtext(ns_slash_comments) or "0").strip())
        except ValueError:
            slash_cnt = 0
        if slash_cnt < 3:
            continue

        op_author = (item.findtext(ns_dc_creator) or "").strip()
        raw_encoded = item.findtext(ns_content) or item.findtext("description") or ""
        op_text = _html_to_clean_forum_text(raw_encoded, strip_quotes=False)
        if len(op_text) < 30:
            continue

        existing_ids.add(post_id)
        try:
            thread_html = _fetch_text(link, timeout=15)
        except Exception as e:
            print(f"[WARN] Overclock.net スレッド取得失敗 ({post_id}): {type(e).__name__}: {e}", file=sys.stderr)
            continue

        comment_tree = _parse_overclock_net_posts(thread_html, op_author, op_text, max_comments=32)
        if len(comment_tree) < 3:
            continue

        sub_cat = _classify_forum_subreddit(title, op_text, default_sub="MouseReview")
        top_comments = [f"[+{c['score']}] {_truncate_cleanly(c['body_en'], 1200)}" for c in comment_tree]
        results.append({
            "id": post_id,
            "subreddit": sub_cat,
            "source": "Overclock.net (Mice)",
            "op_author": "スレ主",
            "op_flair": "",
            "title_en": title,
            "selftext_en": _truncate_cleanly(op_text, 12000),
            "image_urls": [],
            "score": max(1, slash_cnt),
            "num_comments": max(slash_cnt, len(comment_tree)),
            "permalink": link,
            "comments": top_comments[:32],
            "comment_tree": comment_tree,
        })
        print(f"[INFO] Overclock.netから良スレ発見: [{sub_cat}] {title[:55]} (実コメント{len(comment_tree)}件)")
        time.sleep(0.8)
    return results


def _parse_blurbusters_topic_feed(
    feed_xml: str,
    max_comments: int = 32,
) -> tuple[str, str, str, list[dict[str, Any]]]:
    """
    Blur Busters (phpBB) のトピック別Atomフィード (`feed.php?t=<id>`) を解析し、
    (タイトル, OP著者, OP本文, 匿名化済み返信ツリー) を返す。
    ※phpBB Atomフィードは新しい順で並ぶため、逆順にして最古投稿をOPとして扱う。
    """
    ns = {"a": "http://www.w3.org/2005/Atom"}
    root = ET.fromstring(feed_xml)
    entries = root.findall("a:entry", ns)
    if len(entries) < 2:
        return "", "", "", []

    # 古い順（OP → 返信1 → 返信2 ...）へ並べ替え
    ordered = list(reversed(entries))
    op_entry = ordered[0]
    raw_title = (op_entry.findtext("a:title", default="", namespaces=ns) or "").strip()
    # "カテゴリ名 • タイトル" 形式から純粋なスレッドタイトルを抽出
    title = raw_title.split("•", 1)[-1].strip() if "•" in raw_title else raw_title
    title = re.sub(r"^Re:\s*", "", title, flags=re.IGNORECASE).strip()
    op_author = (op_entry.findtext("a:author/a:name", default="", namespaces=ns) or "").strip()
    op_author_low = op_author.lower()
    op_text = _html_to_clean_forum_text(
        op_entry.findtext("a:content", default="", namespaces=ns) or "",
        strip_quotes=False,
    )

    nodes: list[dict[str, Any]] = []
    for idx, entry in enumerate(ordered[1:], start=1):
        if len(nodes) >= max_comments:
            break
        author = (entry.findtext("a:author/a:name", default="", namespaces=ns) or f"member_{idx}").strip()
        body_clean = _html_to_clean_forum_text(
            entry.findtext("a:content", default="", namespaces=ns) or "",
            strip_quotes=True,
        )
        if not body_clean or len(body_clean) < 8:
            continue
        eid_raw = (entry.findtext("a:id", default="", namespaces=ns) or "").strip()
        m_pid = re.search(r"[?&]p=(\d+)", eid_raw)
        cid = f"bb_p{m_pid.group(1)}" if m_pid else f"bb_p{idx}"
        nodes.append({
            "id": cid,
            "parent_id": None,
            "depth": 0,
            "author": author,
            "flair": "",
            "is_op": bool(op_author_low and author.lower() == op_author_low),
            "score": 1,
            "body_en": _truncate_cleanly(body_clean, 4000),
        })

    return title, op_author, op_text, _anonymize_comment_tree(nodes)


def _fetch_blurbusters_threads(existing_ids: set[str], needed: int) -> list[dict[str, Any]]:
    """Blur Busters フォーラム公式Atomフィードからマウス・エイム・入力遅延系の議論スレッドを取得する。"""
    results: list[dict[str, Any]] = []
    if needed <= 0:
        return results

    ns = {"a": "http://www.w3.org/2005/Atom"}
    candidate_links: list[tuple[str, str]] = []
    seen_post_urls: set[str] = set()

    for feed_url in BLURBUSTERS_FEEDS:
        try:
            xml_text = _fetch_text(feed_url, timeout=15)
            root = ET.fromstring(xml_text)
        except Exception as e:
            print(f"[WARN] Blur Busters 公式フィード取得失敗 ({feed_url}): {type(e).__name__}: {e}", file=sys.stderr)
            continue
        for entry in root.findall("a:entry", ns):
            title_raw = (entry.findtext("a:title", default="", namespaces=ns) or "").strip()
            content_raw = (entry.findtext("a:content", default="", namespaces=ns) or "")[:800]
            link_el = entry.find("a:link", ns)
            href = (link_el.attrib.get("href", "") if link_el is not None else "").strip()
            if not href or href in seen_post_urls:
                continue
            # マウス・エイム・入力遅延・ポーリングレート関連のトピックのみに厳選
            if not _BLURBUSTERS_RELEVANCE_RE.search(f"{title_raw}\n{content_raw}"):
                continue
            seen_post_urls.add(href)
            candidate_links.append((title_raw, href))

    seen_tids: set[str] = set()
    for _, href in candidate_links:
        if len(results) >= needed:
            break
        m_tid = re.search(r"[?&]t=(\d+)", href)
        tid = m_tid.group(1) if m_tid else ""
        if not tid:
            # viewtopic.php?p=<id> 形式の場合はトピックID t=<id> を1回だけ解決する
            try:
                page_html = _fetch_text(href.split("#", 1)[0], timeout=12)
                m_t2 = re.search(r'viewtopic\.php\?[^"\']*?\bt=(\d+)', page_html)
                if m_t2:
                    tid = m_t2.group(1)
            except Exception as e:
                print(f"[WARN] Blur Busters トピックID解決失敗 ({href}): {type(e).__name__}: {e}", file=sys.stderr)
                continue
        if not tid or tid in seen_tids:
            continue
        seen_tids.add(tid)

        post_id = f"bb_{tid}"
        if post_id in existing_ids:
            continue
        existing_ids.add(post_id)

        topic_feed_url = f"https://forums.blurbusters.com/feed.php?t={tid}"
        try:
            topic_xml = _fetch_text(topic_feed_url, timeout=15)
            title, _, op_text, comment_tree = _parse_blurbusters_topic_feed(topic_xml, max_comments=32)
        except Exception as e:
            print(f"[WARN] Blur Busters トピックフィード取得失敗 ({post_id}): {type(e).__name__}: {e}", file=sys.stderr)
            continue

        if not title or len(op_text) < 30 or len(comment_tree) < 3:
            continue

        sub_cat = _classify_forum_subreddit(title, op_text, default_sub="FPSAimTrainer")
        permalink = f"https://forums.blurbusters.com/viewtopic.php?t={tid}"
        top_comments = [f"[+{c['score']}] {_truncate_cleanly(c['body_en'], 1200)}" for c in comment_tree]
        results.append({
            "id": post_id,
            "subreddit": sub_cat,
            "source": "Blur Busters Forums",
            "op_author": "スレ主",
            "op_flair": "",
            "title_en": title,
            "selftext_en": _truncate_cleanly(op_text, 12000),
            "image_urls": [],
            "score": len(comment_tree),
            "num_comments": len(comment_tree),
            "permalink": permalink,
            "comments": top_comments[:32],
            "comment_tree": comment_tree,
        })
        print(f"[INFO] Blur Bustersから良スレ発見: [{sub_cat}] {title[:55]} (実コメント{len(comment_tree)}件)")
        time.sleep(0.8)
    return results


def fetch_reddit_threads(
    existing_ids: set[str],
    max_total: int = MAX_DRAFTS_PER_RUN,
) -> list[dict[str, Any]]:
    """
    3大サブレディットから未処理の良スレと実コメントツリーを取得する（各サブレからバランスよく収集）。
    Reddit本家・Arctic Shiftミラーが障害等で不足した場合のみ、
    Overclock.net（マウス板）および Blur Busters フォーラムの公式RSSへ自動フォールバックする。
    """
    collected: list[dict[str, Any]] = []
    per_sub_limit = max(2, (max_total + len(SUBREDDITS) - 1) // len(SUBREDDITS))

    for sub in SUBREDDITS:
        if len(collected) >= max_total:
            break
        needed = min(per_sub_limit, max_total - len(collected))
        print(f"[INFO] r/{sub} から話題のスレッドを検索中...")

        url = f"https://www.reddit.com/r/{sub}/top.json?t=week&limit=25&raw_json=1"
        children: list[Any] = []
        try:
            listing = fetch_json(url)
            children = listing.get("data", {}).get("children", [])
        except Exception as e:
            print(f"[WARN] Reddit本家JSON取得失敗 (r/{sub}): {e} -> ミラーへフォールバック", file=sys.stderr)

        if not children:
            print(f"[INFO] r/{sub} ミラーアーカイブ(Arctic Shift)からスレッドを検索中...")
            try:
                sub_items = _fetch_arctic_shift_threads(sub, existing_ids, needed)
                collected.extend(sub_items)
            except Exception as e2:
                print(f"[WARN] r/{sub} の取得に失敗しました: {e2}", file=sys.stderr)
            continue

        sub_count = 0
        for item in children:
            if sub_count >= needed or len(collected) >= max_total:
                break
            post = item.get("data", {})
            post_id = str(post.get("id") or "").strip()
            if not post_id or post_id in existing_ids:
                continue
            existing_ids.add(post_id)
            if not is_meaningful_thread(post):
                continue

            comment_tree = fetch_thread_comment_tree(sub, post_id, max_comments=32)
            if len(comment_tree) < 4:
                continue

            top_comments = [f"[+{c['score']}] {_truncate_cleanly(c['body_en'], 1200)}" for c in comment_tree]
            collected.append({
                "id": post_id,
                "subreddit": sub,
                "op_author": "スレ主",
                "op_flair": str(post.get("author_flair_text") or "").strip(),
                "title_en": post.get("title", ""),
                "selftext_en": _truncate_cleanly(post.get("selftext") or "", 12000),
                "image_urls": _extract_post_image_urls(post),
                "score": int(post.get("score") or 0),
                "num_comments": int(post.get("num_comments") or 0),
                "permalink": f"https://www.reddit.com{post.get('permalink', '')}",
                "comments": top_comments[:32],
                "comment_tree": comment_tree,
            })
            sub_count += 1
            time.sleep(1.2)  # Redditへの負荷軽減マナー

    # Reddit / Arctic Shift 側が停止・不足している場合のみ外部フォーラム公式RSSで補完する
    if len(collected) < max_total:
        remaining = max_total - len(collected)
        print(
            f"[INFO] Reddit/Arctic Shift からの取得が不足 ({len(collected)}/{max_total}件) のため、"
            f"海外フォーラム公式RSS（Overclock.net / Blur Busters）へフォールバックします..."
        )
        bb_quota = min(2, remaining // 2) if remaining >= 2 else 0
        ocn_quota = remaining - bb_quota
        collected.extend(_fetch_overclock_net_threads(existing_ids, needed=ocn_quota))
        if len(collected) < max_total:
            collected.extend(_fetch_blurbusters_threads(existing_ids, needed=max_total - len(collected)))
        # Blur Busters側に対象トピックが少なければ残り枠をOverclock.netで補う
        if len(collected) < max_total:
            collected.extend(_fetch_overclock_net_threads(existing_ids, needed=max_total - len(collected)))

    return collected


# ============================================================================
# 3. Gemini (gemini-4-hydrogen / gemini-3.8-flash) による集合知構造化＆デバイス抽出
# ============================================================================

SUMMARY_JSON_SCHEMA: dict[str, Any] = {
    "type": "object",
    "properties": {
        "title_ja": {
            "type": "string",
            "description": "ゲーマーが思わずクリックしたくなる日本語記事タイトル（40〜65文字程度）",
        },
        "hook_ja": {
            "type": "string",
            "description": "記事冒頭およびショート動画冒頭で3秒で惹きつける結論フック（1〜2文）",
        },
        "consensus_points": {
            "type": "array",
            "description": "コメント欄50人の集合知から導き出された主要結論（3〜5点）",
            "items": {"type": "string"},
        },
        "detailed_analysis_ja": {
            "type": "string",
            "description": "賛成派・反対派・持ち方やAIMスタイル別の詳しい解説（改行を含む400〜800文字）",
        },
        "dialogue": {
            "type": "array",
            "description": "5chまとめ風のテンポの良い海外ニキたちの掛け合い（4〜6発言）",
            "items": {
                "type": "object",
                "properties": {
                    "speaker": {"type": "string", "description": "例: スレ主 / 海外エイム猛者A / マウス沼ニキB"},
                    "text": {"type": "string", "description": "自然な日本語の口語コメント"},
                },
                "required": ["speaker", "text"],
            },
        },
        "devices": {
            "type": "array",
            "description": "スレッドおよびコメント内で言及・推奨・比較された具体的なマウス・マウスパッド・ソール製品名",
            "items": {
                "type": "object",
                "properties": {
                    "name": {"type": "string", "description": "正確な製品名（例: Razer Viper V3 Pro, Artisan 零 Soft, Wallhack SP-004）"},
                    "category": {"type": "string", "enum": ["mouse", "mousepad", "skates", "other"]},
                    "sentiment": {"type": "string", "enum": ["positive", "neutral", "negative"]},
                    "comment_ja": {"type": "string", "description": "その製品に対する海外ニキの評価要約（1〜2文）"},
                },
                "required": ["name", "category", "sentiment", "comment_ja"],
            },
        },
        "x_main_post": {
            "type": "string",
            "description": "X（旧Twitter）の本ツイート用テキスト。外部URLは含めず、結論箇条書きでブックマークしたくなる120〜135文字",
        },
        "x_reply_post": {
            "type": "string",
            "description": "Xのリプライ欄に繋げる記事誘導文（末尾に {{ARTICLE_URL}} プレースホルダーを含める）",
        },
        "short_script": {
            "type": "array",
            "description": "YouTube Shorts / TikTok用の45〜60秒の台本（8〜12行）",
            "items": {
                "type": "object",
                "properties": {
                    "speaker": {"type": "string", "enum": ["zundamon", "tsumugi"]},
                    "text": {"type": "string", "description": "読み上げセリフ（1文40文字以内）"},
                    "caption": {"type": "string", "description": "画面下部に表示する要約見出し（16文字以内）"},
                },
                "required": ["speaker", "text", "caption"],
            },
        },
    },
    "required": [
        "title_ja",
        "hook_ja",
        "consensus_points",
        "detailed_analysis_ja",
        "dialogue",
        "devices",
        "x_main_post",
        "x_reply_post",
        "short_script",
    ],
}


_CACHED_MODELS: list[str] | None = None


def get_available_flash_models(api_key: str) -> list[str]:
    """
    ユーザーのAPIキーで利用可能な無料枠対応モデル一覧を `/v1beta/models` から自動取得し、
    優先順（gemini-4-hydrogen -> gemini-3.8-flash -> gemini-3.6-flash -> gemini-3.5-flash-lite 等）に並べて返す。
    ※ `gemini-3.5-flash` はGoogleサーバー側で `gemini-3.6-flash` へ内部エイリアスされているため、
       明示的に `gemini-3.6-flash` を優先指定して重複試行を防ぐ。
    環境変数 `GEMINI_MODEL` が指定されている場合はそのモデルを最優先にする。
    """
    global _CACHED_MODELS
    if _CACHED_MODELS is not None:
        return _CACHED_MODELS

    env_model = (os.environ.get("GEMINI_MODEL") or "").strip().removeprefix("models/")
    preferred_order = [
        "gemini-4-hydrogen",
        "gemini-3.8-flash",
        "gemini-3.6-flash",
        "gemini-3.5-flash-lite",
        "gemini-3.1-flash-lite",
        "gemini-3.5-flash",
        "gemini-3-flash-preview",
        "gemini-2.5-flash",
        "gemini-2.5-flash-lite",
    ]
    if env_model:
        preferred_order = [env_model] + [m for m in preferred_order if m != env_model]

    available: list[str] = []
    try:
        url = f"https://generativelanguage.googleapis.com/v1beta/models?key={urllib.parse.quote(api_key)}"
        req = urllib.request.Request(url, headers={"Accept": "application/json"})
        with urllib.request.urlopen(req, timeout=15) as resp:
            data = json.loads(resp.read().decode("utf-8"))
        for m in data.get("models", []):
            methods = m.get("supportedGenerationMethods") or []
            if "generateContent" not in methods:
                continue
            name = (m.get("name") or "").removeprefix("models/")
            # 音声・画像・埋め込み専用モデルを除外
            if any(x in name for x in ("tts", "image", "embedding", "transcribe", " omni", "live", "aqa", "bison")):
                continue
            if "flash" in name or "gemini" in name:
                available.append(name)
    except Exception as e:
        print(f"[WARN] モデル一覧の自動取得に失敗しました ({e})。既定のリストを使用します。", file=sys.stderr)

    if not available:
        _CACHED_MODELS = preferred_order
        return _CACHED_MODELS

    # preferred_order に含まれるものを最優先し、残りの flash モデルを後ろに繋げる
    ordered: list[str] = [p for p in preferred_order if p in available]
    for a in available:
        if a not in ordered and ("hydrogen" in a or "flash" in a):
            ordered.append(a)
    for a in available:
        if a not in ordered:
            ordered.append(a)

    _CACHED_MODELS = ordered
    print(f"[INFO] 利用可能なGeminiモデルを検出しました（優先順）: {', '.join(ordered[:5])}")
    return _CACHED_MODELS


def summarize_with_gemini(thread: dict[str, Any]) -> dict[str, Any]:
    """
    Gemini (`gemini-4-hydrogen` / `gemini-3.8-flash` 等) を使ってRedditスレッドの
    スレ主本文と実在コメントツリーを1対1で忠実に全文翻訳し（水増し・捏造ゼロ）、
    深掘り解説・登場デバイス・ショート動画台本を生成する。
    """
    api_key = (os.environ.get("GEMINI_API_KEY") or "").strip()
    if not api_key:
        raise RuntimeError("環境変数 GEMINI_API_KEY が設定されていません。")

    # 実コメントツリーが未取得の場合はAPIから取得する
    comment_tree: list[dict[str, Any]] = list(thread.get("comment_tree") or [])
    if not comment_tree and thread.get("id") and thread.get("subreddit"):
        comment_tree = fetch_thread_comment_tree(str(thread["subreddit"]), str(thread["id"]), max_comments=30)

    # オフラインまたはフォールバック時のみ既存の comments 配列からノード化する
    if not comment_tree:
        for idx, raw_c in enumerate(thread.get("comments") or [], start=1):
            m = re.match(r"^\[([+-]?\d+)\]\s*(.*)$", str(raw_c), flags=re.DOTALL)
            sc = int(m.group(1)) if m else 1
            bd = m.group(2).strip() if m else str(raw_c).strip()
            comment_tree.append({
                "id": f"c{idx}",
                "parent_id": None,
                "depth": 0,
                "author": f"redditor_{idx}",
                "flair": "",
                "is_op": False,
                "score": sc,
                "body_en": bd,
            })

    target_tree = _anonymize_comment_tree(comment_tree[:30])
    comments_input_lines: list[str] = []
    for c in target_tree:
        op_mark = " (OP/スレ主)" if c.get("is_op") else ""
        parent_mark = f"reply_to={c['parent_id']}" if c.get("parent_id") else "top_level"
        comments_input_lines.append(
            f"[id={c['id']} | author={c['author']}{op_mark} | {parent_mark} | score={c['score']}]\n{c['body_en']}"
        )

    json_template = """{
  "title_ja": "スレッドの議題と結論が自然に伝わる日本語タイトル（36〜60文字、大げさな煽りや嘘は厳禁）",
  "hook_ja": "スレッドの核心と結論を端的に示すリード文（2文程度）",
  "op_post_ja": "スレ主（OP）の本文（selftext_en）の忠実な全文日本語訳（書かれていないことの捏造・脚色は厳禁、省略せず自然な口語で全訳）",
  "consensus_points": [
    "実際のコメント欄で合意・推奨されていた要点1",
    "要点2",
    "要点3"
  ],
  "detailed_analysis_ja": "スレッド内の実際の議論を踏まえた背景知識・用語解説・派閥別の補足ノート（800〜1400文字程度。【1. 〜】のような番号付き小見出しを含める）",
  "comment_translations": [
    {"id": "入力された実在コメントのid文字列", "body_ja": "そのコメント原文の忠実かつ自然な全文日本語訳（省略・要約せず、原文の内容のみを正確に翻訳）"}
  ],
  "devices": [
    {
      "name": "日本のAmazon・楽天で検索しやすい正式製品名（例: Logicool G PRO X SUPERLIGHT 2, Razer Viper V3 Pro, ARTISAN 零 Soft, Wallhack SP-004, X-raypad Jade Skates）",
      "category": "mouse または mousepad または skates",
      "sentiment": "positive または neutral または negative",
      "comment_ja": "その製品がどう評価・言及されたかの要約（1〜2文。『スレ主が〜』『OPが〜』といった主語は使わず、製品の特徴やユーザーからの評価として記述すること）"
    }
  ],
  "x_main_post": "Xの1ポスト目用テキスト（外部URL・ハッシュタグは含めず90〜115文字以内。『〜を徹底解説！』『〜方法とは？』のような見出し・釣り調は厳禁。1行目で海外勢の意外な結論や具体的なデバイス名・数値をズバッと出し、改行と箇条書き（・）で2〜3個の具体要点を言い切ること）",
  "x_reply_post": "スレッド全訳・海外コメントはこちら👇\\n{{ARTICLE_URL}}",
  "short_script": [
    {"speaker": "zundamon", "text": "導入の疑問・悩み（「〜なのだ！」「〜のだ？」口調、35文字以内）", "caption": "要約テロップ（16文字以内）"},
    {"speaker": "tsumugi", "text": "海外猛者の結論提示（明るく親しみやすいギャル風「〜だよ！」「〜なんだよね」口調）", "caption": "海外猛者の結論"},
    {"speaker": "zundamon", "text": "リアクションや理由の深掘り（「〜なのだ？」）", "caption": "なぜそうなる？"},
    {"speaker": "tsumugi", "text": "理由1の解説（「〜だからなんだよね」）", "caption": "ポイント①"},
    {"speaker": "tsumugi", "text": "理由2や具体的デバイス・対策の解説（「〜がおすすめされてるよ！」）", "caption": "ポイント②"},
    {"speaker": "zundamon", "text": "納得のリアクション（「〜なのだ！」）", "caption": "目からウロコ！"},
    {"speaker": "tsumugi", "text": "注意点や補足（「ただ〜には気をつけてね！」）", "caption": "注意点"},
    {"speaker": "zundamon", "text": "締めの一言（「登場デバイスやスレ全訳はプロフィールのリンクにあるのだ！」）", "caption": "詳細はプロフのリンクへ"}
  ]
}"""

    glossary_section = build_glossary_prompt_section()
    glossary_block = f"{glossary_section}\n\n" if glossary_section else ""
    raw_source = str(thread.get("source") or f"Reddit r/{thread['subreddit']}").strip()
    # Overclock.net / Blur Busters は記事本文にサイト名が出ないようプロンプト上も抽象化する
    if re.search(r"overclock\.net|blur\s*busters?", raw_source, re.IGNORECASE):
        source_label = "海外フォーラム"
    else:
        source_label = raw_source

    prompt = (
        "あなたはFPSの競技エイム（KovaaK's / Aimlabs / Voltaic）およびゲーミングマウス・マウスパッドに精通した専門翻訳者・キュレーターです。\n"
        f"以下の海外フォーラム（{source_label}）スレッドの本文と【実在コメント一覧】を分析し、正確な全文翻訳と解説を作成してください。\n"
        "【絶対厳守ルール】:\n"
        "1. **嘘・創作・水増しの完全禁止**: スレッドに実在しないコメントや発言を勝手に作ったり、原文にない内容を付け足したりすることは絶対に行わないでください。\n"
        "2. **1対1の忠実な全文翻訳**: `op_post_ja` にはスレ主の本文を省略せず全文翻訳してください。`comment_translations` には、入力された【実在コメント一覧】のすべての `id` に対して1対1で、省略・要約せず自然な日本語の全文翻訳（`body_ja`）を返してください。親コメントへの返信（`reply_to=...`）は文脈を踏まえて自然な口語で訳してください。\n"
        "3. `devices` にはスレッド内で実際に言及された市販のマウス (`mouse`)・マウスパッド (`mousepad`)・ソール (`skates`) のみを抽出し、国内名称（`Logitech` → `Logicool`、`Artisan Raiden` → `ARTISAN 雷電`、`Artisan Zero` → `ARTISAN 零`、`Artisan Type-99` → `ARTISAN 99式`、`Artisan Key-83` → `ARTISAN キ83`）に統一してください。また `comment_ja` には『スレ主が〜』『OPが〜』という主語は入れず、製品への評価として記述してください。\n"
        "4. `short_script` は必ず8発言以上で、`zundamon`（ずんだもん：「〜なのだ！」）と `tsumugi`（春日部つむぎ：埼玉ギャル風「〜だよ！」「〜なんだよね」）の2人で構成し、最後の8発言目では必ず『登場デバイスやスレ全訳はプロフィールのリンクにあるのだ！』のようにプロフィールのリンクへ誘導する一言で締めてください。\n"
        "5. **特定外部フォーラム名の非記載**: 記事本文・要約・要点・解説ノート・コメント翻訳・X投稿文・ショート動画台本の中に「Overclock.net」「OCN」「Blur Busters」「Blur Busters Forums」等の出典フォーラム名やそのURLは記載しないでください。文脈上必要な場合は「海外フォーラム」「海外コミュニティ」「海外掲示板」等の自然な表現に言い換えてください。\n"
        f"{glossary_block}"
        "出力は必ず以下のJSON形式（キー名を完全一致）のみを返してください。\n\n"
        f"【出力JSON形式】:\n{json_template}\n\n"
        f"【出典フォーラム】: {source_label}\n"
        f"【英語タイトル】: {thread['title_en']}\n"
        f"【スレ主の本文 (OP)】:\n{thread['selftext_en']}\n\n"
        f"【実在コメント一覧 (全{len(target_tree)}件)】:\n" + "\n---\n".join(comments_input_lines)
    )

    models_to_try = get_available_flash_models(api_key)
    last_err: Exception | None = None

    for model_name in models_to_try[:5]:
        gen_cfg: dict[str, Any] = {"responseMimeType": "application/json"}
        if (
            model_name.startswith("gemini-4-")
            or model_name.startswith("gemini-3.8")
            or model_name.startswith("gemini-3.7")
            or model_name.startswith("gemini-3.6")
        ):
            gen_cfg["thinkingConfig"] = {"thinkingLevel": "low"}
        elif model_name.startswith("gemini-3.5-flash") and "lite" not in model_name:
            gen_cfg["thinkingConfig"] = {"thinkingLevel": "minimal"}

        fb_url = (
            f"https://generativelanguage.googleapis.com/v1beta/models/{model_name}:generateContent"
            f"?key={urllib.parse.quote(api_key)}"
        )
        fb_payload = {
            "contents": [{"parts": [{"text": prompt}]}],
            "generationConfig": gen_cfg,
        }
        try:
            req_fb = urllib.request.Request(
                fb_url,
                data=json.dumps(fb_payload).encode("utf-8"),
                headers={"Content-Type": "application/json"},
                method="POST",
            )
            with urllib.request.urlopen(req_fb, timeout=150) as resp_fb:
                fb_data = json.loads(resp_fb.read().decode("utf-8"))

            parts = fb_data.get("candidates", [{}])[0].get("content", {}).get("parts", [])
            text_out = ""
            for p in parts:
                if not p.get("thought") and p.get("text"):
                    text_out = p["text"].strip()
            if not text_out and parts:
                text_out = (parts[-1].get("text") or "").strip()

            if text_out.startswith("```"):
                text_out = text_out.strip("`").removeprefix("json").strip()
            parsed = json.loads(text_out)
            if isinstance(parsed, dict) and parsed.get("title_ja"):
                # 翻訳結果を実コメントツリーへ1対1でマージ（水増しゼロ保証）
                trans_list = parsed.get("comment_translations") or []
                trans_map: dict[str, str] = {}
                if isinstance(trans_list, list):
                    for item in trans_list:
                        if isinstance(item, dict) and item.get("id") and item.get("body_ja"):
                            trans_map[str(item["id"]).strip()] = str(item["body_ja"]).strip()

                enriched_tree: list[dict[str, Any]] = []
                dialogue_mirror: list[dict[str, Any]] = []
                for c in target_tree:
                    cid = str(c["id"]).strip()
                    ja_text = trans_map.get(cid) or str(c.get("body_ja") or "").strip() or str(c["body_en"]).strip()
                    node_copy = {
                        **c,
                        "body_ja": ja_text,
                    }
                    enriched_tree.append(node_copy)
                    speaker_label = str(c["author"])
                    dialogue_mirror.append({
                        "id": cid,
                        "parent_id": c.get("parent_id"),
                        "depth": c.get("depth", 0),
                        "speaker": speaker_label,
                        "flair": c.get("flair", ""),
                        "is_op": bool(c.get("is_op")),
                        "score": int(c.get("score", 1)),
                        "text": ja_text,
                    })

                if isinstance(parsed.get("devices"), list):
                    for d_obj in parsed["devices"]:
                        if isinstance(d_obj, dict) and d_obj.get("comment_ja"):
                            d_obj["comment_ja"] = _clean_device_comment_ja(str(d_obj["comment_ja"]))

                parsed["comment_tree"] = enriched_tree
                parsed["dialogue"] = dialogue_mirror
                parsed.pop("comment_translations", None)
                return clean_article_terminology(parsed)
        except Exception as e:
            last_err = e
            continue

    raise RuntimeError(f"Gemini API呼び出し失敗: {last_err}")


# ============================================================================
# 4. X (旧Twitter) ワンクリックIntent URL生成 ＆ OAuth 1.0a ツリー自動連投
# ============================================================================

X_MAX_WEIGHT = 276  # X公式上限280ウェイト（全角140字）に対する安全バッファ込み上限
X_URL_WEIGHT = 23   # Xのt.co短縮URLは長さによらず一律23ウェイト
X_INTENT_SUFFIX_LABEL = "\n\n全訳・詳細はこちら\n"
_X_URL_RE = re.compile(r"https?://\S+")


def _x_char_weight(ch: str) -> int:
    """X公式ルールに基づく1文字あたりのウェイト（半角系=1、日本語・全角・絵文字=2）を返す。"""
    o = ord(ch)
    if (
        o <= 0x10FF
        or (0x2000 <= o <= 0x200D)
        or (0x2010 <= o <= 0x201F)
        or (0x2032 <= o <= 0x2037)
    ):
        return 1
    return 2


def _x_weighted_len(text: str) -> int:
    """URL（一律23ウェイト）を考慮したX投稿文の合計ウェイトを返す。"""
    s = str(text or "")
    total = 0
    pos = 0
    for m in _X_URL_RE.finditer(s):
        for ch in s[pos : m.start()]:
            total += _x_char_weight(ch)
        total += X_URL_WEIGHT
        pos = m.end()
    for ch in s[pos:]:
        total += _x_char_weight(ch)
    return total


def _fit_x_post_body(main_post: str, max_weight: int) -> str:
    """
    X投稿本文を `max_weight` 以内に自然な日本語として収める。
    1. Markdown太字等の装飾と余分な連続改行を整理
    2. 上限内ならそのまま返す
    3. 超過時は「末尾の箇条書き行を削る → 句点(。！？)で切る → 単語境界で切って『…』を付ける」の順で整形
    """
    body = str(main_post or "").replace("\r\n", "\n").replace("\r", "\n").strip()
    body = re.sub(r"\*\*(.+?)\*\*", r"\1", body)
    body = re.sub(r"\n{3,}", "\n\n", body)
    if _x_weighted_len(body) <= max_weight:
        return body

    # 1) 複数行ある場合、末尾の行から落として自然に収まる位置を探す
    lines = [ln.rstrip() for ln in body.split("\n")]
    min_line_keep = int(max_weight * 0.45)
    for cut_n in range(len(lines) - 1, 0, -1):
        cand = "\n".join(lines[:cut_n]).strip()
        # 末尾に「：」「!」なしの箇条書き見出しだけ残るケースを避けつつ十分長ければ採用
        if cand and _x_weighted_len(cand) <= max_weight and _x_weighted_len(cand) >= min_line_keep:
            if not cand.endswith(("：", ":", "、", ",")):
                return cand

    # 2) 上限以内の最後の句点・感嘆符・疑問符で文を閉じる
    min_sent_keep = int(max_weight * 0.55)
    last_sent_idx = -1
    cur_w = 0
    for idx, ch in enumerate(body):
        cur_w += _x_char_weight(ch)
        if cur_w > max_weight:
            break
        if ch in ("。", "！", "？", "!", "?"):
            last_sent_idx = idx
    if last_sent_idx >= 0:
        sent_cand = body[: last_sent_idx + 1].strip()
        if _x_weighted_len(sent_cand) >= min_sent_keep and _x_weighted_len(sent_cand) <= max_weight:
            return sent_cand

    # 3) 上限 - 2（'…' 分）まで切り、末尾の不自然な記号を落として '…' を付与
    budget = max(2, max_weight - 2)
    cur_w = 0
    end_idx = 0
    for idx, ch in enumerate(body):
        w = _x_char_weight(ch)
        if cur_w + w > budget:
            break
        cur_w += w
        end_idx = idx + 1
    trimmed = body[:end_idx].rstrip(" \t\n、,・/／「『（([:：【")
    if not trimmed:
        trimmed = body[:end_idx].rstrip()
    return f"{trimmed}…"


def build_x_intent_text(main_post: str, article_url: str) -> str:
    """本文＋記事URLがX公式140字（280ウェイト）制限内に必ず収まる投稿テキストを組み立てる。"""
    url_clean = (article_url or "").strip()
    if url_clean:
        suffix_w = _x_weighted_len(X_INTENT_SUFFIX_LABEL) + X_URL_WEIGHT
        body_budget = max(40, X_MAX_WEIGHT - suffix_w)
        body = _fit_x_post_body(main_post, body_budget)
        return f"{body}{X_INTENT_SUFFIX_LABEL}{url_clean}"
    return _fit_x_post_body(main_post, X_MAX_WEIGHT)


def build_x_intent_url(main_post: str, article_url: str) -> str:
    """スプレッドシートから1クリックでXの投稿画面を開くIntent URLを生成する。"""
    text = build_x_intent_text(main_post, article_url)
    return f"https://x.com/intent/tweet?text={urllib.parse.quote(text)}"


def build_x_main_post_draft(article: dict[str, Any]) -> str:
    """Xの1ポスト目用（外部URLなし・140文字上限内）の本文下書きを返す。"""
    raw = str(article.get("x_main_post") or "").strip()
    if raw:
        # 過去記事等で万一URLが混入していた場合は除去して1ポスト目を純粋な本文にする
        cleaned = _X_URL_RE.sub("", raw).strip()
        cleaned = re.sub(r"\n{3,}", "\n\n", cleaned)
        if cleaned:
            return _fit_x_post_body(cleaned, X_MAX_WEIGHT)
    title = _strip_markdown_plain(str(article.get("title_ja") or "")).strip()
    points = [
        _strip_markdown_plain(str(p)).strip()
        for p in (article.get("consensus_points") or [])
        if str(p).strip()
    ]
    parts = [title] if title else []
    for pt in points[:2]:
        parts.append(f"・{pt}")
    return _fit_x_post_body("\n".join(parts), X_MAX_WEIGHT)


def build_x_reply_text(
    article: dict[str, Any],
    site_base_url: str,
    device_hub_by_key: dict[str, dict[str, Any]] | None = None,
) -> str:
    """Xの2ポスト目（リプライ欄）に貼る記事URL＋関連デバイスまとめURLを生成する。"""
    aid = str(article.get("id") or "").strip()
    base = (site_base_url or "https://aimswamp.com").strip().rstrip("/")
    art_url = f"{base}/articles/{aid}.html" if aid else str(article.get("article_url") or "").strip()
    if not art_url:
        return ""
    primary = f"スレッド全訳・海外コメントはこちら👇\n{art_url}"
    if not device_hub_by_key:
        return primary

    # 記事内に登場するデバイスのうち、まとめページがある最有力デバイスを1件だけ併記する
    best_hub: dict[str, Any] | None = None
    for dev in article.get("devices") or []:
        raw_name = normalize_product_name_jp(str(dev.get("name") or ""))
        if not raw_name:
            continue
        hub = device_hub_by_key.get(_canonical_device_key(raw_name))
        if hub and (best_hub is None or int(hub.get("mentions", 0)) > int(best_hub.get("mentions", 0))):
            best_hub = hub
    if best_hub:
        hub_url = f"{base}/devices/{best_hub['slug']}.html"
        cand = (
            f"{primary}\n\n"
            f"関連デバイスまとめ（{best_hub['name']}・{best_hub['mentions']}件の議論）\n"
            f"{hub_url}"
        )
        if _x_weighted_len(cand) <= X_MAX_WEIGHT:
            return cand
    return primary


def _oauth1_header(
    method: str,
    url: str,
    consumer_key: str,
    consumer_secret: str,
    token: str,
    token_secret: str,
) -> str:
    """外部ライブラリ不要の標準ライブラリOAuth 1.0a署名ヘッダ生成。"""
    oauth_params = {
        "oauth_consumer_key": consumer_key,
        "oauth_nonce": secrets.token_hex(16),
        "oauth_signature_method": "HMAC-SHA1",
        "oauth_timestamp": str(int(time.time())),
        "oauth_token": token,
        "oauth_version": "1.0",
    }
    param_str = "&".join(
        f"{urllib.parse.quote(k, safe='')}={urllib.parse.quote(v, safe='')}"
        for k, v in sorted(oauth_params.items())
    )
    base_str = "&".join([
        method.upper(),
        urllib.parse.quote(url, safe=""),
        urllib.parse.quote(param_str, safe=""),
    ])
    signing_key = f"{urllib.parse.quote(consumer_secret, safe='')}&{urllib.parse.quote(token_secret, safe='')}"
    signature = base64.b64encode(
        hmac.new(signing_key.encode("utf-8"), base_str.encode("utf-8"), hashlib.sha1).digest()
    ).decode("utf-8")
    oauth_params["oauth_signature"] = signature
    header_parts = ", ".join(
        f'{urllib.parse.quote(k, safe="")}="{urllib.parse.quote(v, safe="")}"'
        for k, v in sorted(oauth_params.items())
    )
    return f"OAuth {header_parts}"


def post_tree_to_x(main_text: str, reply_text: str) -> str | None:
    """
    X Free API v2 を用いて、
    1. 本ツイート（外部リンクなし・拡散重視）
    2. セルフリプライ（記事URL・アフィリエイト誘導）
    をツリー連投する。APIキー未設定ならスキップして None を返す。
    """
    ck = (os.environ.get("X_API_KEY") or "").strip()
    cs = (os.environ.get("X_API_SECRET") or "").strip()
    at = (os.environ.get("X_ACCESS_TOKEN") or "").strip()
    ats = (os.environ.get("X_ACCESS_SECRET") or "").strip()
    if not (ck and cs and at and ats):
        return None

    endpoint = "https://api.twitter.com/2/tweets"

    def _send_tweet(body: dict[str, Any]) -> str:
        auth = _oauth1_header("POST", endpoint, ck, cs, at, ats)
        req = urllib.request.Request(
            endpoint,
            data=json.dumps(body).encode("utf-8"),
            headers={"Authorization": auth, "Content-Type": "application/json"},
            method="POST",
        )
        try:
            with urllib.request.urlopen(req, timeout=20) as resp:
                res_json = json.loads(resp.read().decode("utf-8"))
                return str(res_json["data"]["id"])
        except urllib.error.HTTPError as e:
            err_body = ""
            try:
                err_body = e.read().decode("utf-8", errors="replace")
            except Exception:
                pass
            raise RuntimeError(f"X API HTTP {e.code}: {err_body}") from e

    main_id = _send_tweet({"text": main_text})
    time.sleep(2)
    reply_id = _send_tweet({"text": reply_text, "reply": {"in_reply_to_tweet_id": main_id}})
    print(f"[OK] Xツリー投稿完了 (main_id={main_id}, reply_id={reply_id})")
    return main_id


def publish_pending_to_x(articles: list[dict[str, Any]]) -> bool:
    """
    公開済み (status == 'published') かつ X未投稿の記事をツリー投稿し、更新有無を返す。
    ※X APIの従量課金（402 credits depleted）回避のため、既定ではAPI自動投稿を行わず、
      環境変数 X_AUTO_POST=true が明示設定されている場合のみAPIを叩く。
    """
    if (os.environ.get("X_AUTO_POST") or "").strip().lower() not in ("1", "true", "yes", "on"):
        return False

    updated = False
    for art in articles:
        if art.get("status") == "published" and not art.get("x_posted"):
            aid = str(art.get("id") or "")
            title = str(art.get("title_ja") or "")[:40]
            print(f"[INFO] Xへツリー投稿中: [{aid}] {title}...")
            reply_text = str(art.get("x_reply_post", "")).replace("{{ARTICLE_URL}}", art.get("article_url", ""))
            try:
                tweet_id = post_tree_to_x(str(art.get("x_main_post", "")), reply_text)
                if tweet_id:
                    art["x_posted"] = True
                    art["x_tweet_id"] = tweet_id
                    updated = True
                else:
                    print("[WARN] X APIキーが未設定のためX投稿をスキップしました。")
            except Exception as e:
                print(f"[WARN] Xツリー投稿失敗 ({aid}): {e}", file=sys.stderr)
    return updated


# ============================================================================
# 5. Googleスプレッドシート (GAS Webhook) ＆ ローカルデータ同期
# ============================================================================

def load_articles(path: Path = ARTICLES_FILE) -> list[dict[str, Any]]:
    if not path.exists():
        return []
    raw_list = json.loads(path.read_text(encoding="utf-8"))
    if isinstance(raw_list, list):
        return [clean_article_terminology(a) if isinstance(a, dict) else a for a in raw_list]
    return raw_list


def save_articles(articles: list[dict[str, Any]], path: Path = ARTICLES_FILE) -> None:
    """記事データを保存する（表記統一辞書の適用＋同一スレッドID重複排除）。"""
    deduped: list[dict[str, Any]] = []
    seen_ids: set[str] = set()
    for a in articles:
        if isinstance(a, dict):
            clean_article_terminology(a)
        aid = str(a.get("id") or "").strip()
        if aid and aid in seen_ids:
            continue
        if aid:
            seen_ids.add(aid)
        deduped.append(a)
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(json.dumps(deduped, ensure_ascii=False, indent=2), encoding="utf-8")


def sync_with_google_sheets(articles: list[dict[str, Any]]) -> list[dict[str, Any]]:
    """
    環境変数 GAS_WEBHOOK_URL が設定されている場合、Googleスプレッドシートと双方向同期する。
    - スプレッドシート側で人間が `status` を `published`（公開）や `rejected`（却下）に変更した状態を反映
    - スプレッドシート側で微修正された `title_ja` / `hook_ja` を反映
    - 新しく生成した下書き（`draft`）行をスプレッドシートへ追加（50,000文字制限回避のため軽量データのみ送信）
    """
    webhook_url = (os.environ.get("GAS_WEBHOOK_URL") or "").strip()
    if not webhook_url:
        return articles

    light_payload = [
        {
            "id": str(a.get("id") or ""),
            "status": a.get("status") or "draft",
            "subreddit": a.get("subreddit") or "",
            "title_ja": a.get("title_ja") or "",
            "hook_ja": a.get("hook_ja") or "",
            "x_intent_url": a.get("x_intent_url") or "",
            "article_url": a.get("article_url") or "",
            "devices": [{"name": d.get("name")} for d in (a.get("devices") or []) if isinstance(d, dict)],
            "created_at": a.get("created_at") or "",
        }
        for a in articles
        if a.get("id")
    ]

    try:
        req = urllib.request.Request(
            webhook_url,
            data=json.dumps({"action": "sync", "articles": light_payload}).encode("utf-8"),
            headers={"Content-Type": "application/json"},
            method="POST",
        )
        with urllib.request.urlopen(req, timeout=30) as resp:
            res = json.loads(resp.read().decode("utf-8"))
            sheet_items = res.get("articles")
            if isinstance(sheet_items, list):
                sheet_map = {
                    str(item.get("id")): item
                    for item in sheet_items
                    if isinstance(item, dict) and item.get("id")
                }
                for art in articles:
                    aid = str(art.get("id") or "")
                    if aid in sheet_map:
                        s_item = sheet_map[aid]
                        if s_item.get("status"):
                            art["status"] = str(s_item["status"]).strip()
                        if not art.get("lock_sheet_text"):
                            if s_item.get("title_ja"):
                                art["title_ja"] = clean_ja_terminology(str(s_item["title_ja"]).strip())
                            if s_item.get("hook_ja"):
                                art["hook_ja"] = clean_ja_terminology(str(s_item["hook_ja"]).strip())
                print(f"[OK] Googleスプレッドシートと同期完了 ({len(sheet_map)}件)")
    except Exception as e:
        print(f"[WARN] Googleスプレッドシート同期エラー: {e}", file=sys.stderr)
    return articles


# ============================================================================
# 6. 海外Reddit話題度ランキング集計 ＆ 特化型Webサイト(静的HTML)生成
# ============================================================================

def aggregate_device_ranking(
    articles: list[dict[str, Any]],
    master: dict[str, dict[str, str]] | None = None,
    env: dict[str, str] | None = None,
) -> list[dict[str, Any]]:
    """
    対象記事で言及された市販デバイス（mouse / mousepad / skates）を自動集計し、
    「ポジティブ評価が1件以上あるもの」または「複数回話題に上がった定番機（ネガティブ単独は除外）」のみを
    高評価数×言及回数順のランキングとして返す。
    """
    stats: dict[str, dict[str, Any]] = {}
    for art in articles:
        for dev in art.get("devices", []):
            cat = (dev.get("category") or "other").strip().lower()
            if cat not in ("mouse", "mousepad", "skates"):
                continue
            raw_name = normalize_product_name_jp(dev.get("name") or "")
            if not raw_name or "modkit" in raw_name.lower():
                continue
            key = raw_name.lower()
            if key not in stats:
                links = build_affiliate_urls(raw_name, master, env)
                stats[key] = {
                    "name": raw_name,
                    "category": cat,
                    "mentions": 0,
                    "positive": 0,
                    "negative": 0,
                    "comments": [],
                    "amazon_url": links["amazon_url"],
                    "rakuten_url": links["rakuten_url"],
                }
            entry = stats[key]
            entry["mentions"] += 1
            sentiment = dev.get("sentiment")
            if sentiment == "positive":
                entry["positive"] += 1
            elif sentiment == "negative":
                entry["negative"] += 1
            comment = _clean_device_comment_ja(dev.get("comment_ja") or "")
            if comment and comment not in entry["comments"]:
                if sentiment == "positive":
                    entry["comments"].insert(0, comment)
                elif len(entry["comments"]) < 2:
                    entry["comments"].append(comment)
            entry["comments"] = entry["comments"][:2]

    # ネガティブ評価のみのデバイスはおすすめランキングから除外
    filtered = [
        item for item in stats.values()
        if item["positive"] > 0 or (item["mentions"] >= 2 and item["negative"] == 0)
    ]
    ranked = sorted(
        filtered,
        key=lambda x: (x["positive"], x["mentions"]),
        reverse=True,
    )
    return ranked


MIN_DEVICE_HUB_MENTIONS = 3

_SLUG_JA_REPLACEMENTS: tuple[tuple[str, str], ...] = (
    ("疾風乙", "hayate-otsu"),
    ("疾風甲", "hayate-kou"),
    ("紫電改", "shidenkai"),
    ("99式", "type-99"),
    ("一式", "type-01"),
    ("キ83", "key-83"),
    ("零", "zero"),
    ("雷電", "raiden"),
    ("飛燕", "hien"),
    ("橙", "daidai"),
    ("黒", "black"),
    ("赤", "red"),
    ("白", "white"),
    ("+", " plus "),
)


def _canonical_device_key(name: str) -> str:
    """表記ゆれ（大文字小文字・連続空白・JP正規化）を吸収したデバイス集計キーを返す。"""
    norm = normalize_product_name_jp(str(name or ""))
    return re.sub(r"\s+", " ", norm).strip().lower()


def _device_slug(name: str, key: str, used_slugs: set[str]) -> str:
    """デバイス名からクリーンで衝突しないASCII URLスラッグを生成する。"""
    base = normalize_product_name_jp(str(name or "")).strip()
    for ja_word, romaji in _SLUG_JA_REPLACEMENTS:
        base = base.replace(ja_word, f" {romaji} ")
    slug = re.sub(r"[^a-z0-9]+", "-", base.lower()).strip("-")
    if not slug:
        slug = "device-" + hashlib.sha1(key.encode("utf-8")).hexdigest()[:8]
    if slug in used_slugs:
        slug = f"{slug}-{hashlib.sha1(key.encode('utf-8')).hexdigest()[:6]}"
    used_slugs.add(slug)
    return slug


def aggregate_device_hubs(
    articles: list[dict[str, Any]],
    master: dict[str, dict[str, str]] | None = None,
    env: dict[str, str] | None = None,
    min_mentions: int = MIN_DEVICE_HUB_MENTIONS,
) -> tuple[list[dict[str, Any]], dict[str, dict[str, Any]]]:
    """
    公開記事から市販デバイス（mouse / mousepad / skates）を集計し、
    `min_mentions` 回以上登場する定番デバイスのハブページ用データを構築する。
    戻り値は (ハブ一覧リスト, canonical_key -> ハブ辞書のマップ)。
    """
    total_articles = len(articles)
    raw_groups: dict[str, dict[str, Any]] = {}

    for idx_zero, art in enumerate(articles):
        art_id = str(art.get("id") or "").strip()
        if not art_id:
            continue
        art_num = total_articles - idx_zero
        art_title = _strip_markdown_plain(str(art.get("title_ja") or ""))
        art_created = str(art.get("created_at") or "").strip()
        art_date = art_created[:10] if re.match(r"^\d{4}-\d{2}-\d{2}", art_created) else ""

        seen_in_article: set[str] = set()
        article_devs_for_co: list[tuple[str, str, str]] = []

        for dev in art.get("devices") or []:
            cat = str(dev.get("category") or "other").strip().lower()
            if cat not in ("mouse", "mousepad", "skates"):
                continue
            raw_name = normalize_product_name_jp(str(dev.get("name") or ""))
            if not raw_name or "modkit" in raw_name.lower():
                continue
            key = _canonical_device_key(raw_name)
            if not key or key in seen_in_article:
                continue
            seen_in_article.add(key)
            article_devs_for_co.append((key, raw_name, cat))

            if key not in raw_groups:
                raw_groups[key] = {
                    "key": key,
                    "name_counts": Counter(),
                    "cat_counts": Counter(),
                    "mentions": 0,
                    "positive": 0,
                    "neutral": 0,
                    "negative": 0,
                    "reviews": [],
                    "articles": [],
                    "co_mentions": Counter(),
                    "latest_date": "",
                }

            grp = raw_groups[key]
            grp["name_counts"][raw_name] += 1
            grp["cat_counts"][cat] += 1
            grp["mentions"] += 1

            sentiment = str(dev.get("sentiment") or "neutral").strip().lower()
            if sentiment == "positive":
                grp["positive"] += 1
            elif sentiment == "negative":
                grp["negative"] += 1
            else:
                sentiment = "neutral"
                grp["neutral"] += 1

            if art_date and art_date > grp["latest_date"]:
                grp["latest_date"] = art_date

            comment_ja = _clean_device_comment_ja(str(dev.get("comment_ja") or ""))
            if comment_ja:
                grp["reviews"].append({
                    "article_id": art_id,
                    "article_title": art_title,
                    "article_num": art_num,
                    "sentiment": sentiment,
                    "comment_ja": comment_ja,
                    "created_at": art_created,
                })

            grp["articles"].append({
                "article": art,
                "article_id": art_id,
                "article_num": art_num,
                "article_title": art_title,
                "sentiment": sentiment,
                "created_at": art_created,
            })

        # 同一スレッド内で一緒に議論・比較された共起デバイスを記録
        for key_a, _, _ in article_devs_for_co:
            for key_b, _, _ in article_devs_for_co:
                if key_a != key_b:
                    raw_groups[key_a]["co_mentions"][key_b] += 1

    # 閾値以上のデバイスだけを抽出し、登場数→高評価数→名前の順で確定ソート
    qualified = [
        grp for grp in raw_groups.values()
        if grp["mentions"] >= min_mentions
    ]
    qualified.sort(
        key=lambda g: (
            g["mentions"],
            g["positive"],
            g["name_counts"].most_common(1)[0][0].lower(),
        ),
        reverse=True,
    )

    used_slugs: set[str] = set()
    hubs: list[dict[str, Any]] = []
    hub_by_key: dict[str, dict[str, Any]] = {}

    for grp in qualified:
        rep_name = grp["name_counts"].most_common(1)[0][0]
        rep_cat = grp["cat_counts"].most_common(1)[0][0]
        slug = _device_slug(rep_name, grp["key"], used_slugs)
        links = build_affiliate_urls(rep_name, master, env)

        # レビュー重複除去（同じ文言は1つにまとめ、長い/新しいものを優先）
        seen_comments: set[str] = set()
        dedup_reviews: list[dict[str, Any]] = []
        for rv in grp["reviews"]:
            c_norm = rv["comment_ja"].strip()
            if c_norm and c_norm not in seen_comments:
                seen_comments.add(c_norm)
                dedup_reviews.append(rv)

        hub = {
            "key": grp["key"],
            "name": rep_name,
            "slug": slug,
            "category": rep_cat,
            "mentions": grp["mentions"],
            "positive": grp["positive"],
            "neutral": grp["neutral"],
            "negative": grp["negative"],
            "reviews": dedup_reviews,
            "articles": grp["articles"],
            "co_mentions": grp["co_mentions"],
            "latest_date": grp["latest_date"],
            "amazon_url": links["amazon_url"],
            "rakuten_url": links["rakuten_url"],
            "related_devices": [],
        }
        hubs.append(hub)
        hub_by_key[grp["key"]] = hub

    # 共起デバイス上位8件のメタ情報を確定（ハブがあるものはslug付き）
    for hub in hubs:
        rel_list: list[dict[str, Any]] = []
        for co_key, co_cnt in hub["co_mentions"].most_common(8):
            if co_key in hub_by_key:
                co_hub = hub_by_key[co_key]
                rel_list.append({
                    "name": co_hub["name"],
                    "slug": co_hub["slug"],
                    "category": co_hub["category"],
                    "count": co_cnt,
                })
            elif co_key in raw_groups:
                co_grp = raw_groups[co_key]
                rel_list.append({
                    "name": co_grp["name_counts"].most_common(1)[0][0],
                    "slug": "",
                    "category": co_grp["cat_counts"].most_common(1)[0][0],
                    "count": co_cnt,
                })
        hub["related_devices"] = rel_list

    return hubs, hub_by_key


def _clean_device_comment_ja(text: str) -> str:
    """デバイス評価コメントから『スレ主』等の不要な主語やノイズを自然な日本語へ整形する。"""
    s = _strip_markdown_plain(text).replace("souris", "マウス")
    s = re.sub(r"^ているマウス[。、]\s*", "", s)
    s = re.sub(r"^気に入っていた(?:マウスの一つ|軽量マウス)[。、]\s*", "定番の軽量マウスとして好評。", s)
    s = re.sub(r"スレ主[がはも]", "ユーザーが", s)
    s = re.sub(r"スレ主の", "ユーザーの", s)
    return s.strip()


CATEGORY_LABELS = {
    "mouse": "マウス",
    "mousepad": "マウスパッド",
    "skates": "ソール",
    "other": "周辺機器",
}

SENTIMENT_BADGES = {
    "positive": ("status-pos", "高評価"),
    "neutral": ("status-neu", "比較・言及"),
    "negative": ("status-neg", "注意点あり"),
}

SUBREDDIT_LABELS = {
    "FPSAimTrainer": "AIM練習・理論",
    "MouseReview": "マウス",
    "MousepadReview": "マウスパッド・ソール",
}


def _strip_markdown_plain(text: str) -> str:
    """プレビューやメタディスクリプション用に Markdown の強調・見出し記号を除去したプレーンテキストを返す。"""
    s = str(text or "")
    s = re.sub(r"(?m)^#{1,6}\s*", "", s)
    s = re.sub(r"\*\*(.+?)\*\*", r"\1", s)
    s = re.sub(r"__([^_\n]+?)__", r"\1", s)
    s = re.sub(r"(?<!\*)\*([^*\s][^*\n]*?)\*(?!\*)", r"\1", s)
    s = re.sub(r"`([^`\n]+?)`", r"\1", s)
    return s.strip()


def _format_inline_markdown_html(text: str) -> str:
    """テキストをHTMLエスケープした上で、Markdownの太字(**強調**)等を<strong>タグへ自動変換する。"""
    s = html.escape(str(text or ""))
    s = re.sub(r"\*\*(.+?)\*\*", r"<strong>\1</strong>", s)
    s = re.sub(r"__([^_\n]+?)__", r"<strong>\1</strong>", s)
    s = re.sub(r"(?<!\*)\*([^*\s][^*\n]*?)\*(?!\*)", r"<strong>\1</strong>", s)
    s = re.sub(r"`([^`\n]+?)`", r"<code>\1</code>", s)
    return s


def _format_res_body_html(text: str) -> str:
    """コメント本文をHTMLエスケープし、改行・引用行（>）・Markdown強調や見出しを整える。"""
    cleaned = re.sub(r"^(?:0*1|１)\s*(?:名前[:：][^\n]+|[：:][^\n]+)\n+", "", text.strip())
    lines = cleaned.splitlines()
    out_lines: list[str] = []
    for ln in lines:
        s = ln.strip()
        if s.startswith(">") and not s.startswith(">>"):
            q_text = _format_inline_markdown_html(s.lstrip(">").strip())
            out_lines.append(f'<blockquote class="rc-quote">{q_text}</blockquote>')
        else:
            m_head = re.match(r"^#{1,6}\s+(.+)$", s)
            if m_head:
                h_text = _strip_markdown_plain(m_head.group(1))
                out_lines.append(f'<strong>{html.escape(h_text)}</strong>')
            else:
                m_bullet = re.match(r"^[-*]\s+(.+)$", s)
                if m_bullet:
                    out_lines.append("・" + _format_inline_markdown_html(m_bullet.group(1)))
                else:
                    out_lines.append(_format_inline_markdown_html(ln))
    return "<br>".join(out_lines).replace("</blockquote><br>", "</blockquote>")


def _build_reddit_tree_html(art: dict[str, Any]) -> tuple[str, int]:
    """
    記事データの実コメントツリー (`comment_tree`) から、匿名化されたReddit風階層返信ツリーHTMLを生成する。
    戻り値は (HTML文字列, 実コメント数)。
    """
    raw_tree = list(art.get("comment_tree") or [])
    if not raw_tree:
        # セルフテスト等のレガシー形式フォールバック
        for idx, d in enumerate(art.get("dialogue") or [], start=1):
            sp = str(d.get("speaker") or f"海外ユーザー{idx}").removeprefix("u/")
            is_op_flag = bool(d.get("is_op")) or ("スレ主" in sp) or ("(OP)" in sp)
            sp_clean = sp.replace("(OP)", "").strip()
            raw_tree.append({
                "id": str(d.get("id") or f"c{idx}"),
                "parent_id": d.get("parent_id"),
                "depth": int(d.get("depth") or 0),
                "author": sp_clean,
                "flair": str(d.get("flair") or ""),
                "is_op": is_op_flag,
                "score": int(d.get("score") if d.get("score") is not None else 5),
                "body_ja": str(d.get("text") or ""),
            })

    raw_tree = _anonymize_comment_tree(raw_tree)
    known_ids = {str(c.get("id")) for c in raw_tree if c.get("id")}
    author_by_id = {str(c.get("id")): str(c.get("author") or "海外ユーザー") for c in raw_tree if c.get("id")}
    children_map: dict[str | None, list[dict[str, Any]]] = {None: []}

    for c in raw_tree:
        pid = c.get("parent_id")
        pid_str = str(pid) if pid and str(pid) in known_ids else None
        children_map.setdefault(pid_str, []).append(c)

    def _render_node(node: dict[str, Any]) -> str:
        cid = html.escape(str(node.get("id") or ""))
        author_raw = str(node.get("author") or "海外ユーザー").strip()
        author_esc = html.escape(author_raw)
        flair_raw = str(node.get("flair") or "").strip()
        flair_html = f'<span class="rc-flair">{html.escape(flair_raw)}</span>' if flair_raw else ""
        is_op = bool(node.get("is_op"))
        op_html = '<span class="rc-badge-op">OP</span>' if is_op else ""

        pid = node.get("parent_id")
        pid_str = str(pid) if pid and str(pid) in known_ids else None
        reply_to_html = ""
        if pid_str:
            p_author = html.escape(author_by_id.get(pid_str, ""))
            if p_author:
                reply_to_html = f'<span class="rc-reply-to">↳ {p_author} への返信</span>'

        score_val = int(node.get("score") if node.get("score") is not None else 1)
        score_str = f"{score_val:+d} pts" if score_val != 0 else "0 pts"
        score_cls = "rc-score rc-score-high" if score_val >= 15 else "rc-score"

        body_text = str(node.get("body_ja") or node.get("body_en") or "").strip()
        body_html = _format_res_body_html(body_text)

        child_nodes = children_map.get(str(node.get("id")), [])
        if child_nodes:
            inner_children = "\n".join(_render_node(ch) for ch in child_nodes)
            children_block = f'<div class="rc-children">\n{inner_children}\n</div>'
        else:
            children_block = ""

        return (
            f'<div class="rc-node" id="c-{cid}">'
            f'<div class="rc-comment">'
            f'<div class="rc-head">'
            f'<span class="rc-author">{author_esc}</span>'
            f'{op_html}'
            f'{flair_html}'
            f'{reply_to_html}'
            f'<span class="{score_cls}">{score_str}</span>'
            f'</div>'
            f'<div class="rc-body">{body_html}</div>'
            f'</div>'
            f'{children_block}'
            f'</div>'
        )

    roots = children_map.get(None, [])
    tree_html = '<div class="rc-tree">\n' + "\n".join(_render_node(r) for r in roots) + "\n</div>"
    return tree_html, len(raw_tree)


def _format_analysis_html(raw_text: str) -> str:
    """ひとことノート（解説テキスト）の【見出し】や ### 見出しをセクション小見出しに変換し、Markdown強調も整形して段落ごとに組む。"""
    if not raw_text.strip():
        return ""
    blocks: list[str] = []
    for line in raw_text.splitlines():
        s = line.strip()
        if not s:
            continue
        # 先頭の **【見出し】** や ### 【見出し】 等の外枠記号を剥がして判定しやすくする
        s_head_cand = re.sub(r"^#{1,6}\s*", "", s)
        s_head_cand_unbold = re.sub(r"^\*\*(.+?)\*\*$", r"\1", s_head_cand)
        m = re.match(r"^【(.+?)】(.*)$", s_head_cand_unbold)
        if m:
            raw_head = _strip_markdown_plain(m.group(1).strip())
            # 「論点1：〇〇」や「1：〇〇」を「1. 〇〇」に正規化
            raw_head = re.sub(r"^(?:論点|ポイント)\s*(\d+)\s*[：:．.]\s*", r"\1. ", raw_head)
            raw_head = re.sub(r"^(\d+)\s*[：:]\s*", r"\1. ", raw_head)
            head_title = html.escape(raw_head)
            rest_raw = m.group(2).strip().lstrip("*").strip()
            blocks.append(f'<h3 class="analysis-subhead">{head_title}</h3>')
            if rest_raw:
                blocks.append(f'<p class="analysis-para">{_format_inline_markdown_html(rest_raw)}</p>')
            continue
        m_md_head = re.match(r"^#{1,6}\s+(.+)$", s)
        if m_md_head:
            raw_head = _strip_markdown_plain(m_md_head.group(1).strip())
            raw_head = re.sub(r"^(?:論点|ポイント)\s*(\d+)\s*[：:．.]\s*", r"\1. ", raw_head)
            raw_head = re.sub(r"^(\d+)\s*[：:]\s*", r"\1. ", raw_head)
            blocks.append(f'<h3 class="analysis-subhead">{html.escape(raw_head)}</h3>')
            continue
        m_bullet = re.match(r"^[-*]\s+(.+)$", s)
        if m_bullet:
            s = "・" + m_bullet.group(1)
        blocks.append(f'<p class="analysis-para">{_format_inline_markdown_html(s)}</p>')
    return "\n".join(blocks)


def _compute_thread_metrics(art: dict[str, Any]) -> tuple[int, int, int]:
    """記事の実コメント数・総文字数・読了目安（分）を実データから正確に算出する。"""
    tree = art.get("comment_tree") or []
    dialogues = art.get("dialogue") or []
    op_ja = (art.get("op_post_ja") or "").strip()
    comment_count = len(tree) if tree else len(dialogues)
    body_chars = (
        sum(len(str(c.get("body_ja") or "")) for c in tree)
        if tree
        else sum(len(str(d.get("text") or "")) for d in dialogues)
    )
    char_count = (
        len(art.get("title_ja") or "")
        + len(art.get("hook_ja") or "")
        + len(op_ja)
        + sum(len(str(p)) for p in (art.get("consensus_points") or []))
        + body_chars
        + len(art.get("detailed_analysis_ja") or "")
    )
    read_min = max(2, round(char_count / 550))
    return comment_count, char_count, read_min


def build_site(
    articles: list[dict[str, Any]],
    out_dir: Path = DIST_DIR,
    master: dict[str, dict[str, str]] | None = None,
    env: dict[str, str] | None = None,
) -> None:
    """
    公開承認済み (status == 'published') の記事（未公開時はdraftプレビュー）と話題度ランキングから、
    掲示板ログ・テキスト特化型の静的Webサイト（『エイム沼の海外ログ』）を生成する。
    """
    articles_dir = out_dir / "articles"
    articles_dir.mkdir(parents=True, exist_ok=True)
    devices_dir = out_dir / "devices"
    devices_dir.mkdir(parents=True, exist_ok=True)
    ogp_dir = out_dir / "ogp"
    if OGP_ASSETS_DIR.exists():
        ogp_dir.mkdir(parents=True, exist_ok=True)
        for png_file in OGP_ASSETS_DIR.glob("*.png"):
            shutil.copy2(png_file, ogp_dir / png_file.name)
    published = [a for a in articles if a.get("status") == "published"]
    if not published and articles:
        published = list(articles)
    published.sort(key=lambda a: a.get("created_at", ""), reverse=True)
    published_ids = {f"{a.get('id')}.html" for a in published if a.get("id")}
    for old_html in articles_dir.glob("*.html"):
        if old_html.name not in published_ids:
            old_html.unlink(missing_ok=True)
    ranking = aggregate_device_ranking(published, master, env)
    device_hubs, device_hub_by_key = aggregate_device_hubs(published, master, env)
    expected_device_files = {"index.html"} | {f"{h['slug']}.html" for h in device_hubs}
    for old_dev_html in devices_dir.glob("*.html"):
        if old_dev_html.name not in expected_device_files:
            old_dev_html.unlink(missing_ok=True)
    updated_date = dt.datetime.now().strftime("%Y.%m.%d")

    cfg = env if env is not None else os.environ
    site_base_url = (cfg.get("SITE_BASE_URL") or "https://aimswamp.com").strip().rstrip("/")
    feed_link_tag = (
        f'\n  <link rel="alternate" type="application/atom+xml" '
        f'title="エイム沼の海外ログ Atom Feed" '
        f'href="{html.escape(site_base_url)}/feed.xml">'
    )
    ogp_sub_files = {
        "FPSAimTrainer": "ogp-aim.png",
        "MouseReview": "ogp-mouse.png",
        "MousepadReview": "ogp-mousepad.png",
    }

    def _ogp_meta_tags(filename: str) -> tuple[str, str]:
        """OGP画像が存在する場合は summary_large_image 用の og:image / twitter:card タグ群を返す。"""
        if (ogp_dir / filename).exists():
            img_url = html.escape(f"{site_base_url}/ogp/{filename}")
            og_img_tags = (
                f'\n  <meta property="og:image" content="{img_url}">'
                f'\n  <meta property="og:image:width" content="1200">'
                f'\n  <meta property="og:image:height" content="630">'
            )
            tw_card_tags = (
                f'<meta name="twitter:card" content="summary_large_image">'
                f'\n  <meta name="twitter:image" content="{img_url}">'
            )
            return og_img_tags, tw_card_tags
        return "", '<meta name="twitter:card" content="summary">'

    index_og_img_tags, index_tw_card_tags = _ogp_meta_tags("ogp-site.png")
    devices_og_img_tags, devices_tw_card_tags = _ogp_meta_tags("ogp-devices.png")
    google_verify = (cfg.get("GOOGLE_SITE_VERIFICATION") or "").strip()
    google_verify_tag = f'\n  <meta name="google-site-verification" content="{html.escape(google_verify)}">' if google_verify else ""
    ga_id_raw = (cfg.get("GA_MEASUREMENT_ID") or "G-GVJ6WP67D7").strip()
    if ga_id_raw:
        ga_id_esc = html.escape(ga_id_raw)
        ga_head_tag = (
            f'\n  <script async src="https://www.googletagmanager.com/gtag/js?id={ga_id_esc}"></script>'
            f'\n  <script>'
            f'\n    window.dataLayer = window.dataLayer || [];'
            f'\n    function gtag(){{dataLayer.push(arguments);}}'
            f"\n    gtag('js', new Date());"
            f"\n    gtag('config', '{ga_id_esc}');"
            f"\n    document.addEventListener('click', function(e) {{"
            f"\n      var a = e.target && e.target.closest ? e.target.closest('a.shop-btn') : null;"
            f"\n      if (!a || typeof gtag !== 'function') return;"
            f"\n      var store = a.classList.contains('shop-btn-amzn') ? 'amazon' : (a.classList.contains('shop-btn-rktn') ? 'rakuten' : 'other');"
            f"\n      var itemName = a.dataset.itemName || '';"
            f"\n      if (!itemName) {{"
            f"\n        var card = a.closest('.gear-row, .rank-row, .device-summary-box, .device-index-row');"
            f"\n        var nameEl = card ? card.querySelector('.gear-title, .rank-name, .device-hero-name, .device-index-name') : null;"
            f"\n        itemName = nameEl ? nameEl.textContent.trim() : '';"
            f"\n      }}"
            f"\n      gtag('event', 'affiliate_click', {{ store: store, item_name: itemName, link_url: a.href }});"
            f"\n    }});"
            f'\n  </script>'
        )
    else:
        ga_head_tag = ""
    x_account_raw = (cfg.get("X_ACCOUNT_ID") or "").strip().lstrip("@")
    if x_account_raw:
        x_handle_disp = f"@{html.escape(x_account_raw)}"
        x_profile_url = html.escape(f"https://x.com/{urllib.parse.quote(x_account_raw)}")
        x_sidebar_html = (
            f'<section class="x-account-section">'
            f'<div class="section-header"><h2 class="section-title">X (Twitter)</h2></div>'
            f'<div class="x-account-box">'
            f'<a class="x-account-link" href="{x_profile_url}" target="_blank" rel="noopener">{x_handle_disp} ↗</a>'
            f'</div>'
            f'</section>'
        )
        x_footer_html = f'<div>X: <a href="{x_profile_url}" target="_blank" rel="noopener">{x_handle_disp}</a></div>'
    else:
        x_sidebar_html = (
            '<section class="x-account-section">'
            '<div class="section-header"><h2 class="section-title">X (Twitter)</h2></div>'
            '<div class="x-account-box">'
            '<span class="x-account-unset">.env の X_ACCOUNT_ID を設定すると表示されます</span>'
            '</div>'
            '</section>'
        )
        x_footer_html = '<div>X: <span class="x-account-unset">.env の X_ACCOUNT_ID で設定</span></div>'

    font_links = (
        '<link rel="preconnect" href="https://fonts.googleapis.com">\n'
        '  <link rel="preconnect" href="https://fonts.gstatic.com" crossorigin>\n'
        '  <link href="https://fonts.googleapis.com/css2?family=JetBrains+Mono:wght@400;700&family=Shippori+Mincho+B1:wght@700;800&display=optional" rel="stylesheet">'
    )

    css = """/* Hallmark · pre-emit critique: P5 H5 E5 S5 R5 V5 */
/* Hallmark · genre: editorial · macrostructure: Index-First / Long Document · theme: Almanac · enrichment: none · nav: N6 · footer: Ft4 */
:root {
  --color-paper: oklch(96.8% 0.012 85);
  --color-paper-2: oklch(93.8% 0.016 82);
  --color-paper-3: oklch(90.2% 0.020 80);
  --color-ink: oklch(19.5% 0.015 65);
  --color-ink-2: oklch(34.0% 0.018 65);
  --color-ink-muted: oklch(46.0% 0.018 65);
  --color-ink-faint: oklch(60.0% 0.015 65);
  --color-rule: oklch(86.5% 0.012 75);
  --color-rule-strong: oklch(74.0% 0.015 70);
  --color-accent: oklch(47.0% 0.175 30);
  --color-accent-hover: oklch(39.0% 0.175 30);
  --color-accent-soft: oklch(92.5% 0.038 35);
  --color-op-badge: oklch(32.0% 0.085 245);
  --color-op-bg: oklch(94.8% 0.014 85);
  --color-pos: oklch(40.0% 0.115 155);
  --color-pos-bg: oklch(92.8% 0.035 155);
  --color-neu: oklch(40.0% 0.020 65);
  --color-neu-bg: oklch(91.5% 0.015 80);
  --color-neg: oklch(45.0% 0.160 25);
  --color-neg-bg: oklch(93.0% 0.035 25);
  --color-amzn-bg: oklch(22.0% 0.018 65);
  --color-amzn-fg: oklch(97.0% 0.010 85);
  --color-rktn-bg: oklch(44.0% 0.160 28);
  --color-rktn-fg: oklch(97.5% 0.008 85);
  --font-display: 'Shippori Mincho B1', 'Hiragino Mincho ProN', 'Yu Mincho', serif;
  --font-sans: 'BIZ UDPGothic', 'BIZ UDPゴシック', 'Hiragino Kaku Gothic ProN', 'Hiragino Sans', 'Yu Gothic UI', 'Meiryo', sans-serif;
  --font-mono: 'JetBrains Mono', 'Consolas', monospace;
  --space-xs: 0.25rem;
  --space-sm: 0.5rem;
  --space-md: 1rem;
  --space-lg: 1.5rem;
  --space-xl: 2.5rem;
  --space-2xl: 3.5rem;
  --ease-out: cubic-bezier(0.16, 1, 0.3, 1);
  --dur-short: 140ms;
}
*, *::before, *::after { box-sizing: border-box; }
html, body {
  margin: 0;
  padding: 0;
  overflow-x: clip;
  background-color: var(--color-paper);
  color: var(--color-ink);
  font-family: var(--font-sans);
  font-size: 16px;
  line-height: 1.8;
  -webkit-font-smoothing: antialiased;
}
h1, h2, h3, h4 {
  font-family: var(--font-display);
  font-style: normal;
  font-weight: 700;
  color: var(--color-ink);
  overflow-wrap: anywhere;
  min-width: 0;
  margin-top: 0;
}
a {
  color: var(--color-ink);
  text-decoration: underline;
  text-decoration-color: var(--color-rule-strong);
  text-underline-offset: 3px;
  transition: color var(--dur-short) var(--ease-out), text-decoration-color var(--dur-short) var(--ease-out);
}
a:hover {
  color: var(--color-accent);
  text-decoration-color: var(--color-accent);
}
a:focus-visible, button:focus-visible {
  outline: 2px solid var(--color-accent);
  outline-offset: 2px;
}

/* N6 Newspaper Masthead */
.masthead {
  border-bottom: 3px double var(--color-rule-strong);
  background-color: var(--color-paper);
}
.masthead-meta {
  max-width: 1200px;
  margin: 0 auto;
  padding: 0.45rem var(--space-lg);
  display: flex;
  flex-wrap: wrap;
  justify-content: space-between;
  align-items: center;
  gap: var(--space-sm);
  border-bottom: 1px solid var(--color-rule);
  font-family: var(--font-mono);
  font-size: 0.75rem;
  color: var(--color-ink-muted);
  font-variant-numeric: tabular-nums;
}
.masthead-Core {
  max-width: 1200px;
  margin: 0 auto;
  padding: var(--space-lg) var(--space-lg) var(--space-md);
  display: flex;
  flex-wrap: wrap;
  justify-content: space-between;
  align-items: baseline;
  gap: var(--space-md);
}
.site-title {
  font-family: var(--font-display);
  font-size: clamp(1.75rem, 3.4vw, 2.5rem);
  font-weight: 800;
  letter-spacing: -0.02em;
  line-height: 1.15;
  margin: 0;
}
.site-title a {
  text-decoration: none;
  color: var(--color-ink);
}
.site-title a:hover {
  color: var(--color-accent);
}
.site-tagline {
  margin: 0.35rem 0 0;
  font-size: 0.88rem;
  color: var(--color-ink-2);
}
.masthead-Compact {
  max-width: 1200px;
  margin: 0 auto;
  padding: 0.85rem var(--space-lg);
  display: flex;
  flex-wrap: wrap;
  justify-content: space-between;
  align-items: center;
  gap: var(--space-sm);
}
.masthead-Compact-brand {
  font-family: var(--font-display);
  font-size: 1.25rem;
  font-weight: 800;
  text-decoration: none;
}
.back-index-link {
  font-family: var(--font-mono);
  font-size: 0.82rem;
  white-space: nowrap;
  text-decoration: none;
  padding: 0.3rem 0.65rem;
  border: 1px solid var(--color-rule-strong);
  background-color: var(--color-paper-2);
}
.back-index-link:hover {
  background-color: var(--color-ink);
  color: var(--color-paper);
}

/* Filter Strip (Sharp Tabular Bar) */
.filter-strip-wrap {
  border-top: 1px solid var(--color-rule);
  background-color: var(--color-paper-2);
}
.filter-strip {
  max-width: 1200px;
  margin: 0 auto;
  padding: 0 var(--space-lg);
  display: flex;
  flex-wrap: wrap;
  gap: 0;
}
.filter-tab {
  appearance: none;
  background: transparent;
  border: none;
  border-right: 1px solid var(--color-rule);
  border-bottom: 2px solid transparent;
  padding: 0.65rem 1.1rem;
  font-family: var(--font-sans);
  font-size: 0.84rem;
  font-weight: 700;
  color: var(--color-ink-2);
  cursor: pointer;
  white-space: nowrap;
  transition: background-color var(--dur-short) var(--ease-out), color var(--dur-short) var(--ease-out);
}
.filter-tab:first-child {
  border-left: 1px solid var(--color-rule);
}
.filter-tab:hover {
  background-color: var(--color-paper-3);
  color: var(--color-ink);
}
.filter-tab.active {
  background-color: var(--color-paper);
  color: var(--color-accent);
  border-bottom-color: var(--color-accent);
}

/* Main Grid Layout */
.page-wrap {
  max-width: 1200px;
  margin: 0 auto;
  padding: var(--space-xl) var(--space-lg);
}
.index-grid {
  display: grid;
  grid-template-columns: minmax(0, 1fr) 360px;
  gap: var(--space-2xl);
  align-items: start;
}
@media (max-width: 960px) {
  .index-grid {
    grid-template-columns: minmax(0, 1fr);
    gap: var(--space-xl);
  }
}
.article-grid {
  display: grid;
  grid-template-columns: minmax(0, 1fr) 360px;
  gap: var(--space-2xl);
  align-items: start;
}
@media (max-width: 1080px) {
  .article-grid {
    grid-template-columns: minmax(0, 1fr);
    gap: var(--space-xl);
  }
}

.section-header {
  border-bottom: 1px solid var(--color-rule-strong);
  padding-bottom: 0.55rem;
  margin-bottom: 0;
  display: flex;
  flex-wrap: wrap;
  justify-content: space-between;
  align-items: center;
  gap: var(--space-sm);
}
.section-title {
  font-size: 1.2rem;
  line-height: 1.35;
  letter-spacing: 0.01em;
  margin: 0;
}
.section-sub {
  font-family: var(--font-mono);
  font-size: 0.75rem;
  color: var(--color-ink-muted);
  font-variant-numeric: tabular-nums;
}

/* Index Thread Rows (No Rounded Cards) */
.thread-index-row {
  padding: var(--space-lg) 0;
  border-bottom: 1px solid var(--color-rule);
}
.thread-meta-bar {
  font-family: var(--font-mono);
  font-size: 0.76rem;
  color: var(--color-ink-muted);
  font-variant-numeric: tabular-nums;
  display: flex;
  flex-wrap: wrap;
  align-items: center;
  gap: 0.65rem;
  margin-bottom: 0.4rem;
}
.sub-tag {
  font-family: var(--font-mono);
  font-weight: 700;
  color: var(--color-accent);
  letter-spacing: 0.02em;
  text-decoration: none;
}
a.sub-tag:hover {
  color: var(--color-accent-hover);
  text-decoration: underline;
}
.meta-sep {
  color: var(--color-ink-faint);
}
.index-thread-title {
  font-size: 1.32rem;
  line-height: 1.45;
  margin: 0 0 0.55rem;
}
.index-thread-title a {
  text-decoration: none;
}
.index-thread-title a:hover {
  color: var(--color-accent);
  text-decoration: underline;
}
.index-thread-hook {
  margin: 0 0 0.85rem;
  font-size: 0.94rem;
  color: var(--color-ink-2);
}
.log-preview-box {
  background-color: var(--color-paper-2);
  border-top: 1px solid var(--color-rule);
  border-bottom: 1px solid var(--color-rule);
  padding: 0.7rem 0.95rem;
  margin-bottom: 0.75rem;
  font-size: 0.86rem;
}
.log-preview-line {
  margin-bottom: 0.35rem;
  line-height: 1.6;
}
.log-preview-line:last-child {
  margin-bottom: 0;
}
.preview-num {
  font-family: var(--font-mono);
  font-weight: 700;
  color: var(--color-ink-muted);
  font-variant-numeric: tabular-nums;
  margin-right: 0.35rem;
}
.preview-speaker {
  font-weight: 700;
  color: var(--color-pos);
  margin-right: 0.4rem;
}
.thread-footer-bar {
  display: flex;
  flex-wrap: wrap;
  justify-content: space-between;
  align-items: flex-end;
  gap: var(--space-sm);
}
.gear-inline-list {
  display: flex;
  flex-wrap: wrap;
  gap: 0.4rem;
}
.gear-chip {
  font-family: var(--font-mono);
  font-size: 0.73rem;
  padding: 0.1rem 0.45rem;
  border: 1px solid var(--color-rule-strong);
  background-color: var(--color-paper);
  color: var(--color-ink-2);
  text-decoration: none;
  cursor: pointer;
  transition: background-color var(--dur-short) var(--ease-out), color var(--dur-short) var(--ease-out), border-color var(--dur-short) var(--ease-out);
}
a.gear-chip:hover {
  background-color: var(--color-accent);
  border-color: var(--color-accent);
  color: var(--color-paper);
  text-decoration: none;
}
.read-log-link {
  font-family: var(--font-sans);
  font-size: 0.86rem;
  font-weight: 700;
  color: var(--color-accent);
  text-decoration: none;
  white-space: nowrap;
  margin-left: auto;
}
.read-log-link:hover {
  color: var(--color-accent-hover);
  text-decoration: underline;
}

/* Sidebar Search & Device Ledger */
.ledger-aside {
  min-width: 0;
}
.search-box-wrap {
  margin: var(--space-md) 0 var(--space-xl);
}
.search-input {
  width: 100%;
  padding: 0.6rem 0.8rem;
  font-family: var(--font-sans);
  font-size: 0.88rem;
  color: var(--color-ink);
  background-color: var(--color-paper-2);
  border: 1px solid var(--color-rule-strong);
  border-radius: 0;
}
.search-input::placeholder {
  color: var(--color-ink-muted);
}
.search-input:focus {
  outline: 2px solid var(--color-accent);
  outline-offset: 0;
  background-color: var(--color-paper);
}
.search-status {
  margin-top: 0.35rem;
  font-family: var(--font-mono);
  font-size: 0.74rem;
  color: var(--color-ink-muted);
  min-height: 1.2em;
}
.ledger-lead {
  margin: 0.5rem 0 var(--space-md);
  font-size: 0.82rem;
  color: var(--color-ink-muted);
  line-height: 1.6;
}
.rank-row {
  padding: 0.9rem 0;
  border-bottom: 1px solid var(--color-rule);
}
.rank-head {
  display: flex;
  justify-content: space-between;
  align-items: baseline;
  gap: var(--space-xs);
  margin-bottom: 0.2rem;
}
.rank-no {
  font-family: var(--font-mono);
  font-size: 0.85rem;
  font-weight: 700;
  color: var(--color-accent);
  font-variant-numeric: tabular-nums;
  margin-right: 0.4rem;
}
.rank-name {
  font-weight: 700;
  font-size: 0.96rem;
}
.rank-cat {
  font-family: var(--font-mono);
  font-size: 0.68rem;
  color: var(--color-ink-muted);
  white-space: nowrap;
}
.rank-stats {
  font-family: var(--font-mono);
  font-size: 0.74rem;
  color: var(--color-pos);
  font-variant-numeric: tabular-nums;
  margin-bottom: 0.3rem;
}
.rank-comment {
  margin: 0 0 0.55rem;
  font-size: 0.82rem;
  color: var(--color-ink-2);
  line-height: 1.55;
}
.shop-actions {
  display: flex;
  flex-wrap: wrap;
  gap: 0.45rem;
}
.shop-btn {
  display: inline-block;
  padding: 0.32rem 0.7rem;
  font-family: var(--font-sans);
  font-size: 0.76rem;
  font-weight: 700;
  text-decoration: none;
  white-space: nowrap;
  border: 1px solid var(--color-rule-strong);
  transition: background-color var(--dur-short) var(--ease-out), color var(--dur-short) var(--ease-out);
}
.shop-btn-amzn {
  background-color: var(--color-amzn-bg);
  color: var(--color-amzn-fg);
  border-color: var(--color-amzn-bg);
}
.shop-btn-amzn:hover {
  background-color: var(--color-ink-2);
  color: var(--color-amzn-fg);
}
.shop-btn-rktn {
  background-color: var(--color-rktn-bg);
  color: var(--color-rktn-fg);
  border-color: var(--color-rktn-bg);
}
.shop-btn-rktn:hover {
  background-color: var(--color-accent-hover);
  color: var(--color-rktn-fg);
}

/* Article / Thread Page (Long Document + Forum Log) */
.article-wrap {
  max-width: 1200px;
  margin: 0 auto;
  padding: var(--space-xl) var(--space-lg);
}
.article-main {
  min-width: 0;
}
.thread-header {
  border-bottom: 1px solid var(--color-rule-strong);
  padding-bottom: var(--space-lg);
  margin-bottom: var(--space-xl);
}
.thread-title {
  font-size: clamp(1.5rem, 2.8vw, 2.05rem);
  line-height: 1.38;
  margin: 0.4rem 0 0.75rem;
}
.thread-source-line {
  font-family: var(--font-mono);
  font-size: 0.78rem;
  color: var(--color-ink-muted);
  margin: 0;
  overflow-wrap: anywhere;
}

/* Consensus Summary Block */
.consensus-sheet {
  background-color: var(--color-paper-2);
  border: 1px solid var(--color-rule);
  padding: var(--space-lg);
  margin-bottom: var(--space-2xl);
}
.consensus-hook {
  font-weight: 700;
  font-size: 1.02rem;
  color: var(--color-ink);
  margin: 0 0 var(--space-md);
  line-height: 1.7;
}
.consensus-head {
  font-family: var(--font-mono);
  font-size: 0.78rem;
  font-weight: 700;
  letter-spacing: 0.04em;
  color: var(--color-accent);
  margin: 0 0 0.5rem;
}
.consensus-list {
  margin: 0;
  padding-left: 1.25rem;
}
.consensus-list li {
  margin-bottom: 0.4rem;
  font-size: 0.94rem;
  color: var(--color-ink-2);
}
.consensus-list li:last-child {
  margin-bottom: 0;
}

/* Reddit-Style Comment Tree & OP Post */
.thread-log-section {
  margin-bottom: var(--space-2xl);
}
.rc-op-post {
  background-color: var(--color-op-bg);
  padding: 1.25rem 1.35rem;
  border: 1px solid var(--color-rule);
  margin-top: var(--space-md);
  margin-bottom: var(--space-lg);
}
.rc-op-media {
  margin-top: 0.9rem;
  padding-top: 0.75rem;
  border-top: 1px solid var(--color-rule);
  font-size: 0.85rem;
}
.rc-op-media-list {
  list-style: none;
  margin: 0;
  padding: 0;
  display: flex;
  flex-wrap: wrap;
  gap: 0.6rem;
}
.rc-op-media-link {
  display: inline-block;
  font-family: var(--font-sans);
  font-size: 0.8rem;
  font-weight: 700;
  color: var(--color-accent);
  background-color: var(--color-paper);
  border: 1px solid var(--color-rule-strong);
  padding: 0.25rem 0.65rem;
  text-decoration: none;
  transition: background-color var(--dur-short) var(--ease-out), color var(--dur-short) var(--ease-out);
}
.rc-op-media-link:hover {
  background-color: var(--color-accent);
  border-color: var(--color-accent);
  color: var(--color-paper);
  text-decoration: none;
}
.rc-head {
  font-family: var(--font-mono);
  font-size: 0.78rem;
  font-variant-numeric: tabular-nums;
  display: flex;
  flex-wrap: wrap;
  align-items: center;
  gap: 0.5rem;
  margin-bottom: 0.45rem;
}
.rc-author {
  font-weight: 700;
  font-size: 0.84rem;
  color: var(--color-ink);
}
.rc-badge-op {
  font-family: var(--font-mono);
  font-size: 0.7rem;
  font-weight: 700;
  padding: 0.08rem 0.45rem;
  background-color: var(--color-op-badge);
  color: var(--color-paper);
  letter-spacing: 0.02em;
}
.rc-flair {
  font-family: var(--font-mono);
  font-size: 0.71rem;
  padding: 0.06rem 0.45rem;
  background-color: var(--color-paper-2);
  border: 1px solid var(--color-rule-strong);
  color: var(--color-ink-2);
}
.rc-reply-to {
  font-family: var(--font-sans);
  font-size: 0.74rem;
  color: var(--color-ink-muted);
}
.rc-score {
  color: var(--color-ink-muted);
  font-size: 0.75rem;
  margin-left: auto;
}
.rc-score-high {
  color: var(--color-accent);
  font-weight: 700;
}
.rc-body {
  font-size: 0.97rem;
  line-height: 1.85;
  color: var(--color-ink);
  max-width: 68ch;
  overflow-wrap: anywhere;
}
.rc-quote {
  margin: 0.4rem 0;
  padding: 0.25rem 0.75rem;
  border-left: 2px solid var(--color-rule-strong);
  background-color: var(--color-paper-2);
  color: var(--color-ink-2);
  font-size: 0.91rem;
}
.rc-tree {
  margin-top: var(--space-sm);
}
.rc-tree > .rc-node {
  padding: 1.05rem 0;
  border-bottom: 1px solid var(--color-rule);
}
.rc-children {
  margin-top: 0.65rem;
  margin-left: 0.55rem;
  padding-left: 1.15rem;
  border-left: 1px solid var(--color-rule);
  transition: border-color var(--dur-short) var(--ease-out);
}
.rc-children:hover {
  border-left-color: var(--color-rule-strong);
}
.rc-children .rc-node {
  padding: 0.7rem 0 0.25rem;
  border-top: 1px solid oklch(90.0% 0.010 75);
}
.rc-children .rc-node:first-child {
  border-top: none;
}
@media (max-width: 600px) {
  .rc-children {
    margin-left: 0.25rem;
    padding-left: 0.75rem;
  }
}

/* Editorial Deep Analysis Note */
.analysis-section {
  margin-bottom: var(--space-2xl);
}
.analysis-prose {
  max-width: 66ch;
  margin-top: var(--space-md);
}
.analysis-subhead {
  font-family: var(--font-display);
  font-size: 1.18rem;
  font-weight: 700;
  line-height: 1.4;
  margin: var(--space-lg) 0 0.5rem;
  padding-bottom: 0.25rem;
  border-bottom: 1px solid var(--color-rule);
}
.analysis-para {
  margin: 0 0 1.1rem;
  font-size: 0.97rem;
  line-height: 1.9;
  color: var(--color-ink-2);
}

/* Mentioned Gear Specification Table */
.gear-section {
  margin-bottom: var(--space-xl);
}
.gear-section-mobile-top {
  display: none;
}
@media (max-width: 1080px) {
  .gear-section-mobile-top {
    display: block;
    margin-bottom: var(--space-2xl);
  }
  .ledger-aside .gear-section-has-items {
    display: none;
  }
}

/* Featured Threads Section (Top Page Pickup) */
.featured-section {
  margin-bottom: var(--space-2xl);
}
.featured-list {
  border-bottom: 1px solid var(--color-rule-strong);
}
.featured-list .featured-last-visible,
.featured-list .thread-index-row:last-child {
  border-bottom: none;
}
.gear-section > .analysis-para {
  margin-top: var(--space-md);
}
.gear-row {
  padding: 0.95rem 0;
  border-bottom: 1px solid var(--color-rule);
}
.gear-meta-line {
  display: flex;
  flex-wrap: wrap;
  align-items: center;
  gap: 0.5rem;
  margin-bottom: 0.3rem;
}
.gear-cat-code {
  font-family: var(--font-mono);
  font-size: 0.72rem;
  font-weight: 700;
  color: var(--color-ink-muted);
  border: 1px solid var(--color-rule-strong);
  padding: 0.08rem 0.45rem;
}
.status-tag {
  font-family: var(--font-sans);
  font-size: 0.73rem;
  font-weight: 700;
  padding: 0.1rem 0.5rem;
}
.status-pos {
  background-color: var(--color-pos-bg);
  color: var(--color-pos);
}
.status-neu {
  background-color: var(--color-neu-bg);
  color: var(--color-neu);
}
.status-neg {
  background-color: var(--color-neg-bg);
  color: var(--color-neg);
}
.gear-title {
  font-family: var(--font-display);
  font-size: 1.05rem;
  font-weight: 700;
  line-height: 1.4;
  margin: 0 0 0.3rem;
}
.gear-title-link {
  text-decoration: none;
  color: var(--color-ink);
}
.gear-title-link:hover {
  color: var(--color-accent);
  text-decoration: underline;
}
.gear-desc {
  margin: 0 0 0.55rem;
  font-size: 0.85rem;
  color: var(--color-ink-2);
  line-height: 1.6;
}

/* X Account Section (Sidebar & Footer) */
.x-account-section {
  margin-top: var(--space-xl);
}
.x-account-box {
  margin-top: var(--space-sm);
  padding: 0.65rem 0;
}
.x-account-link {
  display: inline-block;
  font-family: var(--font-mono);
  font-size: 0.85rem;
  font-weight: 700;
  color: var(--color-ink);
  background-color: var(--color-paper-2);
  border: 1px solid var(--color-rule-strong);
  padding: 0.35rem 0.8rem;
  text-decoration: none;
  transition: background-color var(--dur-short) var(--ease-out), color var(--dur-short) var(--ease-out);
}
.x-account-link:hover {
  background-color: var(--color-ink);
  color: var(--color-paper);
  text-decoration: none;
}
.x-account-unset {
  font-family: var(--font-mono);
  font-size: 0.78rem;
  color: var(--color-ink-muted);
}

/* Related Threads Navigation (For Longer Site Stay) */
.related-section {
  margin-bottom: var(--space-xl);
}
.related-list {
  list-style: none;
  margin: 0;
  padding: 0;
}
.related-item {
  padding: 0.85rem 0;
  border-bottom: 1px solid var(--color-rule);
  display: flex;
  flex-direction: column;
  align-items: flex-start;
  gap: 0.28rem;
}
.related-link {
  font-family: var(--font-display);
  font-weight: 700;
  font-size: 1.02rem;
  line-height: 1.45;
  text-decoration: none;
}
.related-link:hover {
  color: var(--color-accent);
  text-decoration: underline;
}

/* Pagination & Back-to-top Controls */
.pagination-bar {
  margin-top: var(--space-lg);
  padding-top: var(--space-md);
  display: flex;
  flex-wrap: wrap;
  justify-content: space-between;
  align-items: center;
  gap: var(--space-sm);
}
.page-info {
  font-family: var(--font-mono);
  font-size: 0.78rem;
  color: var(--color-ink-muted);
  font-variant-numeric: tabular-nums;
}
.page-btn-group {
  display: flex;
  flex-wrap: wrap;
  gap: 0.35rem;
}
.page-btn {
  appearance: none;
  background-color: var(--color-paper-2);
  border: 1px solid var(--color-rule-strong);
  padding: 0.35rem 0.75rem;
  font-family: var(--font-mono);
  font-size: 0.8rem;
  font-weight: 700;
  color: var(--color-ink-2);
  cursor: pointer;
  font-variant-numeric: tabular-nums;
  transition: background-color var(--dur-short) var(--ease-out), color var(--dur-short) var(--ease-out);
}
.page-btn:hover:not(:disabled) {
  background-color: var(--color-ink);
  color: var(--color-paper);
}
.page-btn.active {
  background-color: var(--color-accent);
  border-color: var(--color-accent);
  color: var(--color-paper);
}
.page-btn:disabled {
  opacity: 0.4;
  cursor: default;
}
.back-to-top-wrap {
  margin-top: var(--space-2xl);
  padding-top: var(--space-md);
  border-top: 1px solid var(--color-rule);
  display: flex;
  flex-wrap: wrap;
  justify-content: space-between;
  align-items: center;
  gap: var(--space-sm);
}
.back-to-top-btn {
  appearance: none;
  background-color: var(--color-paper-2);
  border: 1px solid var(--color-rule-strong);
  padding: 0.45rem 0.95rem;
  font-family: var(--font-sans);
  font-size: 0.8rem;
  font-weight: 700;
  color: var(--color-ink-2);
  cursor: pointer;
  margin-left: auto;
  transition: background-color var(--dur-short) var(--ease-out), color var(--dur-short) var(--ease-out);
}
.back-to-top-btn:hover {
  background-color: var(--color-ink);
  color: var(--color-paper);
}
.share-group {
  display: inline-flex;
  flex-wrap: wrap;
  align-items: center;
  gap: 0.35rem;
}
.thread-meta-bar .share-group {
  margin-left: auto;
}
.share-btn {
  appearance: none;
  background-color: var(--color-paper-2);
  border: 1px solid var(--color-rule-strong);
  padding: 0.22rem 0.55rem;
  font-family: var(--font-mono);
  font-size: 0.72rem;
  font-weight: 700;
  color: var(--color-ink-2);
  cursor: pointer;
  text-decoration: none;
  line-height: 1.4;
  transition: background-color var(--dur-short) var(--ease-out), color var(--dur-short) var(--ease-out);
}
.share-btn:hover {
  background-color: var(--color-ink);
  color: var(--color-paper);
}

/* Ft4 Dense Colophon Footer */
.colophon {
  border-top: 3px double var(--color-rule-strong);
  background-color: var(--color-paper-2);
  margin-top: var(--space-2xl);
  padding: var(--space-xl) var(--space-lg);
}
.colophon-inner {
  max-width: 1200px;
  margin: 0 auto;
  font-size: 0.8rem;
  color: var(--color-ink-muted);
  line-height: 1.7;
  display: grid;
  grid-template-columns: minmax(0, 2fr) minmax(0, 1fr);
  gap: var(--space-lg);
}
@media (max-width: 768px) {
  .colophon-inner {
    grid-template-columns: minmax(0, 1fr);
  }
}
.colophon-title {
  font-family: var(--font-display);
  font-weight: 700;
  font-size: 0.95rem;
  color: var(--color-ink);
  margin: 0 0 0.35rem;
}
.colophon-mono {
  font-family: var(--font-mono);
  font-size: 0.74rem;
  font-variant-numeric: tabular-nums;
}
.section-archive-link {
  font-family: var(--font-mono);
  font-size: 0.78rem;
  color: var(--color-ink-muted);
  text-decoration: none;
  white-space: nowrap;
}
.section-archive-link:hover {
  color: var(--color-accent);
  text-decoration: underline;
}

/* 全スレッド索引 (archive.html) */
.archive-wrap {
  max-width: 960px;
  margin: 0 auto;
  padding: var(--space-xl) var(--space-lg);
}
.archive-head {
  padding-bottom: var(--space-md);
  border-bottom: 2px solid var(--color-rule-strong);
  margin-bottom: var(--space-lg);
}
.archive-title {
  font-size: clamp(1.45rem, 2.8vw, 1.95rem);
  margin: 0 0 0.4rem;
}
.archive-lead {
  margin: 0 0 0.9rem;
  font-size: 0.9rem;
  color: var(--color-ink-2);
}
.archive-jump-nav {
  display: flex;
  flex-wrap: wrap;
  gap: 0.5rem;
}
.archive-jump-link {
  font-family: var(--font-sans);
  font-size: 0.82rem;
  font-weight: 700;
  text-decoration: none;
  padding: 0.3rem 0.7rem;
  border: 1px solid var(--color-rule-strong);
  background-color: var(--color-paper-2);
  color: var(--color-ink-2);
}
.archive-jump-link:hover {
  background-color: var(--color-ink);
  color: var(--color-paper);
}
.archive-cat-section {
  margin-top: var(--space-xl);
}
.archive-list {
  list-style: none;
  margin: 0;
  padding: 0;
}
.archive-item {
  display: grid;
  grid-template-columns: 3.4rem minmax(0, 1fr);
  gap: 0.25rem 0.75rem;
  padding: 0.7rem 0;
  border-bottom: 1px solid var(--color-rule);
  align-items: baseline;
}
.archive-num {
  font-family: var(--font-mono);
  font-size: 0.78rem;
  color: var(--color-ink-muted);
  font-variant-numeric: tabular-nums;
}
.archive-link {
  font-family: var(--font-display);
  font-size: 1rem;
  font-weight: 700;
  line-height: 1.45;
  text-decoration: none;
  color: var(--color-ink);
}
.archive-link:hover {
  color: var(--color-accent);
  text-decoration: underline;
}
.archive-meta {
  grid-column: 2;
  font-family: var(--font-mono);
  font-size: 0.74rem;
  color: var(--color-ink-muted);
  display: flex;
  flex-wrap: wrap;
  gap: 0.3rem 0.65rem;
}
@media (max-width: 600px) {
  .archive-item {
    grid-template-columns: minmax(0, 1fr);
  }
  .archive-meta {
    grid-column: auto;
  }
}

/* デバイス別・海外評判まとめハブ (devices/*.html & devices/index.html) */
.rank-name-link {
  color: var(--color-ink);
  text-decoration: none;
}
.rank-name-link:hover {
  color: var(--color-accent);
  text-decoration: underline;
}
.gear-hub-link-row {
  margin: 0 0 0.55rem;
}
.gear-hub-link {
  font-family: var(--font-mono);
  font-size: 0.74rem;
  font-weight: 700;
  color: var(--color-accent);
  text-decoration: none;
}
.gear-hub-link:hover {
  text-decoration: underline;
}
.device-summary-box {
  background-color: var(--color-paper-2);
  border: 1px solid var(--color-rule);
  padding: var(--space-md) var(--space-lg);
  margin-bottom: var(--space-xl);
}
.device-stat-grid {
  display: grid;
  grid-template-columns: repeat(4, minmax(0, 1fr));
  gap: 0.75rem;
  padding-bottom: var(--space-md);
  margin-bottom: var(--space-md);
  border-bottom: 1px solid var(--color-rule);
}
@media (max-width: 600px) {
  .device-stat-grid {
    grid-template-columns: repeat(2, minmax(0, 1fr));
  }
}
.device-stat-item {
  display: flex;
  flex-direction: column;
  gap: 0.15rem;
}
.device-stat-val {
  font-family: var(--font-mono);
  font-size: 1.35rem;
  font-weight: 700;
  color: var(--color-ink);
  font-variant-numeric: tabular-nums;
  line-height: 1.2;
}
.device-stat-val.is-pos {
  color: var(--color-pos);
}
.device-stat-val.is-neg {
  color: var(--color-neg);
}
.device-stat-lbl {
  font-family: var(--font-mono);
  font-size: 0.72rem;
  color: var(--color-ink-muted);
}
.device-summary-lead {
  margin: 0 0 var(--space-md);
  font-size: 0.96rem;
  line-height: 1.75;
  color: var(--color-ink-2);
}
.device-reviews-section {
  margin-bottom: var(--space-2xl);
}
.device-review-group {
  margin-top: var(--space-lg);
}
.device-review-group-head {
  display: flex;
  align-items: center;
  gap: 0.5rem;
  margin-bottom: 0.5rem;
}
.device-review-list {
  list-style: none;
  margin: 0;
  padding: 0;
}
.device-review-item {
  padding: 0.75rem 0;
  border-bottom: 1px solid var(--color-rule);
}
.device-review-text {
  margin: 0 0 0.25rem;
  font-size: 0.94rem;
  line-height: 1.7;
  color: var(--color-ink);
}
.device-review-src {
  font-family: var(--font-mono);
  font-size: 0.74rem;
  color: var(--color-ink-muted);
}
.device-review-src a {
  color: var(--color-ink-2);
}
.device-threads-section {
  margin-bottom: var(--space-2xl);
}
.device-thread-hook {
  margin: 0.15rem 0 0.25rem;
  font-size: 0.87rem;
  line-height: 1.65;
  color: var(--color-ink-2);
}
.co-device-section {
  margin-bottom: var(--space-xl);
}
.co-device-list {
  list-style: none;
  margin: 0;
  padding: 0;
}
.co-device-item {
  display: flex;
  justify-content: space-between;
  align-items: baseline;
  gap: 0.5rem;
  padding: 0.55rem 0;
  border-bottom: 1px solid var(--color-rule);
}
.co-device-link {
  font-family: var(--font-sans);
  font-size: 0.86rem;
  font-weight: 700;
  color: var(--color-ink);
  text-decoration: none;
}
.co-device-link:hover {
  color: var(--color-accent);
  text-decoration: underline;
}
.co-device-meta {
  font-family: var(--font-mono);
  font-size: 0.72rem;
  color: var(--color-ink-muted);
  white-space: nowrap;
}
.device-index-list {
  margin-top: var(--space-md);
}
.device-index-row {
  display: grid;
  grid-template-columns: minmax(0, 1fr) auto;
  gap: 0.5rem 1rem;
  padding: 1rem 0;
  border-bottom: 1px solid var(--color-rule);
  align-items: start;
}
@media (max-width: 700px) {
  .device-index-row {
    grid-template-columns: minmax(0, 1fr);
  }
}
.device-index-name {
  font-family: var(--font-display);
  font-size: 1.12rem;
  font-weight: 700;
  line-height: 1.4;
  margin: 0 0 0.25rem;
}
.device-index-name a {
  text-decoration: none;
  color: var(--color-ink);
}
.device-index-name a:hover {
  color: var(--color-accent);
  text-decoration: underline;
}
.device-index-stats {
  font-family: var(--font-mono);
  font-size: 0.75rem;
  color: var(--color-ink-muted);
  margin-bottom: 0.35rem;
}
.device-index-comment {
  margin: 0;
  font-size: 0.86rem;
  line-height: 1.6;
  color: var(--color-ink-2);
}
html.is-filtering #thread-list-section {
  visibility: hidden;
}
"""
    (out_dir / "style.css").write_text(css, encoding="utf-8")
    css_hash = hashlib.sha256(css.encode("utf-8")).hexdigest()[:8]
    root_css_tag = f'<link rel="stylesheet" href="style.css?v={css_hash}">'
    sub_css_tag = f'<link rel="stylesheet" href="../style.css?v={css_hash}">'

    # 各記事のデバイス名セット（正規化済み）を事前計算し、関連スレッド選出に使う
    article_dev_sets: list[set[str]] = [
        {
            normalize_product_name_jp(str(d.get("name") or ""))
            for d in (a.get("devices") or [])
            if normalize_product_name_jp(str(d.get("name") or ""))
        }
        for a in published
    ]

    # 各記事の個別HTMLページ生成
    for idx_art, art in enumerate(published):
        art_id = html.escape(str(art["id"]))
        title = html.escape(_strip_markdown_plain(art.get("title_ja", "")))
        sub_raw = str(art.get("subreddit", ""))
        sub_label = html.escape(SUBREDDIT_LABELS.get(sub_raw, "海外FPS議論"))
        hook = _format_inline_markdown_html(art.get("hook_ja", ""))
        total_comments, char_count, read_min = _compute_thread_metrics(art)

        points_html = "".join(
            f"<li>{_format_inline_markdown_html(p)}</li>"
            for p in art.get("consensus_points", [])
        )

        # スレ主（OP）の相談・投稿本文ブロック + 添付画像URL誘導 + 匿名化された実コメントツリーHTMLの組み立て
        op_text = (art.get("op_post_ja") or "").strip()
        op_flair_raw = str(art.get("op_flair") or "").strip()
        if not op_flair_raw:
            for c_node in art.get("comment_tree") or []:
                if c_node.get("is_op") and c_node.get("flair"):
                    op_flair_raw = str(c_node["flair"]).strip()
                    break
        op_flair_html = f'<span class="rc-flair">{html.escape(op_flair_raw)}</span>' if op_flair_raw else ""

        img_urls = [str(u).strip() for u in (art.get("image_urls") or []) if str(u).strip()]
        op_media_html = ""
        if img_urls:
            video_count = sum(1 for u in img_urls if _is_video_url(u))
            image_count = len(img_urls) - video_count
            v_idx = 0
            i_idx = 0
            media_li_list: list[str] = []
            for u in img_urls:
                if _is_video_url(u):
                    v_idx += 1
                    lbl = f"添付動画{v_idx}を見る ↗" if video_count > 1 else "添付動画を見る ↗"
                else:
                    i_idx += 1
                    lbl = f"添付画像{i_idx}を見る ↗" if image_count > 1 else "添付画像を見る ↗"
                media_li_list.append(
                    f'<li><a class="rc-op-media-link" href="{html.escape(u)}" target="_blank" rel="noopener">{lbl}</a></li>'
                )
            op_media_html = (
                f'<div class="rc-op-media">'
                f'<ul class="rc-op-media-list">{"".join(media_li_list)}</ul>'
                f'</div>'
            )

        op_block_html = ""
        if op_text or op_media_html:
            op_body_html = _format_res_body_html(op_text) if op_text else ""
            op_block_html = (
                f'<div class="rc-op-post" id="op-post">'
                f'<div class="rc-head">'
                f'<span class="rc-author">スレ主</span>'
                f'<span class="rc-badge-op">OP</span>'
                f'{op_flair_html}'
                f'</div>'
                f'<div class="rc-body">{op_body_html}</div>'
                f'{op_media_html}'
                f'</div>'
            )

        tree_html, actual_comment_count = _build_reddit_tree_html(art)
        dialogue_html = op_block_html + "\n" + tree_html
        analysis_html = _format_analysis_html(art.get("detailed_analysis_ja", ""))

        devices_html = ""
        for dev in art.get("devices", []):
            d_name = normalize_product_name_jp(dev.get("name", ""))
            if not d_name:
                continue
            cat_key = dev.get("category", "other")
            cat_label = CATEGORY_LABELS.get(cat_key, cat_key)
            sent_cls, sent_label = SENTIMENT_BADGES.get(dev.get("sentiment", "neutral"), SENTIMENT_BADGES["neutral"])
            links = build_affiliate_urls(d_name, master, env)
            clean_desc = _clean_device_comment_ja(dev.get("comment_ja", ""))
            hub = device_hub_by_key.get(_canonical_device_key(d_name))
            if hub:
                d_q_href = html.escape(f"../devices/{hub['slug']}.html")
                hub_row_html = (
                    f'<div class="gear-hub-link-row">'
                    f'<a class="gear-hub-link" href="{d_q_href}">海外評判まとめ（{hub["mentions"]}スレッド集計） →</a>'
                    f'</div>'
                )
            else:
                d_q_href = html.escape(f"../index.html?q={urllib.parse.quote(d_name)}")
                hub_row_html = ""
            d_name_esc = html.escape(d_name)
            devices_html += f"""
            <div class="gear-row">
              <div class="gear-meta-line">
                <span class="gear-cat-code">{html.escape(cat_label)}</span>
                <span class="status-tag {sent_cls}">{html.escape(sent_label)}</span>
              </div>
              <h3 class="gear-title"><a class="gear-title-link" href="{d_q_href}">{d_name_esc}</a></h3>
              <p class="gear-desc">{html.escape(clean_desc)}</p>
              {hub_row_html}
              <div class="shop-actions">
                <a class="shop-btn shop-btn-amzn" data-item-name="{d_name_esc}" href="{html.escape(links["amazon_url"])}" target="_blank" rel="nofollow sponsored noopener">Amazonで見る ↗</a>
                <a class="shop-btn shop-btn-rktn" data-item-name="{d_name_esc}" href="{html.escape(links["rakuten_url"])}" target="_blank" rel="nofollow sponsored noopener">楽天で見る ↗</a>
              </div>
            </div>
            """

        # 他のスレッドへの回遊リスト（前後記事の連結＋共通デバイス/同カテゴリ優先で最大5件）
        other_threads_html = ""
        cur_id = str(art.get("id") or "")
        cur_sub = str(art.get("subreddit") or "")
        cur_devs = article_dev_sets[idx_art]
        selected_indices: list[int] = []
        seen_indices: set[int] = {idx_art}

        # 全記事が途切れずチェーン状に内部リンクで結ばれるよう前後記事を優先収録する
        for adj_idx in (idx_art - 1, idx_art + 1):
            if 0 <= adj_idx < len(published) and adj_idx not in seen_indices:
                selected_indices.append(adj_idx)
                seen_indices.add(adj_idx)

        # 残りの枠は共通デバイス数・同カテゴリ・新着順で関連度の高いスレッドを優先選出する
        if len(selected_indices) < 5:
            candidates: list[tuple[int, int, int]] = []
            for cand_idx, cand_art in enumerate(published):
                if cand_idx in seen_indices:
                    continue
                common_cnt = len(cur_devs & article_dev_sets[cand_idx])
                same_sub = 1 if str(cand_art.get("subreddit") or "") == cur_sub else 0
                candidates.append((common_cnt, same_sub, -cand_idx))
            candidates.sort(reverse=True)
            for _, _, neg_idx in candidates[: 5 - len(selected_indices)]:
                cand_idx = -neg_idx
                selected_indices.append(cand_idx)
                seen_indices.add(cand_idx)

        for o_idx in selected_indices:
            o_art = published[o_idx]
            o_id = html.escape(str(o_art["id"]))
            o_sub = html.escape(str(o_art.get("subreddit", "")))
            o_cat = html.escape(SUBREDDIT_LABELS.get(str(o_art.get("subreddit", "")), "海外FPS議論"))
            o_title = html.escape(_strip_markdown_plain(o_art.get("title_ja", "")))
            o_comments, _, _ = _compute_thread_metrics(o_art)
            other_threads_html += (
                f'<li class="related-item">'
                f'<a class="related-link" href="{o_id}.html">{o_title}</a>'
                f'<div class="section-sub"><a class="sub-tag" href="../index.html?sub={o_sub}">{o_cat}</a> · コメント {o_comments}件</div>'
                f'</li>'
            )

        # SEO・OGP・JSON-LD構造化データの組み立て
        art_canonical_url = f"{site_base_url}/articles/{art['id']}.html"
        raw_hook = str(art.get("hook_ja") or "").strip()
        raw_points = [str(p).strip() for p in (art.get("consensus_points") or []) if str(p).strip()]
        raw_dev_names = [
            normalize_product_name_jp(str(d.get("name") or ""))
            for d in (art.get("devices") or [])
            if normalize_product_name_jp(str(d.get("name") or ""))
        ]
        desc_parts = [p for p in [raw_hook] + raw_points[:2] if p]
        if raw_dev_names:
            desc_parts.append("登場デバイス: " + " / ".join(raw_dev_names[:5]))
        meta_desc_raw = re.sub(r"\s+", " ", " ".join(desc_parts)).strip()
        if not meta_desc_raw:
            meta_desc_raw = f"{art.get('title_ja', '')} — 海外フォーラムの競技エイム理論・マウス・マウスパッド議論の翻訳アーカイブ"
        if len(meta_desc_raw) > 155:
            meta_desc_raw = meta_desc_raw[:154] + "…"
        meta_desc_esc = html.escape(meta_desc_raw)
        art_canonical_esc = html.escape(art_canonical_url)
        twitter_site_tag = f'\n  <meta name="twitter:site" content="@{html.escape(x_account_raw)}">' if x_account_raw else ""

        created_iso = str(art.get("created_at") or "").strip()
        published_iso = created_iso or f"{dt.datetime.now(dt.timezone.utc).strftime('%Y-%m-%d')}T00:00:00Z"

        # DiscussionForumPosting 必須項目 (text / image) および任意項目 (author.url / comment) を構築
        op_plain = _strip_markdown_plain(str(art.get("op_post_ja") or "")).strip()
        if not op_plain:
            op_plain = "\n".join([p for p in [raw_hook] + raw_points if p]).strip() or meta_desc_raw
        post_body_text = _truncate_cleanly(op_plain, 3000)

        art_ogp_file = ogp_sub_files.get(sub_raw, "ogp-site.png")
        art_og_img_tags, art_tw_card_tags = _ogp_meta_tags(art_ogp_file)

        # 画面表示と同じ匿名化済みコメントから上位最大10件を構造化データ化
        raw_ld_comments = list(art.get("comment_tree") or [])
        if not raw_ld_comments:
            for c_idx, dlg in enumerate(art.get("dialogue") or [], start=1):
                sp = str(dlg.get("speaker") or f"海外ユーザー{c_idx}").removeprefix("u/")
                is_op_flag = bool(dlg.get("is_op")) or ("スレ主" in sp) or ("(OP)" in sp)
                raw_ld_comments.append({
                    "id": str(dlg.get("id") or f"c{c_idx}"),
                    "parent_id": dlg.get("parent_id"),
                    "depth": int(dlg.get("depth") or 0),
                    "author": sp.replace("(OP)", "").strip(),
                    "is_op": is_op_flag,
                    "score": int(dlg.get("score") if dlg.get("score") is not None else 5),
                    "body_ja": str(dlg.get("text") or ""),
                })
        anon_ld_comments = _anonymize_comment_tree(raw_ld_comments)
        anon_ld_comments.sort(
            key=lambda c: (0 if int(c.get("depth") or 0) == 0 else 1, -int(c.get("score") or 0))
        )
        json_ld_comments: list[dict[str, Any]] = []
        for c_node in anon_ld_comments:
            c_body = _strip_markdown_plain(str(c_node.get("body_ja") or c_node.get("text") or "")).strip()
            if not c_body:
                continue
            c_author = str(c_node.get("author") or "海外ユーザー").strip() or "海外ユーザー"
            json_ld_comments.append({
                "@type": "Comment",
                "text": _truncate_cleanly(c_body, 500),
                "author": {
                    "@type": "Person",
                    "name": c_author,
                    "url": art_canonical_url,
                },
                "datePublished": published_iso,
            })
            if len(json_ld_comments) >= 10:
                break

        article_json_ld: dict[str, Any] = {
            "@context": "https://schema.org",
            "@type": "DiscussionForumPosting",
            "headline": str(art.get("title_ja") or ""),
            "text": post_body_text,
            "description": meta_desc_raw,
            "inLanguage": "ja",
            "url": art_canonical_url,
            "mainEntityOfPage": {"@type": "WebPage", "@id": art_canonical_url},
            "author": {"@type": "Organization", "name": "エイム沼の海外ログ", "url": f"{site_base_url}/"},
            "publisher": {"@type": "Organization", "name": "エイム沼の海外ログ", "url": f"{site_base_url}/"},
            "datePublished": published_iso,
            "dateModified": published_iso,
            "commentCount": actual_comment_count,
            "articleSection": SUBREDDIT_LABELS.get(sub_raw, "海外FPS議論"),
        }
        if (ogp_dir / art_ogp_file).exists():
            article_json_ld["image"] = f"{site_base_url}/ogp/{art_ogp_file}"
        if json_ld_comments:
            article_json_ld["comment"] = json_ld_comments
        if raw_dev_names:
            article_json_ld["keywords"] = ", ".join(raw_dev_names)
        if art.get("permalink"):
            article_json_ld["isBasedOn"] = str(art.get("permalink"))

        breadcrumb_json_ld = {
            "@context": "https://schema.org",
            "@type": "BreadcrumbList",
            "itemListElement": [
                {
                    "@type": "ListItem",
                    "position": 1,
                    "name": "エイム沼の海外ログ",
                    "item": f"{site_base_url}/",
                },
                {
                    "@type": "ListItem",
                    "position": 2,
                    "name": SUBREDDIT_LABELS.get(sub_raw, "海外FPS議論"),
                    "item": f"{site_base_url}/index.html?sub={urllib.parse.quote(sub_raw)}",
                },
                {
                    "@type": "ListItem",
                    "position": 3,
                    "name": str(art.get("title_ja") or ""),
                    "item": art_canonical_url,
                },
            ],
        }
        json_ld_str = json.dumps([article_json_ld, breadcrumb_json_ld], ensure_ascii=False).replace("</", "<\\/")

        mobile_top_gear_html = (
            f"""
        <section class="gear-section gear-section-mobile-top">
          <div class="section-header">
            <h2 class="section-title">登場デバイス</h2>
          </div>
          {devices_html}
        </section>"""
            if devices_html
            else ""
        )
        aside_gear_cls = "gear-section gear-section-has-items" if devices_html else "gear-section"
        page_html = f"""<!DOCTYPE html>
<html lang="ja">
<head>
  <meta charset="utf-8">
  <meta name="viewport" content="width=device-width, initial-scale=1">
  <title>{title} | エイム沼の海外ログ</title>
  <meta name="description" content="{meta_desc_esc}">
  <meta name="robots" content="index, follow">{google_verify_tag}{ga_head_tag}
  <link rel="canonical" href="{art_canonical_esc}">{feed_link_tag}
  <meta property="og:type" content="article">
  <meta property="og:site_name" content="エイム沼の海外ログ">
  <meta property="og:locale" content="ja_JP">
  <meta property="og:title" content="{title} | エイム沼の海外ログ">
  <meta property="og:description" content="{meta_desc_esc}">
  <meta property="og:url" content="{art_canonical_esc}">{art_og_img_tags}
  {art_tw_card_tags}{twitter_site_tag}
  <meta name="twitter:title" content="{title} | エイム沼の海外ログ">
  <meta name="twitter:description" content="{meta_desc_esc}">
  <script type="application/ld+json">{json_ld_str}</script>
  {sub_css_tag}
  {font_links}
</head>
<body id="top">
  <header class="masthead">
    <div class="masthead-Compact">
      <a href="../index.html" class="masthead-Compact-brand">エイム沼の海外ログ</a>
      <a href="../index.html" class="back-index-link">← スレッド一覧へ戻る</a>
    </div>
  </header>
  <main class="article-wrap">
    <div class="article-grid">
      <div class="article-main">
        <header class="thread-header">
          <div class="thread-meta-bar">
            <a class="sub-tag" href="../index.html">スレッド一覧</a>
            <span class="meta-sep">/</span>
            <a class="sub-tag" href="../index.html?sub={html.escape(sub_raw)}">{sub_label}</a>
            <span class="meta-sep">/</span>
            <span>コメント {actual_comment_count}件</span>
            <span class="share-group">
              <button type="button" class="share-btn" onclick="shareToX()">Xでシェア ↗</button>
              <button type="button" class="share-btn" onclick="copyPageUrl(this)">URLコピー</button>
            </span>
          </div>
          <h1 class="thread-title">{title}</h1>
          <p class="thread-source-line">
            元スレッド: <a href="{html.escape(art.get('permalink', '#'))}" target="_blank" rel="noopener">{html.escape(art.get('title_en', 'Reddit Thread'))}</a>
          </p>
        </header>

        <section class="consensus-sheet">
          <p class="consensus-hook">{hook}</p>
          <div class="consensus-head">スレッドの要点</div>
          <ul class="consensus-list">{points_html}</ul>
        </section>{mobile_top_gear_html}

        <section class="thread-log-section">
          <div class="section-header">
            <h2 class="section-title">コメント（{actual_comment_count}件）</h2>
          </div>
          {dialogue_html}
        </section>

        <section class="analysis-section">
          <div class="section-header">
            <h2 class="section-title">ひとことノート</h2>
          </div>
          <div class="analysis-prose">
            {analysis_html}
          </div>
        </section>

        <nav class="related-section" aria-label="その他のスレッド">
          <div class="section-header">
            <h2 class="section-title">他のスレッド</h2>
            <a class="section-archive-link" href="../archive.html">全スレッド索引 →</a>
          </div>
          <ul class="related-list">
            {other_threads_html}
          </ul>
        </nav>
      </div>

      <aside class="ledger-aside">
        <div class="section-header">
          <h2 class="section-title">スレッド・機材検索</h2>
        </div>
        <form class="search-box-wrap" action="../index.html" method="get">
          <input type="search" name="q" class="search-input" placeholder="記事番号(#12)やマウス名・悩みで検索..." aria-label="スレッド検索">
        </form>

        <section class="{aside_gear_cls}">
          <div class="section-header">
            <h2 class="section-title">登場デバイス</h2>
          </div>
          {devices_html or '<p class="analysis-para">このスレッドでは特定製品の指定はありません（エイム技術・設定中心の議論）。</p>'}
        </section>

        {x_sidebar_html}
      </aside>
    </div>

    <div class="back-to-top-wrap">
      <div class="share-group">
        <button type="button" class="share-btn" onclick="shareToX()">Xでシェア ↗</button>
        <button type="button" class="share-btn" onclick="copyPageUrl(this)">URLコピー</button>
      </div>
      <button type="button" class="back-to-top-btn" onclick="window.scrollTo({{top: 0, behavior: 'smooth'}})">↑ 一番上へ戻る</button>
    </div>
  </main>

  <footer class="colophon">
    <div class="colophon-inner">
      <div>
        <p class="colophon-title">エイム沼の海外ログ</p>
        <p>海外フォーラムの議論スレッドを翻訳・編纂しているアーカイブサイトです。Amazonのアソシエイトおよび楽天アフィリエイトプログラムに参加しています。</p>
      </div>
      <div class="colophon-mono">
        <div>SOURCES: r/FPSAimTrainer / r/MouseReview / r/MousepadReview</div>
        <div>UPDATED: {updated_date} · {len(published)} THREADS</div>
        <div>INDEX: <a href="../archive.html">全スレッド索引</a> / <a href="../devices/index.html">デバイス別評判一覧</a></div>
        {x_footer_html}
      </div>
    </div>
  </footer>
  <script>
    function shareToX() {{
      const u = window.location.href;
      const rawT = document.title || '';
      const t = rawT.length > 105 ? rawT.slice(0, 104) + '…' : rawT;
      window.open('https://x.com/intent/tweet?text=' + encodeURIComponent(t) + '&url=' + encodeURIComponent(u), '_blank', 'noopener');
    }}
    function copyPageUrl(btn) {{
      const u = window.location.href;
      if (navigator.clipboard && navigator.clipboard.writeText) {{
        navigator.clipboard.writeText(u);
      }}
      const orig = btn.textContent;
      btn.textContent = 'コピー完了';
      setTimeout(() => {{ btn.textContent = orig; }}, 1600);
    }}
  </script>
</body>
</html>"""
        (articles_dir / f"{art_id}.html").write_text(page_html, encoding="utf-8")

    # サイドバー用: 高評価デバイス番付 (上位10件をスペック台帳風に表示)
    ranking_html = ""
    for idx, item in enumerate(ranking[:10], start=1):
        cat_label = CATEGORY_LABELS.get(item["category"], item["category"])
        comments_str = " / ".join(html.escape(c) for c in item["comments"])
        item_name_esc = html.escape(item["name"])
        rank_hub = device_hub_by_key.get(_canonical_device_key(item["name"]))
        if rank_hub:
            rank_name_html = f'<span class="rank-name"><a class="rank-name-link" href="devices/{html.escape(rank_hub["slug"])}.html">{item_name_esc}</a></span>'
        else:
            rank_name_html = f'<span class="rank-name">{item_name_esc}</span>'
        ranking_html += f"""
        <div class="rank-row">
          <div class="rank-head">
            <div><span class="rank-no">{idx:02d}</span>{rank_name_html}</div>
            <span class="rank-cat">{html.escape(cat_label)}</span>
          </div>
          <div class="rank-stats">高評価 {item['positive']}件 / 計{item['mentions']}スレッドで言及</div>
          <p class="rank-comment">{comments_str}</p>
          <div class="shop-actions">
            <a class="shop-btn shop-btn-amzn" data-item-name="{item_name_esc}" href="{html.escape(item['amazon_url'])}" target="_blank" rel="nofollow sponsored noopener">Amazonで見る ↗</a>
            <a class="shop-btn shop-btn-rktn" data-item-name="{item_name_esc}" href="{html.escape(item['rakuten_url'])}" target="_blank" rel="nofollow sponsored noopener">楽天で見る ↗</a>
          </div>
        </div>
        """

    def _extract_preview_pairs(art: dict[str, Any]) -> list[tuple[str, str]]:
        """記事から匿名化された先頭2件のコメント抜粋 (speaker, text) を返す。"""
        pairs: list[tuple[str, str]] = []
        tree_preview = _anonymize_comment_tree(list(art.get("comment_tree") or []))
        if tree_preview:
            for c in tree_preview[:2]:
                au = str(c.get("author") or "海外ユーザー")
                tx = _strip_markdown_plain(str(c.get("body_ja") or c.get("body_en") or ""))
                tx = re.sub(r"\s+", " ", tx).strip()
                if len(tx) > 88:
                    tx = tx[:88] + "…"
                pairs.append((au, tx))
        else:
            for p_idx, d in enumerate((art.get("dialogue") or [])[:2], start=1):
                sp_raw = str(d.get("speaker") or f"海外ユーザー{p_idx}")
                sp = "スレ主" if "スレ主" in sp_raw or "(OP)" in sp_raw else f"海外ユーザー{p_idx}"
                tx = _strip_markdown_plain(str(d.get("text") or ""))
                tx = re.sub(r"\s+", " ", tx).strip()
                if len(tx) > 88:
                    tx = tx[:88] + "…"
                pairs.append((sp, tx))
        return pairs

    def _render_index_thread_row(
        art: dict[str, Any],
        idx_num: int,
        include_search_attrs: bool = False,
        extra_attrs: str = "",
    ) -> str:
        art_id = html.escape(str(art["id"]))
        sub_raw = str(art.get("subreddit", ""))
        sub_attr = html.escape(sub_raw)
        sub_label = html.escape(SUBREDDIT_LABELS.get(sub_raw, "海外FPS議論"))
        total_comments, _, _ = _compute_thread_metrics(art)

        dev_chips_list: list[str] = []
        for d in (art.get("devices") or [])[:4]:
            d_norm = normalize_product_name_jp(d.get("name", ""))
            if not d_norm:
                continue
            d_esc = html.escape(d_norm)
            hub = device_hub_by_key.get(_canonical_device_key(d_norm))
            if hub:
                hub_href = html.escape(f"devices/{hub['slug']}.html")
                dev_chips_list.append(
                    f'<a class="gear-chip" href="{hub_href}">{d_esc}</a>'
                )
            else:
                q_href = html.escape(f"index.html?q={urllib.parse.quote(d_norm)}")
                dev_chips_list.append(
                    f'<a class="gear-chip" href="{q_href}" data-device="{d_esc}" onclick="filterByDevice(this.dataset.device); return false;">{d_esc}</a>'
                )
        dev_chips = "".join(dev_chips_list)

        preview_lines = [
            (
                f'<div class="log-preview-line">'
                f'<span class="preview-speaker">{html.escape(sp)}:</span>'
                f'<span>{html.escape(tx)}</span>'
                f'</div>'
            )
            for sp, tx in _extract_preview_pairs(art)
        ]
        preview_box_html = (
            f'<div class="log-preview-box">{"".join(preview_lines)}</div>'
            if preview_lines else ""
        )

        title_clean = html.escape(_strip_markdown_plain(art.get("title_ja", "")))
        hook_clean = _format_inline_markdown_html(art.get("hook_ja", ""))

        return f"""
        <article class="thread-index-row"{extra_attrs}>
          <div class="thread-meta-bar">
            <span>#{idx_num:02d}</span>
            <span class="meta-sep">/</span>
            <a class="sub-tag" href="index.html?sub={sub_attr}" onclick="filterSub('{sub_attr}'); return false;">{sub_label}</a>
            <span class="meta-sep">/</span>
            <span>コメント {total_comments}件</span>
          </div>
          <h3 class="index-thread-title">
            <a href="articles/{art_id}.html">{title_clean}</a>
          </h3>
          <p class="index-thread-hook">{hook_clean}</p>
          {preview_box_html}
          <div class="thread-footer-bar">
            <div class="gear-inline-list">{dev_chips}</div>
            <a class="read-log-link" href="articles/{art_id}.html">続きを読む（{total_comments}件） →</a>
          </div>
        </article>
        """

    # 検索・ページネーション用の軽量インデックスJSON (dist/search-index.json) を出力し、
    # トップページ初期HTMLには最新10件のみを描画して3MB超の肥大化を防ぐ
    total_published = len(published)
    search_records: list[dict[str, Any]] = []
    for idx_zero, art in enumerate(published):
        idx_num = total_published - idx_zero
        sub_raw = str(art.get("subreddit", ""))
        total_comments, _, _ = _compute_thread_metrics(art)
        dev_objs: list[dict[str, str]] = []
        search_chunks: list[str] = [
            f"#{idx_num:02d}",
            f"#{idx_num}",
            str(art.get("title_ja") or ""),
            str(art.get("title_en") or ""),
            str(art.get("hook_ja") or ""),
            str(art.get("op_post_ja") or "")[:200],
            str(art.get("detailed_analysis_ja") or "")[:200],
            SUBREDDIT_LABELS.get(sub_raw, ""),
        ]
        search_chunks.extend(str(p) for p in (art.get("consensus_points") or []))
        for d_idx, d_item in enumerate(art.get("devices") or []):
            d_raw = str(d_item.get("name") or "")
            d_norm = normalize_product_name_jp(d_raw)
            if d_raw:
                search_chunks.append(d_raw)
            if d_norm:
                search_chunks.append(d_norm)
                if d_idx < 4:
                    hub = device_hub_by_key.get(_canonical_device_key(d_norm))
                    dev_objs.append({"name": d_norm, "slug": hub["slug"] if hub else ""})
            if d_item.get("comment_ja"):
                search_chunks.append(str(d_item.get("comment_ja") or ""))
        cmt_joined = " ".join(
            str(c_item.get("body_ja") or "")
            for c_item in (art.get("comment_tree") or [])
        )
        if cmt_joined:
            search_chunks.append(cmt_joined[:450])
        search_blob = re.sub(r"\s+", " ", " ".join(search_chunks)).strip().lower()

        search_records.append({
            "id": str(art.get("id") or ""),
            "n": idx_num,
            "s": sub_raw,
            "t": _strip_markdown_plain(str(art.get("title_ja") or "")),
            "h": _strip_markdown_plain(str(art.get("hook_ja") or "")),
            "c": total_comments,
            "d": dev_objs,
            "p": [[sp, tx] for sp, tx in _extract_preview_pairs(art)],
            "q": search_blob,
        })

    search_index_str = json.dumps(search_records, ensure_ascii=False, separators=(",", ":"))
    (out_dir / "search-index.json").write_text(search_index_str, encoding="utf-8")
    search_hash = hashlib.sha256(search_index_str.encode("utf-8")).hexdigest()[:8]

    # メインカラム初期表示用: 最新10件のみSSR出力する
    articles_list_html = ""
    for idx_zero, art in enumerate(published[:10]):
        idx_num = total_published - idx_zero
        articles_list_html += _render_index_thread_row(art, idx_num, include_search_attrs=False)

    # 注目スレッド（YouTubeショート公開時刻 youtube_publish_at に合わせて1件ずつ自動で入れ替わるよう直近＆予約枠最大12件を埋め込み）
    shorts_hist_file = DATA_DIR / "shorts_history.json"
    shorts_hist_map: dict[str, dict[str, Any]] = {}
    if shorts_hist_file.exists():
        try:
            raw_sh = json.loads(shorts_hist_file.read_text(encoding="utf-8"))
            if isinstance(raw_sh, dict):
                shorts_hist_map = raw_sh
        except Exception:
            pass

    art_num_map: dict[str, int] = {
        str(a["id"]): len(published) - i for i, a in enumerate(published)
    }

    def _get_short_publish_ts(a: dict[str, Any]) -> str:
        aid = str(a.get("id") or "")
        sh = shorts_hist_map.get(aid, {})
        return str(
            a.get("youtube_publish_at")
            or sh.get("youtube_publish_at")
            or a.get("youtube_uploaded_at")
            or sh.get("youtube_uploaded_at")
            or a.get("short_generated_at")
            or sh.get("short_generated_at")
            or ""
        ).strip()

    def _featured_sort_key(a: dict[str, Any]) -> tuple[int, str, int, str]:
        aid = str(a.get("id") or "")
        sh = shorts_hist_map.get(aid, {})
        yt_id = str(a.get("youtube_video_id") or sh.get("youtube_video_id") or "")
        is_short = 1 if (yt_id or a.get("short_generated") or sh.get("short_generated")) else 0
        ts = _get_short_publish_ts(a)
        dev_cnt = len(a.get("devices") or [])
        return (is_short, ts, dev_cnt, str(a.get("created_at") or ""))

    featured_candidates = [
        a for a in published
        if any(normalize_product_name_jp(d.get("name", "")) for d in (a.get("devices") or []))
    ]
    featured_candidates.sort(key=_featured_sort_key, reverse=True)
    now_iso_utc = dt.datetime.now(dt.timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")
    featured_rows_html = ""
    initial_shown = 0
    for f_art in featured_candidates[:12]:
        f_num = art_num_map.get(str(f_art["id"]), 0)
        pub_ts = _get_short_publish_ts(f_art)
        # 初期HTML表示時（JS実行前）も、公開時刻が未来のものや5件目以降は非表示にしておく
        is_future = bool(pub_ts and pub_ts > now_iso_utc)
        if not is_future and initial_shown < 4:
            initial_shown += 1
            style_attr = ""
        else:
            style_attr = ' style="display:none"'
        pub_attr = f' data-publish-at="{html.escape(pub_ts)}"' if pub_ts else ""
        featured_rows_html += _render_index_thread_row(
            f_art,
            f_num,
            include_search_attrs=False,
            extra_attrs=f"{pub_attr}{style_attr}",
        )

    featured_section_html = (
        f"""
        <section id="featured-threads-section" class="featured-section">
          <div class="section-header">
            <h2 class="section-title">注目スレッド</h2>
          </div>
          <div class="featured-list">
            {featured_rows_html}
          </div>
        </section>
        """
        if featured_rows_html
        else ""
    )

    # トップページ用 SEO・OGP・JSON-LD構造化データの組み立て
    index_canonical_url = f"{site_base_url}/"
    index_canonical_esc = html.escape(index_canonical_url)
    index_title_full = "エイム沼の海外ログ | 海外フォーラムの競技エイム理論・マウス・マウスパッド議論が読める翻訳アーカイブ"
    top_ranked_names = [str(r.get("name") or "") for r in ranking[:6] if str(r.get("name") or "")]
    index_desc_raw = (
        "海外Reddit（r/FPSAimTrainer・r/MouseReview・r/MousepadReview）の活発な競技エイム理論・ゲーミングマウス・マウスパッド・ソールの議論を全文翻訳＆要点整理した日本語アーカイブ。"
    )
    if top_ranked_names:
        index_desc_raw += " 注目機材: " + " / ".join(top_ranked_names[:5])
    if len(index_desc_raw) > 155:
        index_desc_raw = index_desc_raw[:154] + "…"
    index_desc_esc = html.escape(index_desc_raw)
    index_twitter_site_tag = f'\n  <meta name="twitter:site" content="@{html.escape(x_account_raw)}">' if x_account_raw else ""

    website_json_ld = {
        "@context": "https://schema.org",
        "@type": "WebSite",
        "name": "エイム沼の海外ログ",
        "alternateName": "海外フォーラムの競技エイム理論・マウス・マウスパッド議論が読める翻訳アーカイブ",
        "url": index_canonical_url,
        "inLanguage": "ja",
        "description": index_desc_raw,
        "potentialAction": {
            "@type": "SearchAction",
            "target": f"{site_base_url}/index.html?q={{search_term_string}}",
            "query-input": "required name=search_term_string",
        },
    }
    item_list_elements = [
        {
            "@type": "ListItem",
            "position": idx_pos,
            "name": str(a_item.get("title_ja") or ""),
            "url": f"{site_base_url}/articles/{a_item.get('id')}.html",
        }
        for idx_pos, a_item in enumerate(published[:20], start=1)
        if a_item.get("id")
    ]
    collection_json_ld = {
        "@context": "https://schema.org",
        "@type": "CollectionPage",
        "name": index_title_full,
        "url": index_canonical_url,
        "inLanguage": "ja",
        "description": index_desc_raw,
        "mainEntity": {
            "@type": "ItemList",
            "numberOfItems": len(published),
            "itemListElement": item_list_elements,
        },
    }
    index_json_ld_str = json.dumps([website_json_ld, collection_json_ld], ensure_ascii=False).replace("</", "<\\/")

    sub_labels_json = json.dumps(SUBREDDIT_LABELS, ensure_ascii=False)
    index_html = f"""<!DOCTYPE html>
<html lang="ja">
<head>
  <meta charset="utf-8">
  <meta name="viewport" content="width=device-width, initial-scale=1">
  <title>{index_title_full}</title>
  <meta name="description" content="{index_desc_esc}">
  <meta name="robots" content="index, follow">{google_verify_tag}{ga_head_tag}
  <link rel="canonical" href="{index_canonical_esc}">{feed_link_tag}
  <meta property="og:type" content="website">
  <meta property="og:site_name" content="エイム沼の海外ログ">
  <meta property="og:locale" content="ja_JP">
  <meta property="og:title" content="{index_title_full}">
  <meta property="og:description" content="{index_desc_esc}">
  <meta property="og:url" content="{index_canonical_esc}">{index_og_img_tags}
  {index_tw_card_tags}{index_twitter_site_tag}
  <meta name="twitter:title" content="{index_title_full}">
  <meta name="twitter:description" content="{index_desc_esc}">
  <script type="application/ld+json">{index_json_ld_str}</script>
  {root_css_tag}
  {font_links}
  <script>(function(){{try{{var p=new URLSearchParams(location.search);var pg=parseInt(p.get('page')||'1',10);if(p.get('sub')||p.get('q')||(!isNaN(pg)&&pg>1))document.documentElement.classList.add('is-filtering');}}catch(e){{}}}})();</script>
</head>
<body id="top">
  <header class="masthead">
    <div class="masthead-Core">
      <div>
        <h1 class="site-title"><a href="index.html">エイム沼の海外ログ</a></h1>
        <p class="site-tagline">海外フォーラムの競技エイム理論・マウス・マウスパッド議論が読める翻訳アーカイブ</p>
      </div>
      <div class="share-group">
        <button type="button" class="share-btn" onclick="shareToX()">Xでシェア ↗</button>
        <button type="button" class="share-btn" onclick="copyPageUrl(this)">URLコピー</button>
      </div>
    </div>
    <div class="filter-strip-wrap">
      <nav class="filter-strip" aria-label="カテゴリ絞り込み">
        <button class="filter-tab active" data-sub="all" onclick="filterSub('all', this)">すべて ({len(published)})</button>
        <button class="filter-tab" data-sub="FPSAimTrainer" onclick="filterSub('FPSAimTrainer', this)">AIM練習・理論</button>
        <button class="filter-tab" data-sub="MouseReview" onclick="filterSub('MouseReview', this)">マウス</button>
        <button class="filter-tab" data-sub="MousepadReview" onclick="filterSub('MousepadReview', this)">マウスパッド・ソール</button>
      </nav>
    </div>
  </header>

  <main class="page-wrap">
    <div class="index-grid">
      <section id="thread-list-section">
        {featured_section_html}
        <div class="section-header">
          <h2 class="section-title">スレッド一覧</h2>
          <a class="section-archive-link" href="archive.html">全スレッド索引 →</a>
        </div>
        <div id="article-list">
          {articles_list_html or '<p class="analysis-para">まだスレッドログがありません。</p>'}
        </div>
        <nav id="pagination-bar" class="pagination-bar" aria-label="ページネーション"></nav>
      </section>

      <aside class="ledger-aside">
        <div class="section-header">
          <h2 class="section-title">スレッド・機材検索</h2>
        </div>
        <div class="search-box-wrap">
          <input type="search" id="thread-search" class="search-input" placeholder="記事番号(#12)やマウス名・悩みで検索..." aria-label="スレッド検索" onfocus="preloadSearchIndex()" oninput="onSearchInput()">
          <div id="search-status" class="search-status"></div>
        </div>

        <div class="section-header">
          <h2 class="section-title">高評価ギア番付</h2>
          <a class="section-archive-link" href="devices/index.html">デバイス一覧 →</a>
        </div>
        <p class="ledger-lead">スレッド内で好評だったマウス・マウスパッド・ソールの集計</p>
        {ranking_html or '<p class="ledger-lead">高評価デバイスが集計されるとここに表示されます。</p>'}

        {x_sidebar_html}
      </aside>
    </div>

    <div class="back-to-top-wrap">
      <div class="share-group">
        <button type="button" class="share-btn" onclick="shareToX()">Xでシェア ↗</button>
        <button type="button" class="share-btn" onclick="copyPageUrl(this)">URLコピー</button>
      </div>
      <button type="button" class="back-to-top-btn" onclick="window.scrollTo({{top: 0, behavior: 'smooth'}})">↑ 一番上へ戻る</button>
    </div>
  </main>

  <footer class="colophon">
    <div class="colophon-inner">
      <div>
        <p class="colophon-title">エイム沼の海外ログ</p>
        <p>海外フォーラムの議論スレッドを翻訳・編纂しているアーカイブサイトです。Amazonのアソシエイトおよび楽天アフィリエイトプログラムに参加しています。</p>
      </div>
      <div class="colophon-mono">
        <div>SOURCES: r/FPSAimTrainer / r/MouseReview / r/MousepadReview</div>
        <div>UPDATED: {updated_date} · {len(published)} THREADS</div>
        <div>INDEX: <a href="archive.html">全スレッド索引</a> / <a href="devices/index.html">デバイス別評判一覧</a></div>
        {x_footer_html}
      </div>
    </div>
  </footer>

  <script>
    const PER_PAGE = 10;
    const INITIAL_TOTAL = {total_published};
    const SEARCH_INDEX_URL = 'search-index.json?v={search_hash}';
    const SUB_LABELS = {sub_labels_json};
    let currentSub = 'all';
    let currentPage = 1;
    let searchIndexCache = null;
    let searchIndexPromise = null;
    let filterReqId = 0;
    const articleListEl = document.getElementById('article-list');
    const initialListHtml = articleListEl ? articleListEl.innerHTML : '';

    function escapeHtml(s) {{
      return String(s || '')
        .replace(/&/g, '&amp;')
        .replace(/</g, '&lt;')
        .replace(/>/g, '&gt;')
        .replace(/"/g, '&quot;')
        .replace(/'/g, '&#39;');
    }}

    function shareToX() {{
      const u = window.location.href;
      const rawT = document.title || '';
      const t = rawT.length > 105 ? rawT.slice(0, 104) + '…' : rawT;
      window.open('https://x.com/intent/tweet?text=' + encodeURIComponent(t) + '&url=' + encodeURIComponent(u), '_blank', 'noopener');
    }}

    function copyPageUrl(btn) {{
      const u = window.location.href;
      if (navigator.clipboard && navigator.clipboard.writeText) {{
        navigator.clipboard.writeText(u);
      }}
      const orig = btn.textContent;
      btn.textContent = 'コピー完了';
      setTimeout(() => {{ btn.textContent = orig; }}, 1600);
    }}

    function syncTabButtons() {{
      document.querySelectorAll('.filter-tab').forEach(b => {{
        b.classList.toggle('active', b.dataset.sub === currentSub);
      }});
    }}

    function updateUrlParams() {{
      try {{
        const url = new URL(window.location.href);
        const qVal = (document.getElementById('thread-search')?.value || '').trim();
        if (currentSub && currentSub !== 'all') {{
          url.searchParams.set('sub', currentSub);
        }} else {{
          url.searchParams.delete('sub');
        }}
        if (qVal) {{
          url.searchParams.set('q', qVal);
        }} else {{
          url.searchParams.delete('q');
        }}
        if (currentPage > 1) {{
          url.searchParams.set('page', String(currentPage));
        }} else {{
          url.searchParams.delete('page');
        }}
        window.history.replaceState({{}}, '', url.toString());
      }} catch (e) {{}}
    }}

    function preloadSearchIndex() {{
      ensureSearchIndex();
    }}

    function ensureSearchIndex() {{
      if (searchIndexCache) {{
        return Promise.resolve(searchIndexCache);
      }}
      if (searchIndexPromise) {{
        return searchIndexPromise;
      }}
      searchIndexPromise = fetch(SEARCH_INDEX_URL)
        .then(res => {{
          if (!res.ok) throw new Error('HTTP ' + res.status);
          return res.json();
        }})
        .then(data => {{
          if (Array.isArray(data)) {{
            searchIndexCache = data;
            return searchIndexCache;
          }}
          return null;
        }})
        .catch(() => null)
        .finally(() => {{
          searchIndexPromise = null;
        }});
      return searchIndexPromise;
    }}

    function renderThreadRowFromRecord(rec) {{
      const artId = escapeHtml(rec.id);
      const subRaw = String(rec.s || '');
      const subAttr = escapeHtml(subRaw);
      const subLabel = escapeHtml(SUB_LABELS[subRaw] || '海外FPS議論');
      const totalComments = Number(rec.c || 0);
      const numStr = '#' + String(rec.n || 0).padStart(2, '0');

      const devChips = (Array.isArray(rec.d) ? rec.d : []).slice(0, 4).map(d => {{
        const dName = typeof d === 'string' ? d : String(d.name || '');
        const dSlug = typeof d === 'object' && d ? String(d.slug || '') : '';
        if (!dName) return '';
        const dEsc = escapeHtml(dName);
        if (dSlug) {{
          return `<a class="gear-chip" href="devices/${{escapeHtml(dSlug)}}.html">${{dEsc}}</a>`;
        }}
        const qHref = 'index.html?q=' + encodeURIComponent(dName);
        return `<a class="gear-chip" href="${{qHref}}" data-device="${{dEsc}}" onclick="filterByDevice(this.dataset.device); return false;">${{dEsc}}</a>`;
      }}).join('');

      const previewLines = (Array.isArray(rec.p) ? rec.p : []).slice(0, 2).map(pair => {{
        const sp = escapeHtml(pair[0] || '海外ユーザー');
        const tx = escapeHtml(pair[1] || '');
        return `<div class="log-preview-line"><span class="preview-speaker">${{sp}}:</span><span>${{tx}}</span></div>`;
      }}).join('');
      const previewBox = previewLines ? `<div class="log-preview-box">${{previewLines}}</div>` : '';

      return `
        <article class="thread-index-row">
          <div class="thread-meta-bar">
            <span>${{numStr}}</span>
            <span class="meta-sep">/</span>
            <a class="sub-tag" href="index.html?sub=${{subAttr}}" onclick="filterSub('${{subAttr}}'); return false;">${{subLabel}}</a>
            <span class="meta-sep">/</span>
            <span>コメント ${{totalComments}}件</span>
          </div>
          <h3 class="index-thread-title">
            <a href="articles/${{artId}}.html">${{escapeHtml(rec.t)}}</a>
          </h3>
          <p class="index-thread-hook">${{escapeHtml(rec.h)}}</p>
          ${{previewBox}}
          <div class="thread-footer-bar">
            <div class="gear-inline-list">${{devChips}}</div>
            <a class="read-log-link" href="articles/${{artId}}.html">続きを読む（${{totalComments}}件） →</a>
          </div>
        </article>
      `;
    }}

    function updateFeaturedSection(showFeat) {{
      const featSec = document.getElementById('featured-threads-section');
      if (!featSec) return;
      if (showFeat) {{
        const rows = Array.from(featSec.querySelectorAll('.featured-list > article'));
        const nowMs = Date.now();
        let shown = 0;
        let lastVisible = null;
        rows.forEach(row => {{
          row.classList.remove('featured-last-visible');
          const pubStr = (row.dataset.publishAt || '').trim();
          const pubMs = pubStr ? Date.parse(pubStr) : 0;
          const isPublishedNow = (!pubMs || isNaN(pubMs) || pubMs <= nowMs);
          if (isPublishedNow && shown < 4) {{
            row.style.display = '';
            shown++;
            lastVisible = row;
          }} else {{
            row.style.display = 'none';
          }}
        }});
        if (lastVisible) {{
          lastVisible.classList.add('featured-last-visible');
        }}
        featSec.style.display = shown > 0 ? '' : 'none';
      }} else {{
        featSec.style.display = 'none';
      }}
    }}

    function filterSub(sub, btn) {{
      currentSub = sub || 'all';
      currentPage = 1;
      syncTabButtons();
      updateUrlParams();
      applyFilters();
    }}

    function filterByDevice(devName) {{
      const q = (devName || '').trim();
      currentSub = 'all';
      currentPage = 1;
      const searchInput = document.getElementById('thread-search');
      if (searchInput) {{
        searchInput.value = q;
      }}
      syncTabButtons();
      updateUrlParams();
      applyFilters();
      const sec = document.getElementById('thread-list-section');
      if (sec) {{
        sec.scrollIntoView({{ behavior: 'smooth', block: 'start' }});
      }}
    }}

    function onSearchInput() {{
      currentPage = 1;
      updateUrlParams();
      applyFilters();
    }}

    function goToPage(page) {{
      currentPage = page;
      updateUrlParams();
      applyFilters();
      const sec = document.getElementById('thread-list-section');
      if (sec) {{
        sec.scrollIntoView({{ behavior: 'smooth', block: 'start' }});
      }}
    }}

    async function applyFilters() {{
      const reqId = ++filterReqId;
      const rawQ = (document.getElementById('thread-search')?.value || '').trim();
      const keywords = rawQ.toLowerCase().split(/\\s+/).filter(Boolean);
      const isDefaultView = (currentSub === 'all' && keywords.length === 0 && currentPage === 1);
      const statusEl = document.getElementById('search-status');

      if (isDefaultView) {{
        if (articleListEl && articleListEl.innerHTML !== initialListHtml) {{
          articleListEl.innerHTML = initialListHtml;
        }}
        updateFeaturedSection(true);
        if (statusEl) statusEl.textContent = '';
        const totalPages = Math.max(1, Math.ceil(INITIAL_TOTAL / PER_PAGE));
        renderPagination(INITIAL_TOTAL, totalPages, 0);
        document.documentElement.classList.remove('is-filtering');
        return;
      }}

      updateFeaturedSection(false);
      if (statusEl && !searchIndexCache) {{
        statusEl.textContent = 'スレッドデータを読み込み中...';
      }}
      const records = await ensureSearchIndex();
      if (reqId !== filterReqId) return;

      if (!records) {{
        if (statusEl) {{
          statusEl.textContent = '検索インデックスの読み込みに失敗しました（全件検索はHTTP経由での閲覧時のみ動作します）';
        }}
        document.documentElement.classList.remove('is-filtering');
        return;
      }}

      const normQ = rawQ.replace(/[０-９]/g, ch => String.fromCharCode(ch.charCodeAt(0) - 0xFEE0)).trim();
      const numMatch = normQ.match(/^[#＃]?(\d+)$/);
      let matched = null;
      if (numMatch) {{
        const targetNum = parseInt(numMatch[1], 10);
        const byNum = records.filter(rec => {{
          const matchSub = (currentSub === 'all' || rec.s === currentSub);
          return matchSub && Number(rec.n) === targetNum;
        }});
        if (byNum.length > 0) {{
          matched = byNum;
        }}
      }}
      if (!matched) {{
        matched = records.filter(rec => {{
          const matchSub = (currentSub === 'all' || rec.s === currentSub);
          if (!matchSub) return false;
          if (keywords.length === 0) return true;
          const haystack = rec.q || '';
          return keywords.every(kw => haystack.includes(kw));
        }});
      }}

      const total = matched.length;
      const totalPages = Math.max(1, Math.ceil(total / PER_PAGE));
      if (currentPage > totalPages) currentPage = totalPages;
      if (currentPage < 1) currentPage = 1;

      const startIdx = (currentPage - 1) * PER_PAGE;
      const endIdx = startIdx + PER_PAGE;
      const slice = matched.slice(startIdx, endIdx);

      if (articleListEl) {{
        if (slice.length > 0) {{
          articleListEl.innerHTML = slice.map(renderThreadRowFromRecord).join('');
        }} else {{
          articleListEl.innerHTML = '<p class="analysis-para">条件に一致するスレッドがありません。</p>';
        }}
      }}

      if (statusEl) {{
        if (!rawQ) {{
          statusEl.textContent = '';
        }} else if (total === 0) {{
          statusEl.textContent = `「${{rawQ}}」に一致するスレッドはありません`;
        }} else {{
          const fromNum = startIdx + 1;
          const toNum = Math.min(endIdx, total);
          statusEl.textContent = `「${{rawQ}}」の検索結果: 全${{total}}件（${{fromNum}}–${{toNum}}件目を表示 / ${{currentPage}}/${{totalPages}}ページ）`;
        }}
      }}

      renderPagination(total, totalPages, startIdx);
      document.documentElement.classList.remove('is-filtering');
    }}

    function renderPagination(total, totalPages, startIdx) {{
      const nav = document.getElementById('pagination-bar');
      if (!nav) return;
      if (total === 0) {{
        nav.innerHTML = '<span class="page-info">該当するスレッドがありません。</span>';
        return;
      }}
      const fromNum = startIdx + 1;
      const toNum = Math.min(startIdx + PER_PAGE, total);
      let btnsHtml = '';
      btnsHtml += `<button type="button" class="page-btn" ${{currentPage <= 1 ? 'disabled' : ''}} onclick="goToPage(${{currentPage - 1}})">« 前へ</button>`;
      for (let p = 1; p <= totalPages; p++) {{
        const activeCls = (p === currentPage) ? ' active' : '';
        btnsHtml += `<button type="button" class="page-btn${{activeCls}}" onclick="goToPage(${{p}})">${{p}}</button>`;
      }}
      btnsHtml += `<button type="button" class="page-btn" ${{currentPage >= totalPages ? 'disabled' : ''}} onclick="goToPage(${{currentPage + 1}})">次へ »</button>`;
      nav.innerHTML = `
        <span class="page-info">全${{total}}件中 ${{fromNum}}–${{toNum}}件を表示（${{currentPage}} / ${{totalPages}}ページ）</span>
        <div class="page-btn-group">${{btnsHtml}}</div>
      `;
    }}

    (function initFromUrl() {{
      try {{
        const params = new URLSearchParams(window.location.search);
        const subParam = params.get('sub');
        if (subParam && ['FPSAimTrainer', 'MouseReview', 'MousepadReview'].includes(subParam)) {{
          currentSub = subParam;
        }}
        const qParam = params.get('q');
        const searchInput = document.getElementById('thread-search');
        if (qParam && searchInput) {{
          searchInput.value = qParam;
        }}
        const pageParam = parseInt(params.get('page') || '1', 10);
        if (!isNaN(pageParam) && pageParam >= 1) {{
          currentPage = pageParam;
        }}
      }} catch (e) {{}}
      syncTabButtons();
      applyFilters();
    }})();
  </script>
</body>
</html>"""
    (out_dir / "index.html").write_text(index_html, encoding="utf-8")

    # クローラー巡回・読者一覧用の全スレッド索引ページ (dist/archive.html) の自動生成
    # display: none 等で隠さず、全公開記事への静的な <a> リンクをカテゴリ別に並べる
    archive_categories: list[tuple[str, str]] = [
        ("FPSAimTrainer", SUBREDDIT_LABELS.get("FPSAimTrainer", "AIM練習・理論")),
        ("MouseReview", SUBREDDIT_LABELS.get("MouseReview", "マウス")),
        ("MousepadReview", SUBREDDIT_LABELS.get("MousepadReview", "マウスパッド・ソール")),
    ]
    known_sub_keys = {k for k, _ in archive_categories}
    grouped_articles: dict[str, list[dict[str, Any]]] = {k: [] for k, _ in archive_categories}
    other_cat_articles: list[dict[str, Any]] = []
    for art in published:
        sub_k = str(art.get("subreddit") or "")
        if sub_k in known_sub_keys:
            grouped_articles[sub_k].append(art)
        else:
            other_cat_articles.append(art)
    if other_cat_articles:
        archive_categories.append(("other", "その他"))
        grouped_articles["other"] = other_cat_articles

    archive_jump_links: list[str] = []
    archive_sections_list: list[str] = []
    for cat_key, cat_label in archive_categories:
        cat_arts = grouped_articles.get(cat_key) or []
        if not cat_arts:
            continue
        cat_key_esc = html.escape(cat_key)
        cat_label_esc = html.escape(cat_label)
        archive_jump_links.append(
            f'<a class="archive-jump-link" href="#cat-{cat_key_esc}">{cat_label_esc} ({len(cat_arts)}件)</a>'
        )
        items_html: list[str] = []
        for art in cat_arts:
            aid_raw = str(art.get("id") or "").strip()
            if not aid_raw:
                continue
            aid_esc = html.escape(aid_raw)
            art_num = art_num_map.get(aid_raw, 0)
            title_clean = html.escape(_strip_markdown_plain(art.get("title_ja", "")))
            raw_created = str(art.get("created_at") or "")[:10]
            date_disp = raw_created.replace("-", ".") if re.match(r"^\d{4}-\d{2}-\d{2}$", raw_created) else updated_date
            o_comments, _, _ = _compute_thread_metrics(art)
            dev_names: list[str] = []
            for d_item in art.get("devices") or []:
                dn = normalize_product_name_jp(str(d_item.get("name") or ""))
                if dn and dn not in dev_names:
                    dev_names.append(dn)
            devs_span = f'<span>{html.escape(" / ".join(dev_names[:4]))}</span>' if dev_names else ""
            items_html.append(
                f'<li class="archive-item">'
                f'<span class="archive-num">#{art_num:02d}</span>'
                f'<a class="archive-link" href="articles/{aid_esc}.html">{title_clean}</a>'
                f'<div class="archive-meta"><span>{html.escape(date_disp)}</span><span>コメント {o_comments}件</span>{devs_span}</div>'
                f'</li>'
            )
        archive_sections_list.append(
            f'<section class="archive-cat-section" id="cat-{cat_key_esc}">\n'
            f'  <div class="section-header">\n'
            f'    <h2 class="section-title">{cat_label_esc}（{len(cat_arts)}件）</h2>\n'
            f'  </div>\n'
            f'  <ul class="archive-list">\n'
            + "\n".join(items_html)
            + '\n  </ul>\n</section>'
        )

    archive_sections_html = "\n".join(archive_sections_list) or '<p class="analysis-para">まだスレッドログがありません。</p>'
    archive_jump_nav_html = (
        f'<nav class="archive-jump-nav" aria-label="カテゴリ別ジャンプ">{"".join(archive_jump_links)}</nav>'
        if archive_jump_links else ""
    )
    archive_canonical_url = f"{site_base_url}/archive.html"
    archive_canonical_esc = html.escape(archive_canonical_url)
    archive_title_full = "全スレッド索引 | エイム沼の海外ログ"
    archive_desc_raw = (
        f"『エイム沼の海外ログ』に掲載している全{len(published)}件の翻訳アーカイブ索引。"
        "AIM練習・理論、ゲーミングマウス、マウスパッド・ソールのカテゴリ別に全スレッドを一覧できます。"
    )
    if len(archive_desc_raw) > 155:
        archive_desc_raw = archive_desc_raw[:154] + "…"
    archive_desc_esc = html.escape(archive_desc_raw)

    archive_item_elements = [
        {
            "@type": "ListItem",
            "position": idx_pos,
            "name": _strip_markdown_plain(str(a_item.get("title_ja") or "")),
            "url": f"{site_base_url}/articles/{a_item.get('id')}.html",
        }
        for idx_pos, a_item in enumerate(published, start=1)
        if a_item.get("id")
    ]
    archive_collection_json_ld = {
        "@context": "https://schema.org",
        "@type": "CollectionPage",
        "name": archive_title_full,
        "url": archive_canonical_url,
        "inLanguage": "ja",
        "description": archive_desc_raw,
        "mainEntity": {
            "@type": "ItemList",
            "numberOfItems": len(archive_item_elements),
            "itemListElement": archive_item_elements,
        },
    }
    archive_breadcrumb_json_ld = {
        "@context": "https://schema.org",
        "@type": "BreadcrumbList",
        "itemListElement": [
            {
                "@type": "ListItem",
                "position": 1,
                "name": "エイム沼の海外ログ",
                "item": f"{site_base_url}/",
            },
            {
                "@type": "ListItem",
                "position": 2,
                "name": "全スレッド索引",
                "item": archive_canonical_url,
            },
        ],
    }
    archive_json_ld_str = json.dumps(
        [archive_collection_json_ld, archive_breadcrumb_json_ld],
        ensure_ascii=False,
    ).replace("</", "<\\/")

    archive_html = f"""<!DOCTYPE html>
<html lang="ja">
<head>
  <meta charset="utf-8">
  <meta name="viewport" content="width=device-width, initial-scale=1">
  <title>{archive_title_full}</title>
  <meta name="description" content="{archive_desc_esc}">
  <meta name="robots" content="index, follow">{google_verify_tag}{ga_head_tag}
  <link rel="canonical" href="{archive_canonical_esc}">{feed_link_tag}
  <meta property="og:type" content="website">
  <meta property="og:site_name" content="エイム沼の海外ログ">
  <meta property="og:locale" content="ja_JP">
  <meta property="og:title" content="{archive_title_full}">
  <meta property="og:description" content="{archive_desc_esc}">
  <meta property="og:url" content="{archive_canonical_esc}">{index_og_img_tags}
  {index_tw_card_tags}{index_twitter_site_tag}
  <meta name="twitter:title" content="{archive_title_full}">
  <meta name="twitter:description" content="{archive_desc_esc}">
  <script type="application/ld+json">{archive_json_ld_str}</script>
  {root_css_tag}
  {font_links}
</head>
<body id="top">
  <header class="masthead">
    <div class="masthead-Compact">
      <a href="index.html" class="masthead-Compact-brand">エイム沼の海外ログ</a>
      <a href="index.html" class="back-index-link">← スレッド一覧へ戻る</a>
    </div>
  </header>
  <main class="archive-wrap">
    <header class="archive-head">
      <h1 class="archive-title">全スレッド索引（{len(published)}件）</h1>
      <p class="archive-lead">これまでに翻訳・収録した海外Redditの競技エイム理論・マウス・マウスパッド議論の全アーカイブ一覧です。<a href="devices/index.html">デバイス別・海外評判まとめ一覧 →</a></p>
      {archive_jump_nav_html}
    </header>
    {archive_sections_html}
    <div class="back-to-top-wrap">
      <div class="share-group">
        <button type="button" class="share-btn" onclick="shareToX()">Xでシェア ↗</button>
        <button type="button" class="share-btn" onclick="copyPageUrl(this)">URLコピー</button>
      </div>
      <button type="button" class="back-to-top-btn" onclick="window.scrollTo({{top: 0, behavior: 'smooth'}})">↑ 一番上へ戻る</button>
    </div>
  </main>
  <footer class="colophon">
    <div class="colophon-inner">
      <div>
        <p class="colophon-title">エイム沼の海外ログ</p>
        <p>海外フォーラムの議論スレッドを翻訳・編纂しているアーカイブサイトです。Amazonのアソシエイトおよび楽天アフィリエイトプログラムに参加しています。</p>
      </div>
      <div class="colophon-mono">
        <div>SOURCES: r/FPSAimTrainer / r/MouseReview / r/MousepadReview</div>
        <div>UPDATED: {updated_date} · {len(published)} THREADS</div>
        <div>INDEX: <a href="index.html">トップへ戻る</a> / <a href="devices/index.html">デバイス別評判一覧</a></div>
        {x_footer_html}
      </div>
    </div>
  </footer>
  <script>
    function shareToX() {{
      const u = window.location.href;
      const rawT = document.title || '';
      const t = rawT.length > 105 ? rawT.slice(0, 104) + '…' : rawT;
      window.open('https://x.com/intent/tweet?text=' + encodeURIComponent(t) + '&url=' + encodeURIComponent(u), '_blank', 'noopener');
    }}
    function copyPageUrl(btn) {{
      const u = window.location.href;
      if (navigator.clipboard && navigator.clipboard.writeText) {{
        navigator.clipboard.writeText(u);
      }}
      const orig = btn.textContent;
      btn.textContent = 'コピー完了';
      setTimeout(() => {{ btn.textContent = orig; }}, 1600);
    }}
  </script>
</body>
</html>"""
    (out_dir / "archive.html").write_text(archive_html, encoding="utf-8")

    # デバイス別・海外評判まとめページ (dist/devices/*.html) および一覧ページ (dist/devices/index.html) の自動生成
    device_cat_sections_order: list[tuple[str, str]] = [
        ("mouse", "ゲーミングマウス"),
        ("mousepad", "マウスパッド"),
        ("skates", "マウスソール"),
    ]
    hubs_by_cat: dict[str, list[dict[str, Any]]] = {k: [] for k, _ in device_cat_sections_order}
    for h_item in device_hubs:
        if h_item["category"] in hubs_by_cat:
            hubs_by_cat[h_item["category"]].append(h_item)

    for hub in device_hubs:
        h_name = str(hub["name"])
        h_name_esc = html.escape(h_name)
        h_slug = str(hub["slug"])
        h_slug_esc = html.escape(h_slug)
        h_cat = str(hub["category"])
        h_cat_label = CATEGORY_LABELS.get(h_cat, h_cat)
        h_cat_esc = html.escape(h_cat_label)
        h_mentions = int(hub["mentions"])
        h_pos = int(hub["positive"])
        h_neu = int(hub["neutral"])
        h_neg = int(hub["negative"])

        # 評価サマリー文（データ件数に基づく事実ベース）
        if h_pos > 0 and h_neg > 0:
            summary_lead = (
                f"海外Reddit（r/MouseReview / r/MousepadReview / r/FPSAimTrainer）の{h_mentions}件のスレッドから"
                f"「{h_name_esc}」に関する評価を集計しました。高評価{h_pos}件・比較言及{h_neu}件に対し、"
                f"注意点や弱点の指摘が{h_neg}件あり、強みと相性面の両方を確認できます。"
            )
        elif h_pos > 0:
            summary_lead = (
                f"海外Redditの{h_mentions}件のスレッドで「{h_name_esc}」が議論・紹介されています。"
                f"うち{h_pos}件で推奨・高評価（比較言及{h_neu}件）として挙げられており、海外ユーザーからの評価が安定している{h_cat_esc}です。"
            )
        else:
            summary_lead = (
                f"海外Redditの{h_mentions}件のスレッドで「{h_name_esc}」が比較・言及されています"
                f"（比較言及{h_neu}件／注意点{h_neg}件）。他モデルとの比較文脈やユーザーの使用感をまとめています。"
            )

        # 評価ポイント一覧（高評価 / 注意点・課題 / 比較・言及）
        review_groups_meta = [
            ("positive", "高評価・おすすめの声", "status-pos"),
            ("negative", "注意点・指摘された課題", "status-neg"),
            ("neutral", "比較・使用感の言及", "status-neu"),
        ]
        review_groups_html_parts: list[str] = []
        for s_key, s_heading, s_cls in review_groups_meta:
            grp_reviews = [r for r in hub["reviews"] if r["sentiment"] == s_key][:10]
            if not grp_reviews:
                continue
            li_parts: list[str] = []
            for rv in grp_reviews:
                rv_aid = html.escape(rv["article_id"])
                rv_title = html.escape(rv["article_title"])
                rv_comment = html.escape(rv["comment_ja"])
                li_parts.append(
                    f'<li class="device-review-item">'
                    f'<p class="device-review-text">{rv_comment}</p>'
                    f'<div class="device-review-src">出典: <a href="../articles/{rv_aid}.html">#{rv["article_num"]:02d} {rv_title}</a></div>'
                    f'</li>'
                )
            review_groups_html_parts.append(
                f'<div class="device-review-group">'
                f'<div class="device-review-group-head">'
                f'<span class="status-tag {s_cls}">{html.escape(s_heading)}</span>'
                f'<span class="co-device-meta">{len(grp_reviews)}件</span>'
                f'</div>'
                f'<ul class="device-review-list">{"".join(li_parts)}</ul>'
                f'</div>'
            )
        reviews_section_html = (
            "\n".join(review_groups_html_parts)
            if review_groups_html_parts
            else '<p class="analysis-para">各スレッド本文で詳細な比較や使用感が議論されています。</p>'
        )

        # 登場スレッド一覧（新着順で全件）
        hub_thread_items: list[str] = []
        for a_entry in hub["articles"]:
            a_obj = a_entry["article"]
            a_id_esc = html.escape(a_entry["article_id"])
            a_title_esc = html.escape(a_entry["article_title"])
            a_sub_raw = str(a_obj.get("subreddit") or "")
            a_sub_label = html.escape(SUBREDDIT_LABELS.get(a_sub_raw, "海外FPS議論"))
            a_comments, _, _ = _compute_thread_metrics(a_obj)
            raw_c = str(a_obj.get("created_at") or "")[:10]
            a_date = raw_c.replace("-", ".") if re.match(r"^\d{4}-\d{2}-\d{2}$", raw_c) else updated_date
            sent_cls, sent_lbl = SENTIMENT_BADGES.get(a_entry["sentiment"], SENTIMENT_BADGES["neutral"])
            hook_plain = _strip_markdown_plain(str(a_obj.get("hook_ja") or ""))
            if len(hook_plain) > 110:
                hook_plain = hook_plain[:110] + "…"
            hook_p_html = f'<p class="device-thread-hook">{html.escape(hook_plain)}</p>' if hook_plain else ""
            hub_thread_items.append(
                f'<li class="archive-item">'
                f'<span class="archive-num">#{a_entry["article_num"]:02d}</span>'
                f'<div>'
                f'<a class="archive-link" href="../articles/{a_id_esc}.html">{a_title_esc}</a>'
                f'{hook_p_html}'
                f'<div class="archive-meta" style="grid-column:auto;">'
                f'<span class="status-tag {sent_cls}">{html.escape(sent_lbl)}</span>'
                f'<span>{html.escape(a_date)}</span>'
                f'<a class="sub-tag" href="../index.html?sub={html.escape(a_sub_raw)}">{a_sub_label}</a>'
                f'<span>コメント {a_comments}件</span>'
                f'</div>'
                f'</div>'
                f'</li>'
            )

        # サイドバー: よく比較・併用される機材
        co_list_items: list[str] = []
        for co in hub["related_devices"]:
            co_name_esc = html.escape(co["name"])
            if co["slug"]:
                co_href = html.escape(f"{co['slug']}.html")
            else:
                co_href = html.escape(f"../index.html?q={urllib.parse.quote(co['name'])}")
            co_list_items.append(
                f'<li class="co-device-item">'
                f'<a class="co-device-link" href="{co_href}">{co_name_esc}</a>'
                f'<span class="co-device-meta">同スレ {co["count"]}件</span>'
                f'</li>'
            )
        co_devices_html = (
            f'<section class="co-device-section">'
            f'<div class="section-header"><h2 class="section-title">よく比較・併用される機材</h2></div>'
            f'<ul class="co-device-list">{"".join(co_list_items)}</ul>'
            f'</section>'
            if co_list_items else ""
        )

        # サイドバー: 同カテゴリの人気デバイス（自分自身を除く上位6件）
        same_cat_hubs = [x for x in hubs_by_cat.get(h_cat, []) if x["slug"] != h_slug][:6]
        same_cat_items = [
            (
                f'<li class="co-device-item">'
                f'<a class="co-device-link" href="{html.escape(x["slug"])}.html">{html.escape(x["name"])}</a>'
                f'<span class="co-device-meta">{x["mentions"]}件</span>'
                f'</li>'
            )
            for x in same_cat_hubs
        ]
        same_cat_html = (
            f'<section class="co-device-section">'
            f'<div class="section-header"><h2 class="section-title">同じカテゴリの注目機種</h2><a class="section-archive-link" href="index.html">一覧 →</a></div>'
            f'<ul class="co-device-list">{"".join(same_cat_items)}</ul>'
            f'</section>'
            if same_cat_items else ""
        )

        # SEO・OGP・JSON-LD
        hub_canonical_url = f"{site_base_url}/devices/{h_slug}.html"
        hub_canonical_esc = html.escape(hub_canonical_url)
        hub_title_full = f"{h_name_esc}の海外評判・レビューまとめ（{h_mentions}スレッド集計） | エイム沼の海外ログ"
        rep_comment = hub["reviews"][0]["comment_ja"] if hub["reviews"] else ""
        hub_desc_raw = (
            f"海外Redditで話題の{h_cat_label}「{h_name}」の評判・比較議論を{h_mentions}件のスレッドから集計"
            f"（高評価{h_pos}件／注意点{h_neg}件）。"
        )
        if rep_comment:
            hub_desc_raw += " " + rep_comment
        hub_desc_raw = re.sub(r"\s+", " ", hub_desc_raw).strip()
        if len(hub_desc_raw) > 155:
            hub_desc_raw = hub_desc_raw[:154] + "…"
        hub_desc_esc = html.escape(hub_desc_raw)

        hub_item_elements = [
            {
                "@type": "ListItem",
                "position": idx_pos,
                "name": a_entry["article_title"],
                "url": f"{site_base_url}/articles/{a_entry['article_id']}.html",
            }
            for idx_pos, a_entry in enumerate(hub["articles"][:20], start=1)
        ]
        hub_collection_ld = {
            "@context": "https://schema.org",
            "@type": "CollectionPage",
            "name": f"{h_name}の海外評判・レビューまとめ（{h_mentions}スレッド集計）",
            "url": hub_canonical_url,
            "inLanguage": "ja",
            "description": hub_desc_raw,
            "about": {"@type": "Thing", "name": h_name},
            "mainEntity": {
                "@type": "ItemList",
                "numberOfItems": h_mentions,
                "itemListElement": hub_item_elements,
            },
        }
        hub_breadcrumb_ld = {
            "@context": "https://schema.org",
            "@type": "BreadcrumbList",
            "itemListElement": [
                {"@type": "ListItem", "position": 1, "name": "エイム沼の海外ログ", "item": f"{site_base_url}/"},
                {"@type": "ListItem", "position": 2, "name": "デバイス別・海外評判まとめ一覧", "item": f"{site_base_url}/devices/"},
                {"@type": "ListItem", "position": 3, "name": h_name, "item": hub_canonical_url},
            ],
        }
        hub_json_ld_str = json.dumps([hub_collection_ld, hub_breadcrumb_ld], ensure_ascii=False).replace("</", "<\\/")

        hub_html = f"""<!DOCTYPE html>
<html lang="ja">
<head>
  <meta charset="utf-8">
  <meta name="viewport" content="width=device-width, initial-scale=1">
  <title>{hub_title_full}</title>
  <meta name="description" content="{hub_desc_esc}">
  <meta name="robots" content="index, follow">{google_verify_tag}{ga_head_tag}
  <link rel="canonical" href="{hub_canonical_esc}">{feed_link_tag}
  <meta property="og:type" content="website">
  <meta property="og:site_name" content="エイム沼の海外ログ">
  <meta property="og:locale" content="ja_JP">
  <meta property="og:title" content="{hub_title_full}">
  <meta property="og:description" content="{hub_desc_esc}">
  <meta property="og:url" content="{hub_canonical_esc}">{devices_og_img_tags}
  {devices_tw_card_tags}{index_twitter_site_tag}
  <meta name="twitter:title" content="{hub_title_full}">
  <meta name="twitter:description" content="{hub_desc_esc}">
  <script type="application/ld+json">{hub_json_ld_str}</script>
  {sub_css_tag}
  {font_links}
</head>
<body id="top">
  <header class="masthead">
    <div class="masthead-Compact">
      <a href="../index.html" class="masthead-Compact-brand">エイム沼の海外ログ</a>
      <a href="index.html" class="back-index-link">← デバイス別評判一覧</a>
    </div>
  </header>
  <main class="article-wrap">
    <div class="article-grid">
      <div class="article-main">
        <header class="thread-header">
          <div class="thread-meta-bar">
            <a class="sub-tag" href="../index.html">トップ</a>
            <span class="meta-sep">/</span>
            <a class="sub-tag" href="index.html">デバイス別評判一覧</a>
            <span class="meta-sep">/</span>
            <span>{h_cat_esc}</span>
            <span class="share-group">
              <button type="button" class="share-btn" onclick="shareToX()">Xでシェア ↗</button>
              <button type="button" class="share-btn" onclick="copyPageUrl(this)">URLコピー</button>
            </span>
          </div>
          <h1 class="thread-title device-hero-name">{h_name_esc} の海外評判・レビューまとめ</h1>
        </header>

        <section class="device-summary-box">
          <div class="device-stat-grid">
            <div class="device-stat-item">
              <span class="device-stat-val">{h_mentions}件</span>
              <span class="device-stat-lbl">集計スレッド数</span>
            </div>
            <div class="device-stat-item">
              <span class="device-stat-val is-pos">{h_pos}件</span>
              <span class="device-stat-lbl">高評価・推奨</span>
            </div>
            <div class="device-stat-item">
              <span class="device-stat-val">{h_neu}件</span>
              <span class="device-stat-lbl">比較・言及</span>
            </div>
            <div class="device-stat-item">
              <span class="device-stat-val is-neg">{h_neg}件</span>
              <span class="device-stat-lbl">注意点・課題</span>
            </div>
          </div>
          <p class="device-summary-lead">{summary_lead}</p>
          <div class="shop-actions">
            <a class="shop-btn shop-btn-amzn" data-item-name="{h_name_esc}" href="{html.escape(hub['amazon_url'])}" target="_blank" rel="nofollow sponsored noopener">Amazonで最安・在庫を見る ↗</a>
            <a class="shop-btn shop-btn-rktn" data-item-name="{h_name_esc}" href="{html.escape(hub['rakuten_url'])}" target="_blank" rel="nofollow sponsored noopener">楽天で価格を見る ↗</a>
          </div>
        </section>

        <section class="device-reviews-section">
          <div class="section-header">
            <h2 class="section-title">海外ユーザーの評価ポイント</h2>
          </div>
          {reviews_section_html}
        </section>

        <section class="device-threads-section">
          <div class="section-header">
            <h2 class="section-title">{h_name_esc} が登場する海外スレッド（全{h_mentions}件）</h2>
            <a class="section-archive-link" href="../archive.html">全スレッド索引 →</a>
          </div>
          <ul class="archive-list">
            {"".join(hub_thread_items)}
          </ul>
        </section>
      </div>

      <aside class="ledger-aside">
        <div class="section-header">
          <h2 class="section-title">スレッド・機材検索</h2>
        </div>
        <form class="search-box-wrap" action="../index.html" method="get">
          <input type="search" name="q" class="search-input" placeholder="記事番号(#12)やマウス名・悩みで検索..." aria-label="スレッド検索">
        </form>

        {co_devices_html}
        {same_cat_html}
        {x_sidebar_html}
      </aside>
    </div>

    <div class="back-to-top-wrap">
      <div class="share-group">
        <button type="button" class="share-btn" onclick="shareToX()">Xでシェア ↗</button>
        <button type="button" class="share-btn" onclick="copyPageUrl(this)">URLコピー</button>
      </div>
      <button type="button" class="back-to-top-btn" onclick="window.scrollTo({{top: 0, behavior: 'smooth'}})">↑ 一番上へ戻る</button>
    </div>
  </main>

  <footer class="colophon">
    <div class="colophon-inner">
      <div>
        <p class="colophon-title">エイム沼の海外ログ</p>
        <p>海外フォーラムの議論スレッドを翻訳・編纂しているアーカイブサイトです。Amazonのアソシエイトおよび楽天アフィリエイトプログラムに参加しています。</p>
      </div>
      <div class="colophon-mono">
        <div>SOURCES: r/FPSAimTrainer / r/MouseReview / r/MousepadReview</div>
        <div>UPDATED: {updated_date} · {len(published)} THREADS</div>
        <div>INDEX: <a href="../archive.html">全スレッド索引</a> / <a href="index.html">デバイス別評判一覧</a></div>
        {x_footer_html}
      </div>
    </div>
  </footer>
  <script>
    function shareToX() {{
      const u = window.location.href;
      const rawT = document.title || '';
      const t = rawT.length > 105 ? rawT.slice(0, 104) + '…' : rawT;
      window.open('https://x.com/intent/tweet?text=' + encodeURIComponent(t) + '&url=' + encodeURIComponent(u), '_blank', 'noopener');
    }}
    function copyPageUrl(btn) {{
      const u = window.location.href;
      if (navigator.clipboard && navigator.clipboard.writeText) {{
        navigator.clipboard.writeText(u);
      }}
      const orig = btn.textContent;
      btn.textContent = 'コピー完了';
      setTimeout(() => {{ btn.textContent = orig; }}, 1600);
    }}
  </script>
</body>
</html>"""
        (devices_dir / f"{h_slug}.html").write_text(hub_html, encoding="utf-8")

    # デバイス別・海外評判まとめ一覧 (dist/devices/index.html)
    dev_idx_jump_links: list[str] = []
    dev_idx_sections: list[str] = []
    for cat_k, cat_title in device_cat_sections_order:
        cat_hubs = hubs_by_cat.get(cat_k) or []
        if not cat_hubs:
            continue
        cat_k_esc = html.escape(cat_k)
        cat_title_esc = html.escape(cat_title)
        dev_idx_jump_links.append(
            f'<a class="archive-jump-link" href="#dev-{cat_k_esc}">{cat_title_esc} ({len(cat_hubs)}機種)</a>'
        )
        rows_html: list[str] = []
        for h in cat_hubs:
            hn_esc = html.escape(h["name"])
            hs_esc = html.escape(h["slug"])
            top_comment = ""
            pos_rvs = [r for r in h["reviews"] if r["sentiment"] == "positive"]
            if pos_rvs:
                top_comment = pos_rvs[0]["comment_ja"]
            elif h["reviews"]:
                top_comment = h["reviews"][0]["comment_ja"]
            comment_p = f'<p class="device-index-comment">{html.escape(top_comment)}</p>' if top_comment else ""
            rows_html.append(
                f'<div class="device-index-row">'
                f'<div>'
                f'<h3 class="device-index-name"><a href="{hs_esc}.html">{hn_esc}</a></h3>'
                f'<div class="device-index-stats">集計 {h["mentions"]}スレッド · 高評価 {h["positive"]}件 · 比較 {h["neutral"]}件 · 注意点 {h["negative"]}件</div>'
                f'{comment_p}'
                f'</div>'
                f'<div class="shop-actions">'
                f'<a class="shop-btn shop-btn-amzn" data-item-name="{hn_esc}" href="{html.escape(h["amazon_url"])}" target="_blank" rel="nofollow sponsored noopener">Amazon ↗</a>'
                f'<a class="shop-btn shop-btn-rktn" data-item-name="{hn_esc}" href="{html.escape(h["rakuten_url"])}" target="_blank" rel="nofollow sponsored noopener">楽天 ↗</a>'
                f'</div>'
                f'</div>'
            )
        dev_idx_sections.append(
            f'<section class="archive-cat-section" id="dev-{cat_k_esc}">\n'
            f'  <div class="section-header">\n'
            f'    <h2 class="section-title">{cat_title_esc}（{len(cat_hubs)}機種）</h2>\n'
            f'  </div>\n'
            f'  <div class="device-index-list">\n'
            + "\n".join(rows_html)
            + '\n  </div>\n</section>'
        )

    dev_idx_jump_html = (
        f'<nav class="archive-jump-nav" aria-label="カテゴリ別ジャンプ">{"".join(dev_idx_jump_links)}</nav>'
        if dev_idx_jump_links else ""
    )
    dev_idx_sections_html = (
        "\n".join(dev_idx_sections)
        if dev_idx_sections
        else f'<p class="analysis-para">現在、複数スレッド（{MIN_DEVICE_HUB_MENTIONS}件以上）で言及されたデバイスを集計中です。</p>'
    )
    dev_idx_canonical = f"{site_base_url}/devices/"
    dev_idx_canonical_esc = html.escape(dev_idx_canonical)
    dev_idx_title = "デバイス別・海外評判まとめ一覧 | エイム沼の海外ログ"
    dev_idx_desc_raw = (
        f"海外Redditで複数回議論されているゲーミングマウス・マウスパッド・ソール全{len(device_hubs)}機種の海外評判まとめ一覧。"
    )
    if len(dev_idx_desc_raw) > 155:
        dev_idx_desc_raw = dev_idx_desc_raw[:154] + "…"
    dev_idx_desc_esc = html.escape(dev_idx_desc_raw)
    dev_idx_item_elements = [
        {
            "@type": "ListItem",
            "position": pos_i,
            "name": h["name"],
            "url": f"{site_base_url}/devices/{h['slug']}.html",
        }
        for pos_i, h in enumerate(device_hubs, start=1)
    ]
    dev_idx_collection_ld = {
        "@context": "https://schema.org",
        "@type": "CollectionPage",
        "name": dev_idx_title,
        "url": dev_idx_canonical,
        "inLanguage": "ja",
        "description": dev_idx_desc_raw,
        "mainEntity": {
            "@type": "ItemList",
            "numberOfItems": len(dev_idx_item_elements),
            "itemListElement": dev_idx_item_elements,
        },
    }
    dev_idx_breadcrumb_ld = {
        "@context": "https://schema.org",
        "@type": "BreadcrumbList",
        "itemListElement": [
            {"@type": "ListItem", "position": 1, "name": "エイム沼の海外ログ", "item": f"{site_base_url}/"},
            {"@type": "ListItem", "position": 2, "name": "デバイス別・海外評判まとめ一覧", "item": dev_idx_canonical},
        ],
    }
    dev_idx_json_ld_str = json.dumps([dev_idx_collection_ld, dev_idx_breadcrumb_ld], ensure_ascii=False).replace("</", "<\\/")

    dev_idx_html = f"""<!DOCTYPE html>
<html lang="ja">
<head>
  <meta charset="utf-8">
  <meta name="viewport" content="width=device-width, initial-scale=1">
  <title>{dev_idx_title}</title>
  <meta name="description" content="{dev_idx_desc_esc}">
  <meta name="robots" content="index, follow">{google_verify_tag}{ga_head_tag}
  <link rel="canonical" href="{dev_idx_canonical_esc}">{feed_link_tag}
  <meta property="og:type" content="website">
  <meta property="og:site_name" content="エイム沼の海外ログ">
  <meta property="og:locale" content="ja_JP">
  <meta property="og:title" content="{dev_idx_title}">
  <meta property="og:description" content="{dev_idx_desc_esc}">
  <meta property="og:url" content="{dev_idx_canonical_esc}">{devices_og_img_tags}
  {devices_tw_card_tags}{index_twitter_site_tag}
  <meta name="twitter:title" content="{dev_idx_title}">
  <meta name="twitter:description" content="{dev_idx_desc_esc}">
  <script type="application/ld+json">{dev_idx_json_ld_str}</script>
  {sub_css_tag}
  {font_links}
</head>
<body id="top">
  <header class="masthead">
    <div class="masthead-Compact">
      <a href="../index.html" class="masthead-Compact-brand">エイム沼の海外ログ</a>
      <a href="../index.html" class="back-index-link">← スレッド一覧へ戻る</a>
    </div>
  </header>
  <main class="archive-wrap">
    <header class="archive-head">
      <h1 class="archive-title">デバイス別・海外評判まとめ一覧（{len(device_hubs)}機種）</h1>
      <p class="archive-lead">海外Redditで{MIN_DEVICE_HUB_MENTIONS}スレッド以上言及されたゲーミングマウス・マウスパッド・ソールの評判と関連議論を機種別に整理しています。</p>
      {dev_idx_jump_html}
    </header>
    {dev_idx_sections_html}
    <div class="back-to-top-wrap">
      <div class="share-group">
        <button type="button" class="share-btn" onclick="shareToX()">Xでシェア ↗</button>
        <button type="button" class="share-btn" onclick="copyPageUrl(this)">URLコピー</button>
      </div>
      <button type="button" class="back-to-top-btn" onclick="window.scrollTo({{top: 0, behavior: 'smooth'}})">↑ 一番上へ戻る</button>
    </div>
  </main>
  <footer class="colophon">
    <div class="colophon-inner">
      <div>
        <p class="colophon-title">エイム沼の海外ログ</p>
        <p>海外フォーラムの議論スレッドを翻訳・編纂しているアーカイブサイトです。Amazonのアソシエイトおよび楽天アフィリエイトプログラムに参加しています。</p>
      </div>
      <div class="colophon-mono">
        <div>SOURCES: r/FPSAimTrainer / r/MouseReview / r/MousepadReview</div>
        <div>UPDATED: {updated_date} · {len(published)} THREADS</div>
        <div>INDEX: <a href="../index.html">トップへ戻る</a> / <a href="../archive.html">全スレッド索引</a></div>
        {x_footer_html}
      </div>
    </div>
  </footer>
  <script>
    function shareToX() {{
      const u = window.location.href;
      const rawT = document.title || '';
      const t = rawT.length > 105 ? rawT.slice(0, 104) + '…' : rawT;
      window.open('https://x.com/intent/tweet?text=' + encodeURIComponent(t) + '&url=' + encodeURIComponent(u), '_blank', 'noopener');
    }}
    function copyPageUrl(btn) {{
      const u = window.location.href;
      if (navigator.clipboard && navigator.clipboard.writeText) {{
        navigator.clipboard.writeText(u);
      }}
      const orig = btn.textContent;
      btn.textContent = 'コピー完了';
      setTimeout(() => {{ btn.textContent = orig; }}, 1600);
    }}
  </script>
</body>
</html>"""
    (devices_dir / "index.html").write_text(dev_idx_html, encoding="utf-8")

    # Google Search Console / クローラー向け sitemap.xml ＆ robots.txt の自動生成
    today_iso = dt.datetime.now(dt.timezone.utc).strftime("%Y-%m-%d")
    latest_lastmod = today_iso
    if published:
        first_date = str(published[0].get("created_at") or "")[:10]
        if re.match(r"^\d{4}-\d{2}-\d{2}$", first_date):
            latest_lastmod = first_date

    sitemap_urls: list[str] = [
        f"  <url>\n"
        f"    <loc>{html.escape(site_base_url)}/</loc>\n"
        f"    <lastmod>{latest_lastmod}</lastmod>\n"
        f"    <changefreq>daily</changefreq>\n"
        f"    <priority>1.0</priority>\n"
        f"  </url>",
        f"  <url>\n"
        f"    <loc>{html.escape(site_base_url)}/archive.html</loc>\n"
        f"    <lastmod>{latest_lastmod}</lastmod>\n"
        f"    <changefreq>daily</changefreq>\n"
        f"    <priority>0.9</priority>\n"
        f"  </url>",
        f"  <url>\n"
        f"    <loc>{html.escape(site_base_url)}/devices/</loc>\n"
        f"    <lastmod>{latest_lastmod}</lastmod>\n"
        f"    <changefreq>daily</changefreq>\n"
        f"    <priority>0.9</priority>\n"
        f"  </url>",
    ]
    for hub in device_hubs:
        hub_loc = f"{site_base_url}/devices/{hub['slug']}.html"
        hub_lastmod = hub["latest_date"] or latest_lastmod
        sitemap_urls.append(
            f"  <url>\n"
            f"    <loc>{html.escape(hub_loc)}</loc>\n"
            f"    <lastmod>{hub_lastmod}</lastmod>\n"
            f"    <changefreq>weekly</changefreq>\n"
            f"    <priority>0.85</priority>\n"
            f"  </url>"
        )
    for art in published:
        aid = str(art.get("id") or "").strip()
        if not aid:
            continue
        art_loc = f"{site_base_url}/articles/{aid}.html"
        raw_date = str(art.get("created_at") or "")[:10]
        lastmod = raw_date if re.match(r"^\d{4}-\d{2}-\d{2}$", raw_date) else today_iso
        sitemap_urls.append(
            f"  <url>\n"
            f"    <loc>{html.escape(art_loc)}</loc>\n"
            f"    <lastmod>{lastmod}</lastmod>\n"
            f"    <changefreq>monthly</changefreq>\n"
            f"    <priority>0.8</priority>\n"
            f"  </url>"
        )

    sitemap_xml = (
        '<?xml version="1.0" encoding="UTF-8"?>\n'
        '<urlset xmlns="http://www.sitemaps.org/schemas/sitemap/0.9">\n'
        + "\n".join(sitemap_urls)
        + "\n</urlset>\n"
    )
    (out_dir / "sitemap.xml").write_text(sitemap_xml, encoding="utf-8")

    sitemap_txt_lines = (
        [f"{site_base_url}/", f"{site_base_url}/archive.html", f"{site_base_url}/devices/"]
        + [f"{site_base_url}/devices/{hub['slug']}.html" for hub in device_hubs]
        + [
            f"{site_base_url}/articles/{str(art.get('id')).strip()}.html"
            for art in published
            if str(art.get("id") or "").strip()
        ]
    )
    (out_dir / "sitemap.txt").write_text("\n".join(sitemap_txt_lines) + "\n", encoding="utf-8")

    # Search Console代替サイトマップ兼フィードリーダー向け Atom 1.0 フィード (feed.xml) の自動生成
    def _xml_safe_text(val: str) -> str:
        """XML 1.0 で不正となる制御文字を除去してエスケープする。"""
        cleaned = re.sub(r"[\x00-\x08\x0b\x0c\x0e-\x1f]", "", str(val or ""))
        return html.escape(cleaned, quote=False)

    def _to_rfc3339_utc(raw_ts: str, fallback_iso: str) -> str:
        s = str(raw_ts or "").strip()
        if not s:
            return fallback_iso
        if re.match(r"^\d{4}-\d{2}-\d{2}$", s):
            return f"{s}T00:00:00Z"
        try:
            parsed = dt.datetime.fromisoformat(s.replace("Z", "+00:00"))
            if parsed.tzinfo is None:
                parsed = parsed.replace(tzinfo=dt.timezone.utc)
            return parsed.astimezone(dt.timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")
        except ValueError:
            return fallback_iso

    now_rfc3339 = dt.datetime.now(dt.timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")
    feed_updated = (
        _to_rfc3339_utc(str(published[0].get("created_at") or ""), now_rfc3339)
        if published
        else now_rfc3339
    )
    feed_entries: list[str] = []
    for art in published:
        aid = str(art.get("id") or "").strip()
        if not aid:
            continue
        art_loc = f"{site_base_url}/articles/{aid}.html"
        art_title = _strip_markdown_plain(str(art.get("title_ja") or "")) or f"記事 #{aid}"
        art_summary = _strip_markdown_plain(str(art.get("hook_ja") or ""))
        art_cat = SUBREDDIT_LABELS.get(str(art.get("subreddit") or ""), "海外FPS議論")
        art_updated = _to_rfc3339_utc(str(art.get("created_at") or ""), feed_updated)
        summary_xml = (
            f"    <summary type=\"text\">{_xml_safe_text(art_summary)}</summary>\n"
            if art_summary
            else ""
        )
        feed_entries.append(
            "  <entry>\n"
            f"    <title>{_xml_safe_text(art_title)}</title>\n"
            f"    <id>{_xml_safe_text(art_loc)}</id>\n"
            f"    <link href=\"{html.escape(art_loc)}\" rel=\"alternate\" type=\"text/html\"/>\n"
            f"    <updated>{art_updated}</updated>\n"
            f"    <category term=\"{html.escape(art_cat)}\"/>\n"
            f"{summary_xml}"
            "  </entry>"
        )
    # デバイス別まとめページもAtomフィードへ含め、Search Console経由で発見されやすくする
    if device_hubs:
        dev_idx_loc = f"{site_base_url}/devices/"
        feed_entries.append(
            "  <entry>\n"
            "    <title>デバイス別・海外評判まとめ一覧 | エイム沼の海外ログ</title>\n"
            f"    <id>{_xml_safe_text(dev_idx_loc)}</id>\n"
            f"    <link href=\"{html.escape(dev_idx_loc)}\" rel=\"alternate\" type=\"text/html\"/>\n"
            f"    <updated>{feed_updated}</updated>\n"
            "    <category term=\"デバイスまとめ\"/>\n"
            f"    <summary type=\"text\">海外Redditで複数回議論されたゲーミングマウス・マウスパッド・ソール全{len(device_hubs)}機種の評判まとめ一覧。</summary>\n"
            "  </entry>"
        )
        for hub in device_hubs:
            hub_loc = f"{site_base_url}/devices/{hub['slug']}.html"
            hub_title = f"{hub['name']} の海外評判・レビューまとめ"
            hub_updated = _to_rfc3339_utc(str(hub.get("latest_date") or ""), feed_updated)
            hub_summary = (
                f"海外Redditで{hub['mentions']}件のスレッドに登場した {hub['name']} の評価・比較まとめ。"
            )
            feed_entries.append(
                "  <entry>\n"
                f"    <title>{_xml_safe_text(hub_title)}</title>\n"
                f"    <id>{_xml_safe_text(hub_loc)}</id>\n"
                f"    <link href=\"{html.escape(hub_loc)}\" rel=\"alternate\" type=\"text/html\"/>\n"
                f"    <updated>{hub_updated}</updated>\n"
                "    <category term=\"デバイスまとめ\"/>\n"
                f"    <summary type=\"text\">{_xml_safe_text(hub_summary)}</summary>\n"
                "  </entry>"
            )

    feed_xml = (
        '<?xml version="1.0" encoding="UTF-8"?>\n'
        '<feed xmlns="http://www.w3.org/2005/Atom" xml:lang="ja">\n'
        "  <title>エイム沼の海外ログ</title>\n"
        "  <subtitle>海外Redditの競技エイム理論・ゲーミングマウス・マウスパッド議論の翻訳アーカイブ</subtitle>\n"
        f"  <id>{html.escape(site_base_url, quote=False)}/</id>\n"
        f'  <link href="{html.escape(site_base_url)}/" rel="alternate" type="text/html"/>\n'
        f'  <link href="{html.escape(site_base_url)}/feed.xml" rel="self" type="application/atom+xml"/>\n'
        f"  <updated>{feed_updated}</updated>\n"
        "  <author>\n"
        "    <name>エイム沼の海外ログ</name>\n"
        "  </author>\n"
        + "\n".join(feed_entries)
        + "\n</feed>\n"
    )
    (out_dir / "feed.xml").write_text(feed_xml, encoding="utf-8")

    robots_txt = (
        "User-agent: *\n"
        "Allow: /\n"
        f"Sitemap: {site_base_url}/sitemap.xml\n"
        f"Sitemap: {site_base_url}/sitemap.txt\n"
        f"Sitemap: {site_base_url}/feed.xml\n"
    )
    (out_dir / "robots.txt").write_text(robots_txt, encoding="utf-8")


def build_x_poster(
    articles: list[dict[str, Any]],
    out_path: Path = X_POSTER_FILE,
    master: dict[str, dict[str, str]] | None = None,
    env: dict[str, str] | None = None,
) -> Path:
    """
    PCローカル専用の「Xワンクリック投稿ボード (x_poster.html)」を生成する。
    公開サイト(dist/)には含めず、file:/// でダブルクリックするだけでオフライン動作する。
    - 1ポスト目（URLなし）と2ポスト目（リプ欄・URL付き）を画面上で直接編集可能
    - ボタン1回で「2ポスト目をクリップボード自動コピー ＋ 1ポスト目入力済みX画面オープン」を実行
    """
    published = [a for a in articles if a.get("status") == "published"]
    if not published and articles:
        published = list(articles)
    published.sort(key=lambda a: a.get("created_at", ""), reverse=True)

    cfg = env if env is not None else os.environ
    site_base_url = (cfg.get("SITE_BASE_URL") or "https://aimswamp.com").strip().rstrip("/")
    _, device_hub_by_key = aggregate_device_hubs(published, master, env)

    now_utc = dt.datetime.now(dt.timezone.utc)
    built_at_label = dt.datetime.now().strftime("%Y-%m-%d %H:%M")
    total_articles = len(published)
    poster_items: list[dict[str, Any]] = []

    for idx_zero, art in enumerate(published):
        aid = str(art.get("id") or "").strip()
        if not aid:
            continue
        art_num = total_articles - idx_zero
        sub = str(art.get("subreddit") or "")
        cat_label = SUBREDDIT_LABELS.get(sub, "海外FPS議論")
        title = _strip_markdown_plain(str(art.get("title_ja") or ""))
        hook = _strip_markdown_plain(str(art.get("hook_ja") or ""))
        created_raw = str(art.get("created_at") or "").strip()
        date_str = created_raw[:10] if re.match(r"^\d{4}-\d{2}-\d{2}", created_raw) else ""
        comments_cnt, _, _ = _compute_thread_metrics(art)

        # 登場デバイスとハブ紐付け情報を整理
        seen_dev_keys: set[str] = set()
        dev_entries: list[dict[str, Any]] = []
        max_hub_mentions = 0
        for dev in art.get("devices") or []:
            raw_name = normalize_product_name_jp(str(dev.get("name") or ""))
            if not raw_name:
                continue
            dkey = _canonical_device_key(raw_name)
            if not dkey or dkey in seen_dev_keys:
                continue
            seen_dev_keys.add(dkey)
            hub = device_hub_by_key.get(dkey)
            hub_mentions = int(hub.get("mentions", 0)) if hub else 0
            if hub_mentions > max_hub_mentions:
                max_hub_mentions = hub_mentions
            dev_entries.append({
                "name": hub["name"] if hub else raw_name,
                "hub_slug": hub["slug"] if hub else "",
                "hub_mentions": hub_mentions,
            })

        # Xで伸びやすい順スコア（人気デバイスあり・コメント豊富・新着を優先）
        rec_score = min(comments_cnt, 30) + min(len(dev_entries) * 6, 18)
        if max_hub_mentions > 0:
            rec_score += 35 + min(max_hub_mentions * 2, 30)
        if date_str:
            try:
                art_dt = dt.datetime.strptime(date_str, "%Y-%m-%d").replace(tzinfo=dt.timezone.utc)
                age_days = max(0, (now_utc - art_dt).days)
                if age_days <= 7:
                    rec_score += 25
                elif age_days <= 21:
                    rec_score += 14
                elif age_days <= 45:
                    rec_score += 6
            except ValueError:
                pass

        consensus = [
            _strip_markdown_plain(str(p)).strip()
            for p in (art.get("consensus_points") or [])
            if str(p).strip()
        ][:4]

        poster_items.append({
            "id": aid,
            "num": art_num,
            "title": title,
            "sub": sub,
            "cat": cat_label,
            "date": date_str,
            "comments": comments_cnt,
            "devices": dev_entries[:6],
            "consensus": consensus,
            "hook": hook,
            "main_post": build_x_main_post_draft(art),
            "reply_post": build_x_reply_text(art, site_base_url, device_hub_by_key),
            "article_url": f"{site_base_url}/articles/{aid}.html",
            "rec_score": rec_score,
        })

    safe_json = json.dumps(poster_items, ensure_ascii=False).replace("</", "<\\/")

    poster_html = r"""<!DOCTYPE html>
<html lang="ja">
<head>
  <meta charset="utf-8">
  <meta name="viewport" content="width=device-width, initial-scale=1">
  <title>X投稿ボード（ローカル専用） | エイム沼の海外ログ</title>
  <style>
    :root {
      --bg: #f6f3ec;
      --surface: #ffffff;
      --surface-soft: #faf8f3;
      --border: #e3dccf;
      --border-strong: #cfc5b3;
      --ink: #1c1917;
      --muted: #676158;
      --accent: #b45309;
      --accent-soft: #fef3e2;
      --x-black: #0f1419;
      --x-black-hover: #272c30;
      --ok: #15803d;
      --ok-soft: #dcfce7;
      --warn: #dc2626;
      --warn-soft: #fee2e2;
      --radius: 10px;
    }
    * { box-sizing: border-box; }
    body {
      margin: 0;
      background: var(--bg);
      color: var(--ink);
      font-family: "BIZ UDPGothic", "Hiragino Sans", "Yu Gothic UI", "Meiryo", system-ui, sans-serif;
      font-size: 14px;
      line-height: 1.6;
    }
    .wrap {
      max-width: 1080px;
      margin: 0 auto;
      padding: 20px 16px 72px;
    }
    .topbar {
      display: flex;
      flex-wrap: wrap;
      justify-content: space-between;
      align-items: flex-end;
      gap: 12px;
      padding-bottom: 14px;
      border-bottom: 2px solid var(--ink);
    }
    .topbar h1 {
      margin: 0;
      font-size: 20px;
      letter-spacing: 0.02em;
    }
    .topbar .sub {
      margin: 4px 0 0;
      color: var(--muted);
      font-size: 12px;
    }
    .topbar code {
      background: #ece6da;
      padding: 1px 6px;
      border-radius: 4px;
      font-family: Consolas, ui-monospace, monospace;
      font-size: 12px;
    }
    .stats-bar {
      display: flex;
      flex-wrap: wrap;
      gap: 8px;
      align-items: center;
    }
    .stat-pill {
      background: var(--surface);
      border: 1px solid var(--border);
      border-radius: 999px;
      padding: 4px 12px;
      font-size: 12px;
      font-weight: 700;
    }
    .stat-pill.unposted { border-color: var(--accent); color: var(--accent); background: var(--accent-soft); }
    .stat-pill.posted { border-color: #86efac; color: var(--ok); background: var(--ok-soft); }

    .guide-strip {
      margin-top: 14px;
      background: var(--surface);
      border: 1px solid var(--border);
      border-left: 4px solid var(--x-black);
      border-radius: var(--radius);
      padding: 12px 16px;
      display: grid;
      grid-template-columns: repeat(3, minmax(0, 1fr));
      gap: 12px;
    }
    .guide-step {
      display: flex;
      gap: 8px;
      align-items: flex-start;
      font-size: 13px;
    }
    .step-badge {
      flex: 0 0 auto;
      background: var(--x-black);
      color: #fff;
      font-size: 11px;
      font-weight: 700;
      padding: 2px 7px;
      border-radius: 999px;
      margin-top: 1px;
    }
    .kbd {
      display: inline-block;
      background: #f1ede4;
      border: 1px solid var(--border-strong);
      border-radius: 4px;
      padding: 0 5px;
      font-family: Consolas, ui-monospace, monospace;
      font-size: 12px;
      font-weight: 700;
    }

    .toolbar {
      position: sticky;
      top: 0;
      z-index: 20;
      margin-top: 14px;
      background: rgba(246, 243, 236, 0.96);
      backdrop-filter: blur(6px);
      padding: 10px 0 12px;
      border-bottom: 1px solid var(--border);
      display: flex;
      flex-direction: column;
      gap: 8px;
    }
    .toolbar-row {
      display: flex;
      flex-wrap: wrap;
      gap: 8px;
      align-items: center;
    }
    .search-input {
      flex: 1 1 240px;
      min-width: 180px;
      padding: 8px 12px;
      border: 1px solid var(--border-strong);
      border-radius: 8px;
      background: var(--surface);
      font-size: 14px;
      color: var(--ink);
    }
    .search-input:focus { outline: 2px solid var(--accent); border-color: var(--accent); }
    .select-sort {
      padding: 8px 10px;
      border: 1px solid var(--border-strong);
      border-radius: 8px;
      background: var(--surface);
      font-size: 13px;
      color: var(--ink);
    }
    .seg-group {
      display: inline-flex;
      background: #ebe5d9;
      padding: 2px;
      border-radius: 8px;
      gap: 2px;
    }
    .seg-btn {
      border: none;
      background: transparent;
      color: var(--muted);
      padding: 5px 11px;
      border-radius: 6px;
      font-size: 12px;
      font-weight: 700;
      cursor: pointer;
    }
    .seg-btn.active {
      background: var(--surface);
      color: var(--ink);
      box-shadow: 0 1px 2px rgba(0, 0, 0, 0.08);
    }
    .check-chip {
      display: inline-flex;
      align-items: center;
      gap: 6px;
      background: var(--surface);
      border: 1px solid var(--border-strong);
      border-radius: 8px;
      padding: 5px 10px;
      font-size: 12px;
      font-weight: 700;
      cursor: pointer;
      user-select: none;
    }
    .result-info {
      margin-left: auto;
      font-size: 12px;
      color: var(--muted);
    }

    .card-list {
      margin-top: 14px;
      display: flex;
      flex-direction: column;
      gap: 14px;
    }
    .card {
      background: var(--surface);
      border: 1px solid var(--border);
      border-radius: var(--radius);
      padding: 16px;
      transition: border-color 0.15s ease;
    }
    .card.is-posted {
      opacity: 0.72;
      background: #faf9f6;
    }
    .card.just-opened {
      border-color: var(--accent);
      box-shadow: 0 0 0 2px rgba(180, 83, 9, 0.14);
    }
    .card-meta {
      display: flex;
      flex-wrap: wrap;
      align-items: center;
      gap: 8px;
      font-size: 12px;
      color: var(--muted);
    }
    .num-badge {
      font-family: Consolas, ui-monospace, monospace;
      font-weight: 700;
      color: var(--ink);
      background: #efeae0;
      padding: 2px 7px;
      border-radius: 5px;
    }
    .cat-tag {
      background: var(--accent-soft);
      color: var(--accent);
      font-weight: 700;
      padding: 2px 8px;
      border-radius: 999px;
    }
    .meta-actions {
      margin-left: auto;
      display: flex;
      align-items: center;
      gap: 10px;
    }
    .ext-link {
      color: var(--muted);
      text-decoration: none;
      font-size: 12px;
    }
    .ext-link:hover { color: var(--ink); text-decoration: underline; }
    .posted-toggle {
      display: inline-flex;
      align-items: center;
      gap: 5px;
      padding: 3px 10px;
      border-radius: 999px;
      border: 1px solid var(--border-strong);
      background: var(--surface);
      color: var(--muted);
      font-size: 12px;
      font-weight: 700;
      cursor: pointer;
    }
    .posted-toggle.active {
      background: var(--ok-soft);
      border-color: #86efac;
      color: var(--ok);
    }

    .card-title {
      margin: 8px 0 6px;
      font-size: 16px;
      line-height: 1.45;
      color: var(--ink);
    }
    .dev-row {
      display: flex;
      flex-wrap: wrap;
      gap: 6px;
      margin-bottom: 10px;
    }
    .dev-chip {
      font-size: 11px;
      background: #f3efe7;
      border: 1px solid var(--border);
      border-radius: 5px;
      padding: 2px 7px;
      color: var(--ink);
    }
    .dev-chip.has-hub {
      background: #fff7ed;
      border-color: #fdba74;
      color: #9a3412;
      font-weight: 700;
    }

    .editor-grid {
      display: grid;
      grid-template-columns: 1.35fr 1fr;
      gap: 12px;
      margin-top: 8px;
    }
    .editor-box {
      display: flex;
      flex-direction: column;
      gap: 6px;
    }
    .editor-head {
      display: flex;
      justify-content: space-between;
      align-items: center;
      gap: 8px;
      font-size: 12px;
      font-weight: 700;
    }
    .editor-head .hint-label {
      color: var(--muted);
      font-weight: 400;
      font-size: 11px;
    }
    .post-ta {
      width: 100%;
      min-height: 118px;
      padding: 10px 11px;
      border: 1px solid var(--border-strong);
      border-radius: 8px;
      background: var(--surface-soft);
      color: var(--ink);
      font-family: inherit;
      font-size: 13.5px;
      line-height: 1.55;
      resize: vertical;
    }
    .post-ta:focus {
      outline: 2px solid var(--accent);
      background: #ffffff;
      border-color: var(--accent);
    }
    .post-ta.is-over {
      border-color: var(--warn);
      background: #fff8f8;
    }
    .editor-foot {
      display: flex;
      justify-content: space-between;
      align-items: center;
      gap: 8px;
      font-size: 12px;
    }
    .char-count { color: var(--muted); font-variant-numeric: tabular-nums; }
    .char-count.is-over { color: var(--warn); font-weight: 700; }
    .mini-btns { display: flex; gap: 6px; }
    .btn-mini {
      border: 1px solid var(--border-strong);
      background: var(--surface);
      color: var(--muted);
      border-radius: 6px;
      padding: 3px 8px;
      font-size: 11px;
      cursor: pointer;
    }
    .btn-mini:hover { color: var(--ink); border-color: var(--ink); }

    .hint-details {
      margin-top: 10px;
      background: var(--surface-soft);
      border: 1px dashed var(--border-strong);
      border-radius: 8px;
      padding: 7px 11px;
      font-size: 12.5px;
    }
    .hint-details summary {
      cursor: pointer;
      color: var(--muted);
      font-weight: 700;
      user-select: none;
    }
    .hint-details ul {
      margin: 6px 0 2px;
      padding-left: 18px;
    }
    .hint-details li { margin-bottom: 3px; }

    .action-bar {
      margin-top: 12px;
      padding-top: 12px;
      border-top: 1px solid var(--border);
      display: flex;
      flex-wrap: wrap;
      gap: 8px;
      align-items: center;
    }
    .btn-x-primary {
      border: none;
      background: var(--x-black);
      color: #ffffff;
      border-radius: 8px;
      padding: 10px 18px;
      font-size: 13.5px;
      font-weight: 700;
      cursor: pointer;
      display: inline-flex;
      align-items: center;
      gap: 6px;
    }
    .btn-x-primary:hover { background: var(--x-black-hover); }
    .btn-secondary {
      border: 1px solid var(--border-strong);
      background: var(--surface);
      color: var(--ink);
      border-radius: 8px;
      padding: 9px 13px;
      font-size: 12.5px;
      font-weight: 700;
      cursor: pointer;
    }
    .btn-secondary:hover { background: #f3efe7; }
    .opened-hint {
      font-size: 12px;
      color: var(--accent);
      font-weight: 700;
    }

    .more-wrap {
      margin-top: 18px;
      text-align: center;
    }
    .btn-more {
      border: 1px solid var(--border-strong);
      background: var(--surface);
      color: var(--ink);
      border-radius: 8px;
      padding: 10px 26px;
      font-size: 13.5px;
      font-weight: 700;
      cursor: pointer;
    }
    .btn-more:hover { background: #efeae0; }
    .empty-state {
      text-align: center;
      padding: 40px 16px;
      color: var(--muted);
      background: var(--surface);
      border: 1px solid var(--border);
      border-radius: var(--radius);
    }

    .toast {
      position: fixed;
      right: 20px;
      bottom: 20px;
      z-index: 100;
      max-width: 440px;
      background: #1c1917;
      color: #ffffff;
      border-radius: 10px;
      padding: 13px 16px;
      box-shadow: 0 10px 28px rgba(0, 0, 0, 0.28);
      display: none;
      flex-direction: column;
      gap: 8px;
      font-size: 13px;
    }
    .toast.show { display: flex; }
    .toast-actions {
      display: flex;
      gap: 8px;
      justify-content: flex-end;
    }
    .toast-btn {
      border: none;
      border-radius: 6px;
      padding: 6px 12px;
      font-size: 12px;
      font-weight: 700;
      cursor: pointer;
    }
    .toast-btn-ok { background: #22c55e; color: #052e16; }
    .toast-btn-close { background: #3f3a36; color: #e7e5e4; }

    @media (max-width: 860px) {
      .guide-strip { grid-template-columns: 1fr; }
      .editor-grid { grid-template-columns: 1fr; }
    }
  </style>
</head>
<body>
  <div class="wrap">
    <header class="topbar">
      <div>
        <h1>エイム沼の海外ログ — X投稿ボード（ローカル専用）</h1>
        <p class="sub">
          最終生成: __BUILT_AT__ ／ 最新記事を反映するときは <code>python pipeline.py --x-poster</code> を実行して再読み込み
        </p>
      </div>
      <div class="stats-bar">
        <span class="stat-pill" id="stat-total">全 0 件</span>
        <span class="stat-pill unposted" id="stat-unposted">未投稿 0 件</span>
        <span class="stat-pill posted" id="stat-posted">投稿済み 0 件</span>
      </div>
    </header>

    <section class="guide-strip" aria-label="使い方">
      <div class="guide-step">
        <span class="step-badge">STEP 1</span>
        <div>気になる記事の<strong>1ポスト目（URLなし）</strong>を好みで編集します。</div>
      </div>
      <div class="guide-step">
        <span class="step-badge">STEP 2</span>
        <div><strong>「リプをコピーしてXを開く」</strong>を押すと、2ポスト目が自動コピーされXが開きます。</div>
      </div>
      <div class="guide-step">
        <span class="step-badge">STEP 3</span>
        <div>X画面の右下 <span class="kbd">＋</span>（ポストを追加）→ <span class="kbd">Ctrl+V</span> → <strong>「すべてポスト」</strong>で完了！</div>
      </div>
    </section>

    <section class="toolbar" aria-label="絞り込み">
      <div class="toolbar-row">
        <input id="q-input" class="search-input" type="search" placeholder="検索（例: #385 / ARTISAN / ガラス / OP1 8k）">
        <select id="sort-select" class="select-sort" aria-label="並び替え">
          <option value="rec">Xおすすめ順（デバイス・話題性優先）</option>
          <option value="newest">新着順（#番号）</option>
          <option value="comments">コメント多い順</option>
        </select>
        <label class="check-chip">
          <input id="dev-only" type="checkbox"> デバイス記事のみ
        </label>
      </div>
      <div class="toolbar-row">
        <div class="seg-group" id="status-tabs" role="group" aria-label="投稿ステータス">
          <button type="button" class="seg-btn active" data-status="unposted">未投稿のみ</button>
          <button type="button" class="seg-btn" data-status="all">すべて</button>
          <button type="button" class="seg-btn" data-status="posted">投稿済み</button>
        </div>
        <div class="seg-group" id="cat-tabs" role="group" aria-label="カテゴリ">
          <button type="button" class="seg-btn active" data-sub="all">全カテゴリ</button>
          <button type="button" class="seg-btn" data-sub="MouseReview">マウス</button>
          <button type="button" class="seg-btn" data-sub="MousepadReview">マウスパッド</button>
          <button type="button" class="seg-btn" data-sub="FPSAimTrainer">AIM理論</button>
        </div>
        <span class="result-info" id="result-info"></span>
      </div>
    </section>

    <main id="card-list" class="card-list"></main>
    <div id="more-wrap" class="more-wrap" style="display:none">
      <button type="button" id="btn-more" class="btn-more">さらに20件表示</button>
    </div>
  </div>

  <div id="toast" class="toast" role="status" aria-live="polite">
    <div id="toast-msg"></div>
    <div id="toast-actions" class="toast-actions"></div>
  </div>

  <script id="poster-data" type="application/json">__POSTER_JSON__</script>
  <script>
    (function () {
      const STORAGE_KEY = "aimlog_x_poster_v1";
      const X_MAX_WEIGHT = 280;
      const X_URL_WEIGHT = 23;
      const URL_RE = /https?:\/\/\S+/g;
      const PAGE_SIZE = 20;

      const items = JSON.parse(document.getElementById("poster-data").textContent || "[]");
      let state = { posted: {}, drafts: {} };
      try {
        const saved = JSON.parse(localStorage.getItem(STORAGE_KEY) || "{}");
        if (saved && typeof saved === "object") {
          state.posted = saved.posted && typeof saved.posted === "object" ? saved.posted : {};
          state.drafts = saved.drafts && typeof saved.drafts === "object" ? saved.drafts : {};
        }
      } catch (e) {}

      function saveState() {
        try {
          localStorage.setItem(STORAGE_KEY, JSON.stringify(state));
        } catch (e) {}
      }

      function xCharWeight(ch) {
        const cp = ch.codePointAt(0);
        if (
          cp <= 0x10ff ||
          (cp >= 0x2000 && cp <= 0x200d) ||
          (cp >= 0x2010 && cp <= 0x201f) ||
          (cp >= 0x2032 && cp <= 0x2037)
        ) {
          return 1;
        }
        return 2;
      }

      function xWeightedLen(text) {
        const s = String(text || "");
        let total = 0;
        let lastIndex = 0;
        URL_RE.lastIndex = 0;
        let m;
        while ((m = URL_RE.exec(s)) !== null) {
          for (const ch of s.slice(lastIndex, m.index)) total += xCharWeight(ch);
          total += X_URL_WEIGHT;
          lastIndex = m.index + m[0].length;
        }
        for (const ch of s.slice(lastIndex)) total += xCharWeight(ch);
        return total;
      }

      function fitWeight(text, maxW) {
        let cur = 0;
        let out = "";
        for (const ch of String(text || "")) {
          const w = xCharWeight(ch);
          if (cur + w > maxW - 2) return out.replace(/[、,\s・/「（(]+$/, "") + "…";
          cur += w;
          out += ch;
        }
        return out;
      }

      function composeFromConsensus(item) {
        // タイトル＋海外勢の結論箇条書きから、結論ファーストの1ポスト目下書きを作成
        const head = String(item.title || "").trim();
        const pts = (item.consensus || []).slice(0, 2);
        const lines = [];
        if (head) lines.push(head);
        for (const p of pts) {
          lines.push("・" + String(p).trim());
        }
        let joined = lines.join("\n");
        if (xWeightedLen(joined) <= 274) return joined;
        if (pts.length >= 1) {
          const shortTwo = [head, "・" + pts[0]].join("\n");
          if (xWeightedLen(shortTwo) <= 274) return shortTwo;
        }
        return fitWeight(joined, 274);
      }

      async function copyText(text) {
        const s = String(text || "");
        if (navigator.clipboard && navigator.clipboard.writeText) {
          try {
            await navigator.clipboard.writeText(s);
            return true;
          } catch (e) {}
        }
        // file:/// 環境でも確実にコピーできるフォールバック
        const ta = document.createElement("textarea");
        ta.value = s;
        ta.setAttribute("readonly", "");
        ta.style.position = "fixed";
        ta.style.left = "-9999px";
        document.body.appendChild(ta);
        ta.select();
        let ok = false;
        try {
          ok = document.execCommand("copy");
        } catch (e) {}
        document.body.removeChild(ta);
        return ok;
      }

      let toastTimer = null;
      function showToast(msg, options) {
        const toast = document.getElementById("toast");
        const msgEl = document.getElementById("toast-msg");
        const actEl = document.getElementById("toast-actions");
        msgEl.textContent = msg;
        actEl.innerHTML = "";
        if (options && options.markPostedId) {
          const id = options.markPostedId;
          const btnOk = document.createElement("button");
          btnOk.type = "button";
          btnOk.className = "toast-btn toast-btn-ok";
          btnOk.textContent = "この記事を投稿済みにする";
          btnOk.addEventListener("click", function () {
            state.posted[id] = new Date().toISOString();
            saveState();
            toast.classList.remove("show");
            render();
          });
          actEl.appendChild(btnOk);
        }
        const btnClose = document.createElement("button");
        btnClose.type = "button";
        btnClose.className = "toast-btn toast-btn-close";
        btnClose.textContent = "閉じる";
        btnClose.addEventListener("click", function () {
          toast.classList.remove("show");
        });
        actEl.appendChild(btnClose);
        toast.classList.add("show");
        if (toastTimer) clearTimeout(toastTimer);
        toastTimer = setTimeout(function () {
          toast.classList.remove("show");
        }, options && options.markPostedId ? 12000 : 3500);
      }

      function updateCounter(ta, counterEl) {
        const w = xWeightedLen(ta.value);
        const chars = Math.ceil(w / 2);
        const over = w > X_MAX_WEIGHT;
        ta.classList.toggle("is-over", over);
        counterEl.classList.toggle("is-over", over);
        if (over) {
          const overChars = Math.ceil((w - X_MAX_WEIGHT) / 2);
          counterEl.textContent = chars + " / 140文字（" + overChars + "文字オーバー）";
        } else {
          const left = Math.floor((X_MAX_WEIGHT - w) / 2);
          counterEl.textContent = chars + " / 140文字（残り " + left + "文字）";
        }
      }

      let filterStatus = "unposted";
      let filterSub = "all";
      let filterDevOnly = false;
      let sortBy = "rec";
      let searchQuery = "";
      let visibleLimit = PAGE_SIZE;
      const openedIds = new Set();

      function getFilteredItems() {
        const q = searchQuery.trim().toLowerCase();
        const numMatch = q.match(/^[#＃]?(\d{1,5})$/);
        const targetNum = numMatch ? parseInt(numMatch[1], 10) : null;

        const filtered = items.filter(function (it) {
          const isPosted = Boolean(state.posted[it.id]);
          if (filterStatus === "unposted" && isPosted) return false;
          if (filterStatus === "posted" && !isPosted) return false;
          if (filterSub !== "all" && it.sub !== filterSub) return false;
          if (filterDevOnly && (!it.devices || it.devices.length === 0)) return false;
          if (q) {
            if (targetNum !== null && it.num === targetNum) return true;
            const hay = [
              "#" + it.num,
              it.id,
              it.title,
              it.hook,
              (it.devices || []).map(function (d) { return d.name; }).join(" "),
              (it.consensus || []).join(" "),
            ].join(" ").toLowerCase();
            if (!hay.includes(q)) return false;
          }
          return true;
        });

        filtered.sort(function (a, b) {
          if (sortBy === "newest") return b.num - a.num;
          if (sortBy === "comments") return (b.comments - a.comments) || (b.num - a.num);
          return (b.rec_score - a.rec_score) || (b.num - a.num);
        });
        return filtered;
      }

      function updateStats() {
        let postedCount = 0;
        for (const it of items) {
          if (state.posted[it.id]) postedCount += 1;
        }
        const total = items.length;
        const unposted = total - postedCount;
        document.getElementById("stat-total").textContent = "全 " + total + " 件";
        document.getElementById("stat-unposted").textContent = "未投稿 " + unposted + " 件";
        document.getElementById("stat-posted").textContent = "投稿済み " + postedCount + " 件";
      }

      function buildCard(item) {
        const isPosted = Boolean(state.posted[item.id]);
        const draft = state.drafts[item.id] || {};
        const mainVal = typeof draft.main === "string" ? draft.main : item.main_post;
        const replyVal = typeof draft.reply === "string" ? draft.reply : item.reply_post;

        const card = document.createElement("article");
        card.className = "card" + (isPosted ? " is-posted" : "") + (openedIds.has(item.id) ? " just-opened" : "");

        // メタ行
        const meta = document.createElement("div");
        meta.className = "card-meta";

        const numEl = document.createElement("span");
        numEl.className = "num-badge";
        numEl.textContent = "#" + String(item.num).padStart(2, "0");
        meta.appendChild(numEl);

        const catEl = document.createElement("span");
        catEl.className = "cat-tag";
        catEl.textContent = item.cat;
        meta.appendChild(catEl);

        const infoEl = document.createElement("span");
        infoEl.textContent = (item.date ? item.date + " · " : "") + "コメント " + item.comments + "件";
        meta.appendChild(infoEl);

        const metaActions = document.createElement("div");
        metaActions.className = "meta-actions";

        const artLink = document.createElement("a");
        artLink.className = "ext-link";
        artLink.href = item.article_url;
        artLink.target = "_blank";
        artLink.rel = "noopener";
        artLink.textContent = "元記事を確認 ↗";
        metaActions.appendChild(artLink);

        const postedBtn = document.createElement("button");
        postedBtn.type = "button";
        postedBtn.className = "posted-toggle" + (isPosted ? " active" : "");
        postedBtn.textContent = isPosted ? "✓ 投稿済み" : "未投稿（クリックで済）";
        postedBtn.addEventListener("click", function () {
          if (state.posted[item.id]) {
            delete state.posted[item.id];
          } else {
            state.posted[item.id] = new Date().toISOString();
          }
          saveState();
          render();
        });
        metaActions.appendChild(postedBtn);
        meta.appendChild(metaActions);
        card.appendChild(meta);

        // タイトル
        const h2 = document.createElement("h2");
        h2.className = "card-title";
        h2.textContent = item.title;
        card.appendChild(h2);

        // デバイスチップ
        if (item.devices && item.devices.length > 0) {
          const devRow = document.createElement("div");
          devRow.className = "dev-row";
          for (const d of item.devices) {
            const chip = document.createElement("span");
            chip.className = "dev-chip" + (d.hub_slug ? " has-hub" : "");
            chip.textContent = d.hub_slug ? d.name + "（まとめあり " + d.hub_mentions + "件）" : d.name;
            devRow.appendChild(chip);
          }
          card.appendChild(devRow);
        }

        // 2カラム編集エリア
        const grid = document.createElement("div");
        grid.className = "editor-grid";

        // 左: 1ポスト目（URLなし）
        const box1 = document.createElement("div");
        box1.className = "editor-box";
        const head1 = document.createElement("div");
        head1.className = "editor-head";
        head1.innerHTML = '<span>1ポスト目（本編・URLなし）</span><span class="hint-label">おすすめ表示されやすい</span>';
        const ta1 = document.createElement("textarea");
        ta1.className = "post-ta";
        ta1.value = mainVal;
        const foot1 = document.createElement("div");
        foot1.className = "editor-foot";
        const cnt1 = document.createElement("span");
        cnt1.className = "char-count";
        const mini1 = document.createElement("div");
        mini1.className = "mini-btns";

        if (item.consensus && item.consensus.length > 0) {
          const btnFromPts = document.createElement("button");
          btnFromPts.type = "button";
          btnFromPts.className = "btn-mini";
          btnFromPts.textContent = "結論から下書き作成";
          btnFromPts.addEventListener("click", function () {
            ta1.value = composeFromConsensus(item);
            state.drafts[item.id] = { main: ta1.value, reply: ta2.value };
            saveState();
            updateCounter(ta1, cnt1);
          });
          mini1.appendChild(btnFromPts);
        }
        const btnReset1 = document.createElement("button");
        btnReset1.type = "button";
        btnReset1.className = "btn-mini";
        btnReset1.textContent = "元に戻す";
        btnReset1.addEventListener("click", function () {
          ta1.value = item.main_post;
          if (state.drafts[item.id]) {
            state.drafts[item.id].main = item.main_post;
            saveState();
          }
          updateCounter(ta1, cnt1);
        });
        mini1.appendChild(btnReset1);
        foot1.appendChild(cnt1);
        foot1.appendChild(mini1);
        box1.appendChild(head1);
        box1.appendChild(ta1);
        box1.appendChild(foot1);

        // 右: 2ポスト目（リプ欄・URL付き）
        const box2 = document.createElement("div");
        box2.className = "editor-box";
        const head2 = document.createElement("div");
        head2.className = "editor-head";
        head2.innerHTML = '<span>2ポスト目（リプ欄・URL）</span><span class="hint-label">自動でコピーされます</span>';
        const ta2 = document.createElement("textarea");
        ta2.className = "post-ta";
        ta2.value = replyVal;
        const foot2 = document.createElement("div");
        foot2.className = "editor-foot";
        const cnt2 = document.createElement("span");
        cnt2.className = "char-count";
        const btnReset2 = document.createElement("button");
        btnReset2.type = "button";
        btnReset2.className = "btn-mini";
        btnReset2.textContent = "元に戻す";
        btnReset2.addEventListener("click", function () {
          ta2.value = item.reply_post;
          if (state.drafts[item.id]) {
            state.drafts[item.id].reply = item.reply_post;
            saveState();
          }
          updateCounter(ta2, cnt2);
        });
        foot2.appendChild(cnt2);
        foot2.appendChild(btnReset2);
        box2.appendChild(head2);
        box2.appendChild(ta2);
        box2.appendChild(foot2);

        ta1.addEventListener("input", function () {
          state.drafts[item.id] = { main: ta1.value, reply: ta2.value };
          saveState();
          updateCounter(ta1, cnt1);
        });
        ta2.addEventListener("input", function () {
          state.drafts[item.id] = { main: ta1.value, reply: ta2.value };
          saveState();
          updateCounter(ta2, cnt2);
        });
        updateCounter(ta1, cnt1);
        updateCounter(ta2, cnt2);

        grid.appendChild(box1);
        grid.appendChild(box2);
        card.appendChild(grid);

        // 編集ヒント（海外勢の結論）
        if ((item.consensus && item.consensus.length > 0) || item.hook) {
          const det = document.createElement("details");
          det.className = "hint-details";
          const sum = document.createElement("summary");
          sum.textContent = "海外勢の結論・要点を見る（編集の参考に）";
          det.appendChild(sum);
          if (item.hook) {
            const p = document.createElement("p");
            p.style.margin = "6px 0 4px";
            p.textContent = item.hook;
            det.appendChild(p);
          }
          if (item.consensus && item.consensus.length > 0) {
            const ul = document.createElement("ul");
            for (const pt of item.consensus) {
              const li = document.createElement("li");
              li.textContent = pt;
              ul.appendChild(li);
            }
            det.appendChild(ul);
          }
          card.appendChild(det);
        }

        // アクションボタン行
        const bar = document.createElement("div");
        bar.className = "action-bar";

        const btnOpen = document.createElement("button");
        btnOpen.type = "button";
        btnOpen.className = "btn-x-primary";
        btnOpen.textContent = "リプをコピーしてXを開く ↗";
        btnOpen.addEventListener("click", async function () {
          const mainText = ta1.value.trim();
          const replyText = ta2.value.trim();
          if (!mainText) {
            showToast("1ポスト目の本文が空です。");
            ta1.focus();
            return;
          }
          if (xWeightedLen(mainText) > X_MAX_WEIGHT) {
            showToast("1ポスト目が140文字を超えています。少し削ってから押してください。");
            ta1.focus();
            return;
          }
          if (replyText) {
            await copyText(replyText);
          }
          const intentUrl = "https://x.com/intent/tweet?text=" + encodeURIComponent(mainText);
          window.open(intentUrl, "_blank", "noopener");
          openedIds.add(item.id);
          card.classList.add("just-opened");
          showToast(
            "リプ用URLをコピーしました！開いたX画面で右下「＋」→ Ctrl+V →「すべてポスト」",
            { markPostedId: isPosted ? null : item.id }
          );
        });
        bar.appendChild(btnOpen);

        const btnCopyReply = document.createElement("button");
        btnCopyReply.type = "button";
        btnCopyReply.className = "btn-secondary";
        btnCopyReply.textContent = "リプ文だけコピー";
        btnCopyReply.addEventListener("click", async function () {
          await copyText(ta2.value.trim());
          showToast("2ポスト目（リプ欄）をコピーしました。");
        });
        bar.appendChild(btnCopyReply);

        const btnCopyMain = document.createElement("button");
        btnCopyMain.type = "button";
        btnCopyMain.className = "btn-secondary";
        btnCopyMain.textContent = "1ポスト目だけコピー";
        btnCopyMain.addEventListener("click", async function () {
          await copyText(ta1.value.trim());
          showToast("1ポスト目（本編）をコピーしました。");
        });
        bar.appendChild(btnCopyMain);

        if (openedIds.has(item.id) && !isPosted) {
          const hint = document.createElement("span");
          hint.className = "opened-hint";
          hint.textContent = "Xを開きました（投稿後に右上の「未投稿」を押すと済になります）";
          bar.appendChild(hint);
        }

        card.appendChild(bar);
        return card;
      }

      function render() {
        updateStats();
        const filtered = getFilteredItems();
        const listEl = document.getElementById("card-list");
        const infoEl = document.getElementById("result-info");
        const moreWrap = document.getElementById("more-wrap");
        listEl.innerHTML = "";
        infoEl.textContent = filtered.length + " 件ヒット";

        if (filtered.length === 0) {
          const empty = document.createElement("div");
          empty.className = "empty-state";
          empty.textContent = "条件に合う記事がありません。絞り込みを解除して確認してください。";
          listEl.appendChild(empty);
          moreWrap.style.display = "none";
          return;
        }

        const slice = filtered.slice(0, visibleLimit);
        const frag = document.createDocumentFragment();
        for (const it of slice) {
          frag.appendChild(buildCard(it));
        }
        listEl.appendChild(frag);

        if (filtered.length > visibleLimit) {
          moreWrap.style.display = "block";
          document.getElementById("btn-more").textContent =
            "さらに表示（残り " + (filtered.length - visibleLimit) + " 件）";
        } else {
          moreWrap.style.display = "none";
        }
      }

      document.getElementById("q-input").addEventListener("input", function (e) {
        searchQuery = e.target.value;
        visibleLimit = PAGE_SIZE;
        render();
      });
      document.getElementById("sort-select").addEventListener("change", function (e) {
        sortBy = e.target.value;
        visibleLimit = PAGE_SIZE;
        render();
      });
      document.getElementById("dev-only").addEventListener("change", function (e) {
        filterDevOnly = e.target.checked;
        visibleLimit = PAGE_SIZE;
        render();
      });
      document.querySelectorAll("#status-tabs .seg-btn").forEach(function (btn) {
        btn.addEventListener("click", function () {
          document.querySelectorAll("#status-tabs .seg-btn").forEach(function (b) { b.classList.remove("active"); });
          btn.classList.add("active");
          filterStatus = btn.dataset.status;
          visibleLimit = PAGE_SIZE;
          render();
        });
      });
      document.querySelectorAll("#cat-tabs .seg-btn").forEach(function (btn) {
        btn.addEventListener("click", function () {
          document.querySelectorAll("#cat-tabs .seg-btn").forEach(function (b) { b.classList.remove("active"); });
          btn.classList.add("active");
          filterSub = btn.dataset.sub;
          visibleLimit = PAGE_SIZE;
          render();
        });
      });
      document.getElementById("btn-more").addEventListener("click", function () {
        visibleLimit += PAGE_SIZE;
        render();
      });

      render();
    })();
  </script>
</body>
</html>
"""
    poster_html = (
        poster_html
        .replace("__BUILT_AT__", html.escape(built_at_label))
        .replace("__POSTER_JSON__", safe_json)
    )
    out_path.write_text(poster_html, encoding="utf-8")
    return out_path


# ============================================================================
# 7. メイン実行フロー ＆ セルフチェック (--self-test)
# ============================================================================

def ensure_initial_files() -> None:
    """初回実行時に商品マスターCSVの雛形を作成する。"""
    DATA_DIR.mkdir(parents=True, exist_ok=True)
    if not PRODUCTS_FILE.exists():
        with PRODUCTS_FILE.open("w", encoding="utf-8-sig", newline="") as f:
            writer = csv.writer(f)
            writer.writerow(["name", "category", "amazon_url", "rakuten_url"])
            writer.writerow(["Razer Viper V3 Pro", "mouse", "", ""])
            writer.writerow(["Logicool G PRO X SUPERLIGHT 2", "mouse", "", ""])
            writer.writerow(["Artisan 零 Soft", "mousepad", "", ""])
            writer.writerow(["Wallhack SP-004", "mousepad", "", ""])


def upgrade_legacy_articles(articles: list[dict[str, Any]], site_base_url: str) -> int:
    """
    実コメントツリー (`comment_tree`) が未取得・未翻訳の記事を、
    Arctic Shift / Reddit API から実コメント階層ツリーを取得した上で
    水増し・創作ゼロの1対1翻訳にアップグレードする。
    ※既に8行以上の `short_script`（ショート動画台本）がある場合は既存の台本をそのまま保持する。
    """
    legacy_articles = [
        a for a in articles
        if (not a.get("comment_tree") or not a.get("op_post_ja"))
        and a.get("title_en")
    ]
    if not legacy_articles:
        return 0

    print(f"[INFO] 記事 {len(legacy_articles)} 件をReddit実コメントツリー仕様（水増しゼロ・1対1翻訳）にアップグレードします...")
    upgraded_count = 0
    for art in legacy_articles:
        try:
            pid = str(art.get("id") or "")
            sub = str(art.get("subreddit") or "")
            print(f"[INFO] 実コメントツリー取得＆翻訳中: [{pid}] {art.get('title_ja') or art['title_en'][:40]}...")

            # OPのユーザー名・フレアが未取得ならArctic Shiftから補完
            if not art.get("op_author") and pid:
                try:
                    p_url = f"https://arctic-shift.photon-reddit.com/api/posts/ids?ids={urllib.parse.quote(pid)}"
                    p_payload = http_get_json(p_url, headers={"User-Agent": REDDIT_USER_AGENT, "Accept": "application/json"})
                    p_rows = p_payload.get("data") if isinstance(p_payload, dict) else []
                    if isinstance(p_rows, list) and p_rows and isinstance(p_rows[0], dict):
                        p0 = p_rows[0]
                        art["op_author"] = str(p0.get("author") or "OriginalPoster").strip()
                        fl = str(p0.get("author_flair_text") or "").strip()
                        if not fl and isinstance(p0.get("author_flair_richtext"), list):
                            fl = "".join(
                                str(x.get("t") or "") for x in p0["author_flair_richtext"] if isinstance(x, dict)
                            ).strip()
                        art["op_flair"] = fl
                except Exception:
                    pass

            # 実コメントツリーを取得
            art["comment_tree"] = fetch_thread_comment_tree(sub, pid, max_comments=30)

            existing_short_script = art.get("short_script")
            summary = summarize_with_gemini(art)
            # 既に8行以上のショート動画台本が存在する場合は上書きせず保持する
            if isinstance(existing_short_script, list) and len(existing_short_script) >= 8:
                summary["short_script"] = existing_short_script
            art.update(summary)
            art_url = art.get("article_url") or f"{site_base_url}/articles/{art['id']}.html"
            art["article_url"] = art_url
            art["x_intent_url"] = build_x_intent_url(summary["x_main_post"], art_url)
            print(
                f"[OK] ツリー翻訳完了: {art['title_ja']} "
                f"(実コメント {len(art.get('comment_tree') or [])}件 / 解説 {len(art.get('detailed_analysis_ja', ''))}字)"
            )
            upgraded_count += 1
            save_articles(articles)
        except Exception as e:
            print(f"[WARN] 記事アップグレード失敗 ({art['id']}): {e}", file=sys.stderr)
    return upgraded_count


def refresh_article_urls(articles: list[dict[str, Any]], site_base_url: str) -> None:
    """SITE_BASE_URL に合わせて全記事の article_url と x_intent_url を最新化する。"""
    base = site_base_url.rstrip("/")
    for art in articles:
        aid = str(art.get("id") or "").strip()
        if not aid:
            continue
        new_url = f"{base}/articles/{aid}.html"
        art["article_url"] = new_url
        if art.get("x_main_post"):
            art["x_intent_url"] = build_x_intent_url(str(art["x_main_post"]), new_url)


def run_pipeline() -> None:
    """日次パイプライン: .env読込 → シート同期 → Reddit収集 → Gemini要約 → シート保存 → サイト生成 → X投稿"""
    load_dotenv()
    ensure_initial_files()
    master = load_product_master()
    articles = load_articles()
    site_base_url = (os.environ.get("SITE_BASE_URL") or "https://example.com").rstrip("/")
    refresh_article_urls(articles, site_base_url)
    articles = sync_with_google_sheets(articles)
    existing_ids = {str(a.get("id")) for a in articles}

    # 旧仕様ドラフトのアップグレードおよび新規スレッドの収集・要約（GEMINI_API_KEY がある時のみ実行）
    if os.environ.get("GEMINI_API_KEY"):
        upgrade_legacy_articles(articles, site_base_url)
        threads = fetch_reddit_threads(existing_ids, max_total=MAX_DRAFTS_PER_RUN)
        print(f"[INFO] 条件に合致した新規スレッド {len(threads)} 件をGeminiで要約します...")
        for th in threads:
            try:
                print(f"[INFO] 要約中: [r/{th['subreddit']}] {th['title_en'][:60]}...")
                summary = summarize_with_gemini(th)
                article_url = f"{site_base_url}/articles/{th['id']}.html"
                record = {
                    **th,
                    **summary,
                    "status": "draft",  # スプレッドシート上で人間が 'published' に変更すると公開される
                    "x_posted": False,
                    "article_url": article_url,
                    "x_intent_url": build_x_intent_url(summary["x_main_post"], article_url),
                    "created_at": dt.datetime.now(dt.timezone.utc).isoformat(),
                }
                articles.append(record)
                print(f"[OK] 生成完了: {summary['title_ja']}")
            except Exception as e:
                print(f"[WARN] スレッド要約失敗 ({th['id']}): {e}", file=sys.stderr)
    else:
        print("[WARN] GEMINI_API_KEY が未設定のため、新規スレッドの要約をスキップしました（.env を確認してください）。")

    # 再同期して保存
    articles = sync_with_google_sheets(articles)
    save_articles(articles)

    # 静的サイト ＆ ローカルX投稿ボード生成
    build_site(articles, out_dir=DIST_DIR, master=master)
    build_x_poster(articles, out_path=X_POSTER_FILE, master=master)
    print(f"[DONE] 記事データ ({ARTICLES_FILE}) と Webサイト ({DIST_DIR / 'index.html'}) を出力しました！")

    # 公開済み かつ X未投稿の記事があれば、X API設定時にツリー投稿を実行
    if publish_pending_to_x(articles):
        save_articles(articles)


def self_test() -> None:
    """APIキー無しで全ロジック（フィルタ・アフィリエイトURL生成・ランキング集計・HTML生成）を検証する。"""
    import tempfile

    # 1. スレッドフィルタおよび外部フォーラムRSSパーサのテスト
    assert not is_meaningful_thread({"stickied": True, "num_comments": 50, "is_self": True})
    assert not is_meaningful_thread({"num_comments": 5, "is_self": True, "selftext": "short"})
    assert not is_meaningful_thread({"num_comments": 20, "is_self": False, "selftext": ""})
    assert is_meaningful_thread({"num_comments": 25, "is_self": True, "selftext": "Detailed aim training discussion..."})

    assert _html_to_clean_forum_text("<blockquote>Quoted text</blockquote><p>Real answer here!<br>Line 2</p><p>Statistics: Posted by alice</p>") == "Real answer here!\nLine 2"
    assert _classify_forum_subreddit("Best Artisan Zero mousepad skates?", "Looking for PTFE skates", "MouseReview") == "MousepadReview"
    assert _classify_forum_subreddit("8000Hz polling mouse input lag", "Valorant sensitivity latency", "FPSAimTrainer") == "FPSAimTrainer"

    sample_ocn_html = (
        '<article data-author="Alice" data-content="post-101"><div class="bbWrapper">Try disabling sleep mode on your mouse!</div><div class="js-selectToQuoteEnd"></div></article>'
        '<article data-author="OpUser" data-content="post-102"><div class="bbWrapper"><blockquote>Old quote</blockquote>Thanks, that fixed the 4K stutter!</div><div class="js-selectToQuoteEnd"></div></article>'
    )
    ocn_nodes = _parse_overclock_net_posts(sample_ocn_html, "OpUser", "My mouse stutters at 4000Hz polling rate")
    assert len(ocn_nodes) == 2
    assert ocn_nodes[0]["author"] == "海外ユーザー1" and ocn_nodes[1]["author"] == "スレ主"
    assert "Old quote" not in ocn_nodes[1]["body_en"]

    sample_bb_xml = (
        '<?xml version="1.0" encoding="UTF-8"?>'
        '<feed xmlns="http://www.w3.org/2005/Atom">'
        '<entry><author><name>Helper1</name></author><id>https://forums.blurbusters.com/viewtopic.php?p=202#p202</id>'
        '<title>Input Lag • Re: Mouse latency test</title><content type="html">Check USB port isolation.&lt;p&gt;Statistics: Posted by Helper1&lt;/p&gt;</content></entry>'
        '<entry><author><name>Starter</name></author><id>https://forums.blurbusters.com/viewtopic.php?p=201#p201</id>'
        '<title>Input Lag • Mouse latency test</title><content type="html">Testing 8KHz mouse latency on CS2.</content></entry>'
        '</feed>'
    )
    bb_title, bb_op_auth, bb_op_body, bb_nodes = _parse_blurbusters_topic_feed(sample_bb_xml)
    assert bb_title == "Mouse latency test" and bb_op_auth == "Starter"
    assert "8KHz mouse latency" in bb_op_body and len(bb_nodes) == 1
    assert bb_nodes[0]["author"] == "海外ユーザー1" and "Statistics:" not in bb_nodes[0]["body_en"]

    # 2. アフィリエイトURL生成のテスト（Amazon直 / 楽天 / もしも）
    urls_direct = build_affiliate_urls(
        "Razer Viper V3 Pro",
        master={},
        env={"AMAZON_ASSOC_TAG": "mytag-22", "RAKUTEN_AFFILIATE_ID": "rk123"},
    )
    assert "tag=mytag-22" in urls_direct["amazon_url"]
    assert "Razer+Viper+V3+Pro" in urls_direct["amazon_url"]
    assert "hb.afl.rakuten.co.jp/hgc/rk123/" in urls_direct["rakuten_url"]

    urls_moshimo = build_affiliate_urls(
        "Artisan 零 Soft",
        master={},
        env={"MOSHIMO_AMAZON_AID": "999111", "MOSHIMO_RAKUTEN_AID": "888222"},
    )
    assert "a_id=999111" in urls_moshimo["amazon_url"]
    assert "a_id=888222" in urls_moshimo["rakuten_url"]

    # 3. ランキング集計＆静的サイト出力のテスト
    sample_articles = [
        {
            "id": "demo1",
            "subreddit": "FPSAimTrainer",
            "title_en": "Tension management changed my tracking forever",
            "title_ja": "【海外エイム理論】「脱力（テンション管理）」を意識したらトラッキング精度が劇的に上がった話",
            "hook_ja": "マウスを強く握りしめるのをやめるだけで、マイクロフリックと滑らかな追いエイムが別次元になります。",
            "consensus_points": [
                "指先と手首の力みを30%以下に抑えるのがVoltaic上位勢の共通認識",
                "力みやすい人は軽量マウス＋コントロール系またはガラスパッド＋汎用丸型ソールで初動摩擦を減らすと改善しやすい",
            ],
            "detailed_analysis_ja": "r/FPSAimTrainerで50件以上のコメントが集まった議論。多くのプレイヤーがターゲット切り返し時に無意識にマウスを強く握り込んでしまい、初動の引っかかりを生んでいると指摘されています。",
            "dialogue": [
                {"speaker": "スレ主", "text": "KovaaK'sで手首の力を抜くようにしたらスコアが一気に伸びたんだが"},
                {"speaker": "海外エイム猛者A", "text": "テンション管理こそエイム練習の本質。あとマウスソールをJadeに変えると初動の力みが消えるぞ"},
            ],
            "devices": [
                {
                    "name": "Razer Viper V3 Pro",
                    "category": "mouse",
                    "sentiment": "positive",
                    "comment_ja": "54gの軽量バランスで脱力したつまみ・つかみ持ちに最適と絶賛",
                },
                {
                    "name": "X-raypad Jade Skates",
                    "category": "skates",
                    "sentiment": "positive",
                    "comment_ja": "初動の引っかかり（静摩擦）が激減する定番の汎用丸型PTFEソール",
                },
            ],
            "x_main_post": "海外r/FPSAimTrainerで話題の「脱力（テンション管理）」まとめ🎯\n・指先の力みを抜くだけで追いエイムが激変\n・初動で力む人は軽量マウス＋丸型ソールで静摩擦を減らすのが正解",
            "x_reply_post": "スレッド内の50人の議論まとめ＆絶賛されていたマウス・ソール一覧はこちら👇\n{{ARTICLE_URL}}",
            "short_script": [
                {"speaker": "zundamon", "text": "エイムがガクつく人は、マウスを強く握りすぎなのだ！", "caption": "エイム悪化の真犯人＝力み"},
                {"speaker": "aoyama", "text": "海外のエイム猛者50人の結論を見てみよう。", "caption": "海外Reddit 50人の結論"},
            ],
            "status": "published",
            "permalink": "https://www.reddit.com/r/FPSAimTrainer/comments/demo1/",
            "created_at": "2026-10-20T00:00:00Z",
        }
    ]

    with tempfile.TemporaryDirectory() as tmp:
        tmp_path = Path(tmp)
        build_site(
            sample_articles,
            out_dir=tmp_path,
            env={"AMAZON_ASSOC_TAG": "test-22", "SITE_BASE_URL": "https://aimswamp.com"},
        )
        index_content = (tmp_path / "index.html").read_text(encoding="utf-8")
        archive_content = (tmp_path / "archive.html").read_text(encoding="utf-8")
        article_content = (tmp_path / "articles" / "demo1.html").read_text(encoding="utf-8")
        sitemap_content = (tmp_path / "sitemap.xml").read_text(encoding="utf-8")
        sitemap_txt_content = (tmp_path / "sitemap.txt").read_text(encoding="utf-8")
        feed_content = (tmp_path / "feed.xml").read_text(encoding="utf-8")
        robots_content = (tmp_path / "robots.txt").read_text(encoding="utf-8")
        style_css_content = (tmp_path / "style.css").read_text(encoding="utf-8")
        search_idx_data = json.loads((tmp_path / "search-index.json").read_text(encoding="utf-8"))
        devices_idx_content = (tmp_path / "devices" / "index.html").read_text(encoding="utf-8")
        assert "Razer Viper V3 Pro" in index_content
        assert 'href="archive.html"' in index_content
        assert 'href="devices/index.html"' in index_content
        assert 'href="style.css?v=' in index_content
        assert "display=optional" in index_content
        assert "display=swap" not in index_content
        assert "BIZ+UDPGothic" not in index_content
        assert "<style>" not in index_content
        assert "data-search=" not in index_content
        assert 'rel="canonical" href="https://aimswamp.com/"' in index_content
        assert "application/ld+json" in index_content
        assert ":root {" in style_css_content
        assert len(search_idx_data) == 1 and search_idx_data[0]["id"] == "demo1"
        assert "#01" in search_idx_data[0]["q"]
        assert "parseInt(numMatch[1]" in index_content
        assert "全スレッド索引" in archive_content
        assert 'href="style.css?v=' in archive_content
        assert 'href="articles/demo1.html"' in archive_content
        assert 'rel="canonical" href="https://aimswamp.com/archive.html"' in archive_content
        assert "デバイス別・海外評判まとめ一覧" in devices_idx_content
        assert "tag=test-22" in article_content
        assert 'href="../archive.html"' in article_content
        assert 'href="../style.css?v=' in article_content
        assert "<style>" not in article_content
        assert "<title>【海外エイム理論】「脱力（テンション管理）」を意識したらトラッキング精度が劇的に上がった話 | エイム沼の海外ログ</title>" in article_content
        assert 'rel="canonical" href="https://aimswamp.com/articles/demo1.html"' in article_content
        assert "DiscussionForumPosting" in article_content
        m_ld = re.search(r'<script type="application/ld\+json">(.*?)</script>', article_content, re.S)
        assert m_ld is not None
        ld_items = json.loads(m_ld.group(1).replace("<\\/", "</"))
        dfp_ld = next(x for x in ld_items if x.get("@type") == "DiscussionForumPosting")
        assert isinstance(dfp_ld.get("text"), str) and len(dfp_ld["text"]) > 10
        assert dfp_ld.get("author", {}).get("url") == "https://aimswamp.com/"
        assert dfp_ld.get("datePublished") == "2026-10-20T00:00:00Z"
        assert isinstance(dfp_ld.get("comment"), list) and len(dfp_ld["comment"]) >= 1
        assert dfp_ld["comment"][0].get("@type") == "Comment"
        assert dfp_ld["comment"][0].get("text")
        assert dfp_ld["comment"][0].get("author", {}).get("url") == "https://aimswamp.com/articles/demo1.html"
        assert dfp_ld["comment"][0].get("datePublished") == "2026-10-20T00:00:00Z"
        if OGP_ASSETS_DIR.exists():
            assert dfp_ld.get("image") == "https://aimswamp.com/ogp/ogp-aim.png"
        assert "<loc>https://aimswamp.com/archive.html</loc>" in sitemap_content
        assert "<loc>https://aimswamp.com/devices/</loc>" in sitemap_content
        assert "<loc>https://aimswamp.com/articles/demo1.html</loc>" in sitemap_content
        assert "https://aimswamp.com/archive.html" in sitemap_txt_content
        assert "https://aimswamp.com/devices/" in sitemap_txt_content
        assert "Sitemap: https://aimswamp.com/sitemap.xml" in robots_content
        assert "Sitemap: https://aimswamp.com/feed.xml" in robots_content
        assert 'type="application/atom+xml"' in index_content
        assert 'type="application/atom+xml"' in archive_content
        assert 'type="application/atom+xml"' in article_content
        assert 'type="application/atom+xml"' in devices_idx_content
        import xml.etree.ElementTree as ET
        feed_root = ET.fromstring(feed_content)
        assert feed_root.tag == "{http://www.w3.org/2005/Atom}feed"
        assert "https://aimswamp.com/articles/demo1.html" in feed_content
        poster_out = build_x_poster(
            sample_articles,
            out_path=tmp_path / "x_poster.html",
            env={"SITE_BASE_URL": "https://aimswamp.com"},
        )
        poster_html = poster_out.read_text(encoding="utf-8")
        assert 'id="poster-data"' in poster_html
        assert '"id": "demo1"' in poster_html
        assert "リプをコピーしてXを開く" in poster_html
        assert 'lines.join("\\n")' in poster_html
        assert "https://aimswamp.com/articles/demo1.html" in poster_html
        if OGP_ASSETS_DIR.exists():
            assert (tmp_path / "ogp" / "ogp-site.png").exists()
            assert '<meta name="twitter:card" content="summary_large_image">' in index_content
            assert 'https://aimswamp.com/ogp/ogp-site.png' in index_content
            assert 'https://aimswamp.com/ogp/ogp-site.png' in archive_content
            assert 'https://aimswamp.com/ogp/ogp-aim.png' in article_content
            assert 'https://aimswamp.com/ogp/ogp-devices.png' in devices_idx_content

    # 3c. X投稿140字（280ウェイト）自動収めテスト
    assert _x_weighted_len("abc https://aimswamp.com/articles/demo1.html") == 4 + 23
    long_x_body = (
        "【海外Redditの議論】テスト用の非常に長いX投稿本文です！\n"
        "・1つ目の重要ポイントはとても分かりやすい結論です\n"
        "・2つ目のポイントでは具体的なマウスやソールの比較が語られています\n"
        "・3つ目のポイントまで全部入れると確実に140文字制限を大きくオーバーしてしまいます"
    )
    intent_u = build_x_intent_url(long_x_body, "https://aimswamp.com/articles/demo1.html")
    assert intent_u.startswith("https://x.com/intent/tweet?text=")
    decoded_q = urllib.parse.unquote(intent_u.split("text=", 1)[1])
    assert _x_weighted_len(decoded_q) <= 280
    assert "https://aimswamp.com/articles/demo1.html" in decoded_q
    short_x_body = "短い結論テストです。"
    short_intent_u = build_x_intent_url(short_x_body, "https://aimswamp.com/articles/demo1.html")
    short_decoded = urllib.parse.unquote(short_intent_u.split("text=", 1)[1])
    assert short_x_body in short_decoded and _x_weighted_len(short_decoded) <= 280
    reply_no_hub = build_x_reply_text(sample_articles[0], "https://aimswamp.com")
    assert "https://aimswamp.com/articles/demo1.html" in reply_no_hub
    assert _x_weighted_len(reply_no_hub) <= 280
    reply_with_hub = build_x_reply_text(
        sample_articles[0],
        "https://aimswamp.com",
        device_hub_by_key={
            _canonical_device_key("Razer Viper V3 Pro"): {
                "name": "Razer Viper V3 Pro",
                "slug": "razer-viper-v3-pro",
                "mentions": 12,
            }
        },
    )
    assert "https://aimswamp.com/devices/razer-viper-v3-pro.html" in reply_with_hub
    assert _x_weighted_len(reply_with_hub) <= 280

    # 3b. トップページ10件SSR上限 ＆ デバイス別ハブ統合テスト（12件）
    multi_articles: list[dict[str, Any]] = []
    for i in range(12):
        op1_name = "Endgame Gear OP1 8k" if i % 2 == 0 else "Endgame Gear OP1 8K"
        devs = [{"name": op1_name, "category": "mouse", "sentiment": "positive" if i < 3 else "neutral", "comment_ja": f"テスト評価{i}"}]
        if i < 4:
            devs.append({"name": "ARTISAN 零", "category": "mousepad", "sentiment": "positive", "comment_ja": f"零レビュー{i}"})
        multi_articles.append({
            "id": f"m{i:02d}",
            "subreddit": "MouseReview",
            "title_en": f"Test thread {i}",
            "title_ja": f"テストスレッド{i}",
            "hook_ja": f"フック{i}",
            "consensus_points": [f"要点{i}"],
            "detailed_analysis_ja": f"詳細{i}",
            "comment_tree": [{"id": f"c{i}", "parent_id": None, "depth": 0, "author": "u1", "is_op": False, "score": 3, "body_ja": f"コメント{i}"}],
            "devices": devs,
            "status": "published",
            "permalink": f"https://www.reddit.com/r/MouseReview/comments/m{i:02d}/",
            "created_at": f"2026-11-{10 + i:02d}T00:00:00Z",
        })
    with tempfile.TemporaryDirectory() as tmp2:
        tmp2_path = Path(tmp2)
        build_site(
            multi_articles,
            out_dir=tmp2_path,
            env={"AMAZON_ASSOC_TAG": "test-22", "SITE_BASE_URL": "https://aimswamp.com"},
        )
        m_index = (tmp2_path / "index.html").read_text(encoding="utf-8")
        m_list_part = m_index.split('id="article-list"')[1].split('id="pagination-bar"')[0]
        assert m_list_part.count('class="thread-index-row"') == 10
        m_search = json.loads((tmp2_path / "search-index.json").read_text(encoding="utf-8"))
        assert len(m_search) == 12
        assert (tmp2_path / "devices" / "endgame-gear-op1-8k.html").exists()
        assert (tmp2_path / "devices" / "artisan-zero.html").exists()
        op1_html = (tmp2_path / "devices" / "endgame-gear-op1-8k.html").read_text(encoding="utf-8")
        assert "12件" in op1_html
        assert 'href="../style.css?v=' in op1_html
        m_sitemap = (tmp2_path / "sitemap.xml").read_text(encoding="utf-8")
        assert "<loc>https://aimswamp.com/devices/endgame-gear-op1-8k.html</loc>" in m_sitemap
        assert "<loc>https://aimswamp.com/devices/artisan-zero.html</loc>" in m_sitemap
        m_feed = (tmp2_path / "feed.xml").read_text(encoding="utf-8")
        assert "https://aimswamp.com/devices/endgame-gear-op1-8k.html" in m_feed
        assert "https://aimswamp.com/devices/artisan-zero.html" in m_feed

    # 4. 表記統一辞書 (data/glossary.csv) のテスト（URL保護・英語原文保護含む）
    if GLOSSARY_FILE.exists():
        sample_dirty = {
            "id": "gloss1",
            "title_en": "Artisan Key-83 vs Type-99 static clicking on Valorant",
            "title_ja": "ArtisanのKey 83とType-99で静的クリック（スタティック・クリック）や掴み持ちを比較",
            "hook_ja": "ローシノ勢がリアクティブトラッキングやスムーズネスを検証。詳細: https://example.com/Artisan_Key-83_static",
            "op_post_ja": "ターゲットスイッチングとコントロールトラッキングと被せ持ちの練習中。",
            "comment_tree": [
                {
                    "id": "c1",
                    "body_en": "Logitech and Vaxee on Key 83 static",
                    "body_ja": "LogitechとVaxeeとZowieとWLMOUSEをヴァロラントで使用。超ハイセンス注意。",
                }
            ],
            "devices": [{"name": "Artisan Key 83 Soft", "comment_ja": "Type99より速い"}],
        }
        cleaned = clean_article_terminology(sample_dirty)
        assert cleaned["title_en"] == "Artisan Key-83 vs Type-99 static clicking on Valorant"
        assert cleaned["comment_tree"][0]["body_en"] == "Logitech and Vaxee on Key 83 static"
        assert "ARTISAN" in cleaned["title_ja"] and "キ83" in cleaned["title_ja"] and "99式" in cleaned["title_ja"]
        assert "Static Clicking" in cleaned["title_ja"] and "Static Clicking（Static Clicking）" not in cleaned["title_ja"]
        assert "つかみ持ち" in cleaned["title_ja"]
        assert "ローセンシ" in cleaned["hook_ja"] and "Reactive Tracking" in cleaned["hook_ja"] and "Smoothness" in cleaned["hook_ja"]
        assert "https://example.com/Artisan_Key-83_static" in cleaned["hook_ja"]
        assert "Target Switching" in cleaned["op_post_ja"] and "Control Tracking" in cleaned["op_post_ja"] and "かぶせ持ち" in cleaned["op_post_ja"]
        c_ja = cleaned["comment_tree"][0]["body_ja"]
        assert all(w in c_ja for w in ("Logicool", "VAXEE", "ZOWIE", "WLmouse", "VALORANT", "ハイセンシ"))
        assert cleaned["devices"][0]["name"] == "ARTISAN キ83 Soft"
        assert "99式" in cleaned["devices"][0]["comment_ja"]
        assert "表記統一ガイドライン" in build_glossary_prompt_section()

        # 冪等性チェック（複数回連続適用しても「99式式」のように増殖しないこと）
        assert normalize_product_name_jp("ARTISAN Type-99") == "ARTISAN 99式"
        assert normalize_product_name_jp("ARTISAN 99式") == "ARTISAN 99式"
        assert normalize_product_name_jp("ARTISAN 99式式式") == "ARTISAN 99式"
        assert normalize_product_name_jp(normalize_product_name_jp("ARTISAN 99式 Soft")) == "ARTISAN 99式 Soft"
        cleaned2 = clean_article_terminology(json.loads(json.dumps(cleaned)))
        assert cleaned2 == cleaned

        # 持ち方の括弧書き削除・クラウ誤訳修正・クラウド保護テスト
        assert clean_ja_terminology("つかみ持ち（クラウグリップ）でクラウド保存") == "つかみ持ちでクラウド保存"
        assert clean_ja_terminology("かぶせ持ち（パームグリップ）とつまみ持ち（Fingertip Grip）") == "かぶせ持ちとつまみ持ち"
        assert clean_ja_terminology("ピンガー・クロウグリッドとリラックスクラウグリップ") == "ピンサークローとリラックスクロー"
        assert _truncate_cleanly("First sentence. Second sentence is very long.", 20) == "First sentence."

        # Overclock.net / OCN / Blur Busters 非露出テスト（通常URLは保護）
        forum_clean = clean_ja_terminology(
            "Overclock.net（OCN）の住人やBlur Busters Forumsでの議論。元OCN勢と http://www.overclock.net/t/12345 や https://example.com/ok を参照。"
        )
        assert not re.search(r"overclock\.net|\bOCN\b|blur\s*busters?", forum_clean, re.IGNORECASE), forum_clean
        assert "https://example.com/ok" in forum_clean
        assert clean_ja_terminology(forum_clean) == forum_clean

    print("SELF_TEST_OK")


if __name__ == "__main__":
    if "--self-test" in sys.argv:
        self_test()
    elif "--build-only" in sys.argv:
        load_dotenv()
        ensure_initial_files()
        master = load_product_master()
        articles = load_articles()
        build_site(articles, out_dir=DIST_DIR, master=master)
        build_x_poster(articles, out_path=X_POSTER_FILE, master=master)
        print(f"[DONE] サイト＆X投稿ボードの再生成が完了しました！ ({DIST_DIR / 'index.html'}, {X_POSTER_FILE})")
    elif "--x-poster" in sys.argv:
        load_dotenv()
        ensure_initial_files()
        master = load_product_master()
        articles = load_articles()
        out = build_x_poster(articles, out_path=X_POSTER_FILE, master=master)
        print(f"[DONE] ローカルX投稿ボードを生成しました！ ({out.resolve()})")
    elif "--sync-only" in sys.argv:
        load_dotenv()
        ensure_initial_files()
        master = load_product_master()
        articles = load_articles()
        site_base_url = (os.environ.get("SITE_BASE_URL") or "https://example.com").rstrip("/")
        refresh_article_urls(articles, site_base_url)
        articles = sync_with_google_sheets(articles)
        save_articles(articles)
        build_site(articles, out_dir=DIST_DIR, master=master)
        build_x_poster(articles, out_path=X_POSTER_FILE, master=master)
        if publish_pending_to_x(articles):
            save_articles(articles)
        print(f"[DONE] スプレッドシート同期＆サイト再生成が完了しました！ ({DIST_DIR / 'index.html'})")
    elif "--upgrade-drafts" in sys.argv:
        load_dotenv()
        master = load_product_master()
        articles = load_articles()
        site_base_url = (os.environ.get("SITE_BASE_URL") or "https://example.com").rstrip("/")
        if upgrade_legacy_articles(articles, site_base_url) > 0:
            articles = sync_with_google_sheets(articles)
            save_articles(articles)
            build_site(articles, out_dir=DIST_DIR, master=master)
            build_x_poster(articles, out_path=X_POSTER_FILE, master=master)
            print("[DONE] 旧記事のアップグレードとサイト再生成が完了しました！")
        else:
            print("[INFO] アップグレード対象の旧記事はありませんでした。")
    else:
        run_pipeline()
