#!/usr/bin/env python3
"""
横動画（16:9・1920x1080・約2.5〜4分）自動ダイジェスト合成＆YouTube投稿スクリプト
- YouTube Shorts から「関連動画」で1タップ誘導し、横動画の概要欄にあるクリック可能URLから
  『エイム沼の海外ログ』のデバイス別海外評価まとめページ／各スレッド全訳／Amazon・楽天へ送客する。
- 2つのモードに対応:
  1) --mode device (既定): まだ横動画化していない最上位人気デバイスの「海外評価・弱点・相性まとめ」を自動生成
     （--device "Wallhack SP-004" で特定機種の指名も可能）
  2) --mode weekly: 直近公開記事のハイスコア5本（デバイス3＋エイム2）を束ねた「週間注目議論TOP5まとめ」を自動生成
- 追加APIコスト0円（既存の data/articles.json ＋ ローカル VOICEVOX ＋ assets/bg の16:9映像を再利用）
"""

from __future__ import annotations

import datetime as dt
import json
import os
import random
import re
import subprocess
import sys
import tempfile
import urllib.error
import urllib.request
import wave
from pathlib import Path
from typing import Any

import make_short as ms
import pipeline as pl

DIGEST_OUT_DIR = Path("dist/digests")
DIGEST_HISTORY_FILE = Path("data/digests_history.json")
# 横動画は少し落ち着いた聴きやすいテンポ（Shortsの1.24倍よりややゆったりの1.16倍）
DIGEST_VOICE_SPEED = 1.16
DIGEST_POST_PHONEME = 0.12


def load_digest_history(path: Path = DIGEST_HISTORY_FILE) -> dict[str, dict[str, Any]]:
    """横動画の生成・投稿履歴を読み込む。"""
    if not path.exists():
        return {}
    try:
        data = json.loads(path.read_text(encoding="utf-8"))
        if isinstance(data, dict):
            return data
    except Exception:
        pass
    return {}


def save_digest_history(history: dict[str, dict[str, Any]], path: Path = DIGEST_HISTORY_FILE) -> None:
    """横動画の生成・投稿履歴を保存する。"""
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(json.dumps(history, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")


def _short_sentence(text: str, max_len: int = 92) -> str:
    """読み上げ・表示用に文章を句点（。！？）で完結する自然な区切りに整える。"""
    s = re.sub(r"\s+", " ", pl._strip_markdown_plain(text or "")).strip()
    if len(s) <= max_len:
        return s
    # まず句点・感嘆符・疑問符で完結する位置を優先
    for sep in ("。", "！", "？"):
        idx = s.rfind(sep, 0, max_len)
        if idx >= max_len // 3:
            return s[: idx + 1]
    # 句点が無ければ最初の句点まで（多少超えても自然な1文で言い切る）
    m = re.search(r"[。！？]", s)
    if m and m.end() <= max_len + 28:
        return s[: m.end()]
    return s[: max_len - 1].rstrip("、,") + "…"


def _format_chapter_ts(seconds: float) -> str:
    """YouTubeチャプター用の `M:SS` 文字列へ変換する。"""
    sec_i = max(0, int(seconds))
    m, s = divmod(sec_i, 60)
    return f"{m}:{s:02d}"


def build_device_digest_plan(
    hub: dict[str, Any],
    site_base_url: str,
) -> dict[str, Any]:
    """
    人気デバイスの集約データ (`hub`) から、16:9解説動画用の台本・チャプター・情報カード・メタデータを組み立てる。
    """
    name = str(hub["name"])
    slug = str(hub["slug"])
    cat_label = pl.CATEGORY_LABELS.get(str(hub.get("category") or "other"), "ゲーミングデバイス")
    mentions = int(hub["mentions"])
    pos = int(hub["positive"])
    neu = int(hub["neutral"])
    neg = int(hub["negative"])
    total_s = max(1, pos + neu + neg)
    pos_pct = round(pos * 100.0 / total_s)
    entries: list[dict[str, Any]] = list(hub.get("entries") or [])
    co_list: list[dict[str, Any]] = list(hub.get("co_occurring") or [])

    # 対象デバイス名がタイトルに含まれるスレッドやコメント数の多い充実スレッドを優先選出する
    name_tokens = [tok.lower() for tok in re.split(r"[\s\-()/]+", name) if len(tok) >= 2]
    def _entry_relevance(e: dict[str, Any]) -> tuple[int, int, int]:
        t_low = str(e.get("title_ja") or "").lower()
        title_hit = 1 if any(tok in t_low for tok in name_tokens) else 0
        c_len = len(str(e.get("comment_ja") or ""))
        c_cnt = int(e.get("comment_count") or 0)
        return (title_hit, c_cnt, c_len)

    pos_entries = [e for e in entries if e.get("sentiment") == "positive" and e.get("comment_ja")]
    pos_entries.sort(key=_entry_relevance, reverse=True)
    neg_or_neu = [e for e in entries if e.get("sentiment") in ("negative", "neutral") and e.get("comment_ja")]
    # 要注意（negative）を優先しつつ、対象デバイスが主役のスレッドを上位に並べる
    neg_or_neu.sort(key=lambda e: (1 if e.get("sentiment") == "negative" else 0, *_entry_relevance(e)), reverse=True)

    digest_id = f"device_{slug}"
    device_url = f"{site_base_url}/devices/{slug}.html"

    lines: list[dict[str, Any]] = []
    referenced_articles: list[dict[str, str]] = []
    seen_aids: set[str] = set()

    def _track_art(ent: dict[str, Any]) -> None:
        aid = str(ent.get("article_id") or "")
        if aid and aid not in seen_aids:
            seen_aids.add(aid)
            referenced_articles.append({
                "id": aid,
                "title_ja": str(ent.get("title_ja") or ""),
                "url": f"{site_base_url}/articles/{aid}.html",
            })

    # --- Chapter 1: イントロ＆総合評価 ---
    intro_card = {
        "badge": "海外Reddit 総合集計",
        "accent": "gold",
        "heading": name,
        "bullets": [
            f"集計スレッド数：全 {mentions} 件",
            f"高評価：{pos} 件（{pos_pct}%）",
            f"賛否両論：{neu} 件 ／ 要注意：{neg} 件",
            f"カテゴリ：{cat_label}",
        ],
    }
    lines.extend([
        {
            "speaker": "zundamon",
            "text": f"今日は海外のFPS界隈で超話題の{name}について、{mentions}件のスレッドからガチ評価を集計したのだ！",
            "chapter": "イントロ＆海外総合評価",
            "card": intro_card,
            "se": "hook",
        },
        {
            "speaker": "tsumugi",
            "text": f"国内の案件レビューじゃ分からない本音が全部出てるよ！集計結果は高評価が{pos}件で全体の{pos_pct}パーセント、賛否両論が{neu}件、要注意が{neg}件だったよ。",
            "chapter": "イントロ＆海外総合評価",
            "card": intro_card,
        },
        {
            "speaker": "zundamon",
            "text": "まずは海外勢が絶賛している高評価ポイントから順番に見ていくのだ！",
            "chapter": "イントロ＆海外総合評価",
            "card": intro_card,
        },
    ])

    # --- Chapter 2: 高評価ポイント ---
    if pos_entries:
        for idx, ent in enumerate(pos_entries[:4], start=1):
            _track_art(ent)
            comment_s = _short_sentence(str(ent["comment_ja"]), max_len=92)
            title_s = _short_sentence(str(ent.get("title_ja") or ""), max_len=36)
            card = {
                "badge": f"高評価ポイント #{idx}",
                "accent": "green",
                "heading": title_s,
                "bullets": [
                    comment_s,
                    f"コメント数：{int(ent.get('comment_count') or 0)}件の議論より",
                ],
            }
            if idx == 1:
                lines.append({
                    "speaker": "tsumugi",
                    "text": f"1つ目の高評価ポイントだよ！海外スレッドでは、{comment_s}",
                    "chapter": "海外勢の高評価ポイント",
                    "card": card,
                    "se": "point",
                })
                lines.append({
                    "speaker": "zundamon",
                    "text": "なるほど、実際に使い込んでいる猛者たちのリアルな評価なのだ！",
                    "chapter": "海外勢の高評価ポイント",
                    "card": card,
                })
            elif idx == 2:
                lines.append({
                    "speaker": "zundamon",
                    "text": f"2つ目の意見も熱いのだ！別のスレッドでは、{comment_s}",
                    "chapter": "海外勢の高評価ポイント",
                    "card": card,
                    "se": "point",
                })
                lines.append({
                    "speaker": "tsumugi",
                    "text": "複数のスレッドで同じ強みが挙げられてるから、信頼度が高いんだよね！",
                    "chapter": "海外勢の高評価ポイント",
                    "card": card,
                })
            else:
                sp = "tsumugi" if idx % 2 == 1 else "zundamon"
                lead = f"{idx}つ目の高評価だよ！" if sp == "tsumugi" else f"{idx}つ目の高評価なのだ！"
                lines.append({
                    "speaker": sp,
                    "text": f"{lead}{comment_s}",
                    "chapter": "海外勢の高評価ポイント",
                    "card": card,
                    "se": "point" if idx == 3 else "",
                })

    # --- Chapter 3: 購入前の注意点・弱点（海外の本音） ---
    if neg_or_neu:
        lines.append({
            "speaker": "zundamon",
            "text": f"でも良いことばかりじゃないのだ。買う前に絶対知っておくべき{name}の弱点や賛否もチェックするのだ！",
            "chapter": "購入前の注意点・弱点",
            "card": {
                "badge": "購入前に要チェック",
                "accent": "red",
                "heading": f"{name} の弱点・賛否両論",
                "bullets": [
                    f"賛否両論 {neu}件 ／ 要注意 {neg}件から厳選",
                    "海外勢のリアルな不満点と向き・不向き",
                ],
            },
            "se": "point",
        })
        for idx, ent in enumerate(neg_or_neu[:3], start=1):
            _track_art(ent)
            comment_s = _short_sentence(str(ent["comment_ja"]), max_len=92)
            title_s = _short_sentence(str(ent.get("title_ja") or ""), max_len=36)
            is_neg = ent.get("sentiment") == "negative"
            card = {
                "badge": "要注意・弱点" if is_neg else "賛否・好みによる点",
                "accent": "red" if is_neg else "gold",
                "heading": title_s,
                "bullets": [
                    comment_s,
                    "自分の持ち方・プレイスタイルに合うか要確認",
                ],
            }
            sp = "tsumugi" if idx % 2 == 1 else "zundamon"
            prefix = "注意点その" if sp == "tsumugi" else "もう1つの注意点なのだ。"
            if sp == "tsumugi":
                spoken = f"{prefix}{idx}だよ。{comment_s}"
            else:
                spoken = f"{prefix}{comment_s}"
            lines.append({
                "speaker": sp,
                "text": spoken,
                "chapter": "購入前の注意点・弱点",
                "card": card,
                "se": "point" if idx == 1 else "",
            })

    # --- Chapter 4: よく比較・併用される相性デバイス ---
    if co_list:
        co_top = co_list[:4]
        co_bullets = [
            f"・{c['name']}（{pl.CATEGORY_LABELS.get(c['category'], '機材')} / 同時言及 {c['count']}件）"
            for c in co_top
        ]
        co_names_spoken = "、".join(c["name"] for c in co_top[:3])
        co_card = {
            "badge": "よく比較・併用される機材",
            "accent": "cyan",
            "heading": f"{name} と一緒に語られる定番",
            "bullets": co_bullets,
        }
        lines.extend([
            {
                "speaker": "zundamon",
                "text": f"ちなみに海外スレッドで{name}とよく比較されたり、一緒に組み合わせたりされている機材も集計したのだ！",
                "chapter": "よく比較・併用される機材",
                "card": co_card,
                "se": "point",
            },
            {
                "speaker": "tsumugi",
                "text": f"特に多かったのが{co_names_spoken}だよ！乗り換え候補や相性のいいソール選びの参考にしてみてね。",
                "chapter": "よく比較・併用される機材",
                "card": co_card,
            },
        ])

    # --- Chapter 5: まとめ＆概要欄1タップ誘導 ---
    cta_card = {
        "badge": "概要欄のリンクから1タップ！",
        "accent": "gold",
        "heading": "『エイム沼の海外ログ』",
        "bullets": [
            f"{name} の全{mentions}スレッド翻訳アーカイブ公開中",
            "高評価・弱点ごとの絞り込み＆比較機一覧",
            "Amazon・楽天の最新価格チェックリンク付き",
        ],
    }
    lines.extend([
        {
            "speaker": "zundamon",
            "text": f"今回紹介しきれなかった全{mentions}スレッドの全文翻訳や、評価別の絞り込み一覧は『エイム沼の海外ログ』に全部まとめてあるのだ！",
            "chapter": "まとめ＆全スレッド翻訳リンク",
            "card": cta_card,
            "se": "point",
        },
        {
            "speaker": "tsumugi",
            "text": "概要欄の一番上から1タップで開けるから、購入前にぜひチェックしてみてね！使ってる人の感想もコメント欄で待ってるよ！",
            "chapter": "まとめ＆全スレッド翻訳リンク",
            "card": cta_card,
        },
    ])

    yt_title = f"【海外評価まとめ】{name} のリアルな評判と弱点（Reddit {mentions}スレッド集計）"
    if len(yt_title) > 100:
        yt_title = yt_title[:99] + "…"

    return {
        "digest_id": digest_id,
        "mode": "device",
        "subject_name": name,
        "slug": slug,
        "top_bar_title": f"【海外評価まとめ】{name}（全{mentions}スレッド集計）",
        "thumb_top": f"海外Reddit {mentions}スレ集計！",
        "thumb_main": name,
        "thumb_sub": f"高評価{pos_pct}%の理由とガチ弱点まとめ",
        "yt_title": yt_title,
        "primary_url": device_url,
        "primary_label": f"{name} の海外評価・全{mentions}スレッドまとめページ",
        "amazon_url": str(hub.get("amazon_url") or ""),
        "rakuten_url": str(hub.get("rakuten_url") or ""),
        "referenced_articles": referenced_articles,
        "lines": lines,
        "tags": [
            name,
            cat_label,
            "海外評価",
            "レビュー",
            "FPS",
            "ゲーミングマウス",
            "マウスパッド",
            "エイム",
            "ずんだもん",
            "春日部つむぎ",
            "エイム沼の海外ログ",
        ],
    }


def build_weekly_digest_plan(
    articles: list[dict[str, Any]],
    site_base_url: str,
    count: int = 5,
) -> dict[str, Any]:
    """直近の公開記事からバランスよく5本（デバイス3＋エイム2）を選び、週間ダイジェスト横動画プランを作成する。"""
    pub = [a for a in articles if a.get("status") == "published"]
    # 直近14日以内の記事を優先し、足りなければ全体から選出
    cutoff = (dt.datetime.now(dt.timezone.utc) - dt.timedelta(days=14)).isoformat()
    recent = [a for a in pub if str(a.get("created_at") or "") >= cutoff]
    pool = recent if len(recent) >= count else pub
    pool_sorted = sorted(
        pool,
        key=lambda a: (ms.score_article_for_shorts(a), a.get("created_at", "")),
        reverse=True,
    )
    picked = ms.select_balanced_shorts_batch(pool_sorted, count)

    today_label = dt.datetime.now(dt.timezone(dt.timedelta(hours=9))).strftime("%Y.%m.%d")
    digest_id = f"weekly_{dt.datetime.now(dt.timezone(dt.timedelta(hours=9))).strftime('%Y%m%d')}"
    lines: list[dict[str, Any]] = []
    referenced_articles: list[dict[str, str]] = []

    intro_card = {
        "badge": f"週間まとめ {today_label}",
        "accent": "gold",
        "heading": f"今週の海外FPS＆デバイス注目議論 TOP{len(picked)}",
        "bullets": [
            f"#{i} {_short_sentence(str(a.get('title_ja') or ''), 32)}"
            for i, a in enumerate(picked, start=1)
        ],
    }
    lines.extend([
        {
            "speaker": "zundamon",
            "text": f"今週も海外のエイム・デバイス界隈で盛り上がった注目スレッドを{len(picked)}本まとめて紹介するのだ！",
            "chapter": "オープニング",
            "card": intro_card,
            "se": "hook",
        },
        {
            "speaker": "tsumugi",
            "text": "マウスやパッドの最新評価から実戦エイムのコツまで一気にチェックしていくよ！",
            "chapter": "オープニング",
            "card": intro_card,
        },
    ])

    for idx, art in enumerate(picked, start=1):
        aid = str(art.get("id") or "")
        title_ja = pl._strip_markdown_plain(str(art.get("title_ja") or ""))
        sub_label = pl.SUBREDDIT_LABELS.get(str(art.get("subreddit") or ""), "海外FPS議論")
        referenced_articles.append({
            "id": aid,
            "title_ja": title_ja,
            "url": f"{site_base_url}/articles/{aid}.html",
        })
        points = [pl._strip_markdown_plain(str(p)) for p in (art.get("consensus_points") or []) if str(p).strip()]
        devs = [pl.normalize_product_name_jp(str(d.get("name") or "")) for d in (art.get("devices") or []) if isinstance(d, dict) and d.get("name")]
        card_bullets = [_short_sentence(p, 50) for p in points[:3]]
        if devs:
            card_bullets.append("登場機材：" + " / ".join(devs[:3]))
        chap_name = f"#{idx} {_short_sentence(title_ja, 26)}"
        topic_card = {
            "badge": f"TOPIC {idx}/{len(picked)} · {sub_label}",
            "accent": "green" if idx % 2 == 1 else "cyan",
            "heading": _short_sentence(title_ja, 38),
            "bullets": card_bullets or [_short_sentence(str(art.get("hook_ja") or ""), 54)],
        }
        # 元記事の short_script から導入〜結論の要点4行を抜粋してテンポ良く紹介
        raw_sc = ms.trim_outro_script(list(art.get("short_script") or []))
        lines.append({
            "speaker": "zundamon",
            "text": f"{idx}本目の話題なのだ！『{_short_sentence(title_ja, 34)}』",
            "chapter": chap_name,
            "card": topic_card,
            "se": "point",
        })
        for s_line in raw_sc[:4]:
            sp = "zundamon" if s_line.get("speaker") == "zundamon" else "tsumugi"
            txt = str(s_line.get("text") or "").strip()
            if sp == "tsumugi":
                txt = ms.normalize_tsumugi_tone(txt)
            if txt:
                lines.append({
                    "speaker": sp,
                    "text": txt,
                    "chapter": chap_name,
                    "card": topic_card,
                })

    cta_card = {
        "badge": "概要欄のリンクから1タップ！",
        "accent": "gold",
        "heading": "『エイム沼の海外ログ』",
        "bullets": [
            f"今回紹介した全{len(picked)}スレッドの全文翻訳URLを概要欄に掲載",
            "人気デバイス60機種以上の海外評価まとめも公開中",
        ],
    }
    lines.extend([
        {
            "speaker": "zundamon",
            "text": "今回紹介した全スレッドの全文翻訳や、人気デバイスの海外評価まとめは『エイム沼の海外ログ』で読めるのだ！",
            "chapter": "まとめ＆全訳アーカイブ案内",
            "card": cta_card,
            "se": "point",
        },
        {
            "speaker": "tsumugi",
            "text": "概要欄から1タップで飛べるから、気になった話題をチェックしてみてね！また来週のまとめもお楽しみに！",
            "chapter": "まとめ＆全訳アーカイブ案内",
            "card": cta_card,
        },
    ])

    yt_title = f"【海外FPS＆デバイス週間まとめ】最新マウス・パッド評価＆エイム議論TOP{len(picked)}（{today_label}）"
    return {
        "digest_id": digest_id,
        "mode": "weekly",
        "subject_name": f"週間まとめ {today_label}",
        "slug": "",
        "top_bar_title": f"今週の海外FPS＆デバイス注目議論 TOP{len(picked)}（{today_label}）",
        "thumb_top": f"海外Reddit週間まとめ {today_label}",
        "thumb_main": f"FPSデバイス＆エイム議論 TOP{len(picked)}",
        "thumb_sub": "最新マウス・パッドのガチ評価を一気見！",
        "yt_title": yt_title[:100],
        "primary_url": f"{site_base_url}/devices/index.html",
        "primary_label": "人気デバイス別・海外評価まとめ一覧（エイム沼の海外ログ）",
        "amazon_url": "",
        "rakuten_url": "",
        "referenced_articles": referenced_articles,
        "lines": lines,
        "tags": [
            "FPS",
            "エイム",
            "ゲーミングマウス",
            "マウスパッド",
            "海外の反応",
            "デバイスレビュー",
            "VALORANT",
            "ApexLegends",
            "ずんだもん",
            "春日部つむぎ",
            "エイム沼の海外ログ",
        ],
    }


def build_digest_ass_subtitles(
    plan: dict[str, Any],
    timed_lines: list[dict[str, Any]],
    total_sec: float,
) -> str:
    """
    1920x1080 (16:9) 横型解説動画用の ASS 字幕を生成する。
    - 上部バー (y=28..118): 動画タイトル＋現在のチャプター表示
    - 左側情報パネル (x=54, y=148): 集計結果・高評価ポイント・弱点・相性デバイスを常時分かりやすく整理表示
    - 下部字幕座布団 (y=835..1030): ずんだもん（緑枠）／春日部つむぎ（アンバー枠）の見やすい52ptテロップ
    - 右下透かし案内: 概要欄『エイム沼の海外ログ』への誘導
    """
    header = """[Script Info]
ScriptType: v4.00+
PlayResX: 1920
PlayResY: 1080
WrapStyle: 2
ScaledBorderAndShadow: yes

[V4+ Styles]
Format: Name, Fontname, Fontsize, PrimaryColour, SecondaryColour, OutlineColour, BackColour, Bold, Italic, Underline, StrikeOut, ScaleX, ScaleY, Spacing, Angle, BorderStyle, Outline, Shadow, Alignment, MarginL, MarginR, MarginV, Encoding
Style: BoxShape,Yu Gothic UI,20,&H2814100C,&H000000FF,&H2070FF66,&H00000000,0,0,0,0,100,100,0,0,1,3,0,7,0,0,0,1
Style: HeaderTitle,Yu Gothic UI,38,&H00FFFFFF,&H000000FF,&H00120E08,&H80000000,-1,0,0,0,100,100,1,0,1,5,2,4,40,40,0,1
Style: HeaderChapter,Yu Gothic UI,32,&H0048F0FF,&H000000FF,&H00120E08,&H80000000,-1,0,0,0,100,100,1,0,1,4,2,6,40,40,0,1
Style: CardBadge,Yu Gothic UI,30,&H0014100C,&H000000FF,&H00FFFFFF,&H00000000,-1,0,0,0,100,100,1,0,1,0,0,7,0,0,0,1
Style: CardBody,Yu Gothic UI,34,&H00F4F4F4,&H000000FF,&H00100E0C,&H80000000,-1,0,0,0,100,100,1,0,1,5,2,7,0,0,0,1
Style: Watermark,Yu Gothic UI,26,&H0048F0FF,&H000000FF,&H00100C08,&H80000000,-1,0,0,0,100,100,1,0,1,4,2,6,30,30,0,1
Style: ZundaMain,Yu Gothic UI,52,&H00FFFFFF,&H000000FF,&H00164A0E,&H80000000,-1,0,0,0,100,100,1,0,1,8,3,5,40,40,0,1
Style: TsumugiMain,Yu Gothic UI,52,&H00FFFFFF,&H000000FF,&H00083268,&H80000000,-1,0,0,0,100,100,1,0,1,8,3,5,40,40,0,1

[Events]
Format: Layer, Start, End, Style, Name, MarginL, MarginR, MarginV, Effect, Text
"""
    end_all = ms.format_ass_time(total_sec)
    top_rect = ms._ass_rounded_rect_path(1812, 86, radius=18)
    top_title = str(plan.get("top_bar_title") or "")[:44]

    events: list[str] = [
        # 上部ヘッダー座布団（常時表示）
        (
            f"Dialogue: 0,0:00:00.00,{end_all},BoxShape,,0,0,0,,"
            f"{{\\an7\\pos(54,28)\\p1\\1c&H14100C&\\1a&H24&\\3c&H78FF68&\\3a&H30&\\bord3}}{top_rect}{{\\p0}}"
        ),
        f"Dialogue: 1,0:00:00.00,{end_all},HeaderTitle,,0,0,0,,{{\\an4\\pos(86,71)}}{top_title}",
        # 右上の常時案内（概要欄への1タップ誘導）
        f"Dialogue: 1,0:00:00.00,{end_all},Watermark,,0,0,0,,{{\\an6\\pos(1866,142)}}▼ 全訳・最新価格は概要欄『エイム沼の海外ログ』へ",
    ]

    accent_colors = {
        "gold": ("&H38E8FF&", "&H081828&"),
        "green": ("&H68F058&", "&H0E1E12&"),
        "red": ("&H5860FF&", "&H100E24&"),
        "cyan": ("&HFFE060&", "&H1E160C&"),
    }

    for item in timed_lines:
        st = ms.format_ass_time(item["start"])
        et = ms.format_ass_time(item["end"])
        chap = str(item.get("chapter") or "")
        if chap:
            events.append(
                f"Dialogue: 1,{st},{et},HeaderChapter,,0,0,0,,{{\\an6\\pos(1834,71)}}▶ {chap[:26]}"
            )

        # 左上情報カード
        card = item.get("card")
        if isinstance(card, dict):
            accent_border, accent_fill = accent_colors.get(str(card.get("accent") or "gold"), accent_colors["gold"])
            badge_txt = str(card.get("badge") or "")
            heading_txt = ms.wrap_japanese_telop(str(card.get("heading") or ""), max_chars=20)
            bullets_raw = [str(b) for b in (card.get("bullets") or []) if str(b).strip()]
            wrapped_bullets = [ms.wrap_japanese_telop(b, max_chars=22) for b in bullets_raw[:4]]

            body_lines: list[str] = []
            if badge_txt:
                body_lines.append(rf"{{\fs30\1c{accent_border}}}■ {badge_txt}")
            if heading_txt:
                body_lines.append(rf"{{\fs42\1c&HFFFFFF&}}{heading_txt}")
            for wb in wrapped_bullets:
                body_lines.append(rf"{{\fs34\1c&HE8E8E8&}}{wb}")
            card_text = r"\N".join(body_lines)
            visual_line_cnt = card_text.count(r"\N") + 1
            card_w = 880
            card_h = min(520, max(190, visual_line_cnt * 42 + 64))
            card_rect = ms._ass_rounded_rect_path(card_w, card_h, radius=22)

            events.append(
                f"Dialogue: 0,{st},{et},BoxShape,,0,0,0,,"
                f"{{\\an7\\pos(54,148)\\p1\\1c{accent_fill}\\1a&H1C&\\3c{accent_border}\\3a&H14&\\bord4}}{card_rect}{{\\p0}}"
            )
            events.append(
                f"Dialogue: 1,{st},{et},CardBody,,0,0,0,,"
                f"{{\\an7\\pos(88,176)}}{card_text}"
            )

        # 下部セリフ座布団（1920幅に合わせて1行28文字折り返し）
        is_zunda = item["speaker"] == "zundamon"
        main_style = "ZundaMain" if is_zunda else "TsumugiMain"
        wrapped_spoken = ms.wrap_japanese_telop(item["text"], max_chars=28)
        n_lines = len(wrapped_spoken.split(r"\N"))
        sub_w = 1720
        sub_h = n_lines * 66 + 44
        sub_x = (1920 - sub_w) // 2
        sub_cy = 935
        sub_y = sub_cy - sub_h // 2
        sub_rect = ms._ass_rounded_rect_path(sub_w, sub_h, radius=24)
        border_col = "&H68F058&" if is_zunda else "&H40B0FF&"

        events.append(
            f"Dialogue: 0,{st},{et},BoxShape,,0,0,0,,"
            f"{{\\an7\\pos({sub_x},{sub_y})\\p1\\1c&H120E0B&\\1a&H20&\\3c{border_col}\\3a&H18&\\bord4}}{sub_rect}{{\\p0}}"
        )
        events.append(
            f"Dialogue: 1,{st},{et},{main_style},,0,0,0,,"
            f"{{\\an5\\pos(960,{sub_cy})}}{wrapped_spoken}"
        )

    return header + "\n".join(events) + "\n"


def render_digest_thumbnail(
    plan: dict[str, Any],
    bg_video: Path | None,
    out_png: Path,
) -> None:
    """1280x720 の高クリック率サムネイルPNGをFFmpeg + ASSで自動生成する。"""
    out_png.parent.mkdir(parents=True, exist_ok=True)
    top_t = str(plan.get("thumb_top") or "海外Reddit集計！")
    main_raw = str(plan.get("thumb_main") or "海外評価まとめ")
    main_t = ms.wrap_japanese_telop(main_raw, max_chars=14)
    main_fs = 124 if len(main_raw) <= 12 else (98 if len(main_raw) <= 22 else 82)
    sub_t = str(plan.get("thumb_sub") or "メリット＆弱点まとめ")

    card_rect = ms._ass_rounded_rect_path(1180, 560, radius=32)
    thumb_ass = f"""[Script Info]
ScriptType: v4.00+
PlayResX: 1280
PlayResY: 720
WrapStyle: 2
ScaledBorderAndShadow: yes

[V4+ Styles]
Format: Name, Fontname, Fontsize, PrimaryColour, SecondaryColour, OutlineColour, BackColour, Bold, Italic, Underline, StrikeOut, ScaleX, ScaleY, Spacing, Angle, BorderStyle, Outline, Shadow, Alignment, MarginL, MarginR, MarginV, Encoding
Style: BoxShape,Yu Gothic UI,20,&H20100C08,&H000000FF,&H0038E8FF,&H00000000,0,0,0,0,100,100,0,0,1,8,0,7,0,0,0,1
Style: ThumbText,Yu Gothic UI,80,&H00FFFFFF,&H000000FF,&H000A0C10,&H90000000,-1,0,0,0,100,100,2,0,1,12,5,5,40,40,0,1

[Events]
Format: Layer, Start, End, Style, Name, MarginL, MarginR, MarginV, Effect, Text
Dialogue: 0,0:00:00.00,0:00:05.00,BoxShape,,0,0,0,,{{\\an7\\pos(50,80)\\p1\\1c&H10141C&\\1a&H34&\\3c&H38E8FF&\\3a&H00&\\bord8}}{card_rect}{{\\p0}}
Dialogue: 1,0:00:00.00,0:00:05.00,ThumbText,,0,0,0,,{{\\an5\\pos(640,175)\\fs58\\1c&H38E8FF&}}【{top_t}】
Dialogue: 1,0:00:00.00,0:00:05.00,ThumbText,,0,0,0,,{{\\an5\\pos(640,360)\\fs{main_fs}\\1c&HFFFFFF&}}{main_t}
Dialogue: 1,0:00:00.00,0:00:05.00,ThumbText,,0,0,0,,{{\\an5\\pos(640,555)\\fs56\\1c&H78FF68&}}{sub_t}
"""
    with tempfile.TemporaryDirectory() as tmp:
        tmp_dir = Path(tmp)
        (tmp_dir / "thumb.ass").write_text(thumb_ass, encoding="utf-8-sig")
        if bg_video and bg_video.exists():
            cmd = [
                "ffmpeg", "-y", "-loglevel", "error",
                "-ss", "5.0", "-i", str(bg_video.resolve()),
                "-vf", "scale=1280:720:force_original_aspect_ratio=increase,crop=1280:720,eq=brightness=-0.18:contrast=1.08,subtitles=thumb.ass",
                "-frames:v", "1", "-update", "1", str(out_png.resolve()),
            ]
        else:
            cmd = [
                "ffmpeg", "-y", "-loglevel", "error",
                "-f", "lavfi", "-i", "color=c=0x10141c:s=1280x720:r=1:d=1",
                "-vf", "subtitles=thumb.ass",
                "-frames:v", "1", "-update", "1", str(out_png.resolve()),
            ]
        subprocess.run(cmd, cwd=str(tmp_dir), check=True)


def build_digest_youtube_description(
    plan: dict[str, Any],
    chapters: list[tuple[float, str]],
) -> str:
    """1タップ遷移可能なURL・Amazon/楽天リンク・チャプター目次を備えた横動画用YouTube概要欄を生成する。"""
    desc: list[str] = [
        f"▼ {plan['primary_label']}（1タップで全文・比較表が開けます）",
        str(plan["primary_url"]),
        "",
    ]
    if plan.get("amazon_url") or plan.get("rakuten_url"):
        desc.append(f"▼ {plan['subject_name']} の最新価格・在庫チェック")
        if plan.get("amazon_url"):
            desc.append(f"Amazonで見る：{plan['amazon_url']}")
        if plan.get("rakuten_url"):
            desc.append(f"楽天で見る：{plan['rakuten_url']}")
        desc.append("")

    if chapters:
        desc.append("▼ 目次（チャプター）")
        for ts, label in chapters:
            desc.append(f"{_format_chapter_ts(ts)} {label}")
        desc.append("")

    ref_arts = plan.get("referenced_articles") or []
    if ref_arts:
        desc.append("▼ この動画で紹介した海外スレッド全訳一覧")
        for idx, ra in enumerate(ref_arts[:8], start=1):
            desc.append(f"{idx}. {ra['title_ja']}")
            desc.append(f"   {ra['url']}")
        desc.append("")

    base_url = (os.environ.get("SITE_BASE_URL") or "https://aimswamp.github.io/aimlog").strip().rstrip("/")
    desc.extend([
        f"▼ 全スレッド翻訳アーカイブ『エイム沼の海外ログ』：{base_url}/",
        f"▼ デバイス別・海外評価まとめ一覧：{base_url}/devices/index.html",
        "",
        "※本概要欄の一部リンクにはAmazonアソシエイト・楽天アフィリエイトを含みます。",
        "出典: Reddit (r/MouseReview / r/MousepadReview / r/FPSAimTrainer)",
        "音声: VOICEVOX:ずんだもん / VOICEVOX:春日部つむぎ",
        "",
        "#FPS #エイム #ゲーミングマウス #マウスパッド #海外の反応 #デバイスレビュー #ずんだもん #エイム沼の海外ログ",
    ])
    return "\n".join(desc).replace("<", "＜").replace(">", "＞")[:4900]


def synthesize_digest_video(
    plan: dict[str, Any],
    bg_video: Path | None,
    bgm_path: Path,
    se_paths: dict[str, Path],
    out_mp4: Path,
    out_thumb: Path,
) -> list[tuple[float, str]]:
    """横動画 (1920x1080 MP4) とサムネイルPNGを合成し、チャプター一覧 `[(sec, title), ...]` を返す。"""
    out_mp4_abs = out_mp4.resolve()
    out_mp4_abs.parent.mkdir(parents=True, exist_ok=True)
    bg_abs = bg_video.resolve() if bg_video and bg_video.exists() else None

    render_digest_thumbnail(plan, bg_abs, out_thumb)

    # VOICEVOX の読み上げテンポを横動画用に一時切替
    orig_speed = ms.VOICE_SPEED_SCALE
    orig_post = ms.VOICE_POST_PHONEME_LENGTH
    ms.VOICE_SPEED_SCALE = DIGEST_VOICE_SPEED
    ms.VOICE_POST_PHONEME_LENGTH = DIGEST_POST_PHONEME
    try:
        with tempfile.TemporaryDirectory() as tmp:
            tmp_dir = Path(tmp)
            timed_lines: list[dict[str, Any]] = []
            concat_lines: list[str] = []
            chapters: list[tuple[float, str]] = []
            seen_chaps: set[str] = set()
            cur_time = 0.0

            script_lines = plan["lines"]
            for idx, line in enumerate(script_lines, start=1):
                sp_key = "zundamon" if line["speaker"] == "zundamon" else "tsumugi"
                sp_id = ms.SPEAKER_MAP.get(sp_key, 8)
                spoken = str(line["text"]).strip()
                if sp_key == "tsumugi":
                    spoken = ms.normalize_tsumugi_tone(spoken)

                wav_name = f"dline_{idx:03d}.wav"
                wav_path = tmp_dir / wav_name
                print(f"  -> 音声合成中 ({idx}/{len(script_lines)}) [{sp_key}]: {spoken[:46]}...")
                dur = ms.synthesize_voicevox(spoken, sp_id, wav_path)

                chap_name = str(line.get("chapter") or "")
                if chap_name and chap_name not in seen_chaps:
                    seen_chaps.add(chap_name)
                    chapters.append((cur_time, chap_name))

                timed_lines.append({
                    **line,
                    "speaker": sp_key,
                    "text": spoken,
                    "start": cur_time,
                    "end": cur_time + dur,
                })
                concat_lines.append(f"file '{wav_name}'")
                cur_time += dur

            total_sec = cur_time + 1.0
            se_track_path = tmp_dir / "se_track.wav"
            # SEトラック生成（plan内の "se" 指定タイミングに配置）
            sr = 44100
            total_samples = int(total_sec * sr) + sr
            track = [0.0] * total_samples
            se_samples = {k: ms._read_wav_mono_float(p, sr) for k, p in se_paths.items()}
            for tl in timed_lines:
                se_kind = str(tl.get("se") or "")
                if se_kind and se_kind in se_samples:
                    s_idx = max(0, int(tl["start"] * sr))
                    gain = 0.48 if se_kind == "hook" else 0.72
                    for off, val in enumerate(se_samples[se_kind]):
                        if s_idx + off < total_samples:
                            track[s_idx + off] += val * gain
            import struct
            raw_se = bytearray()
            for s_val in track[: int(total_sec * sr)]:
                raw_se.extend(struct.pack("<h", int(max(-0.98, min(0.98, s_val)) * 32767)))
            with wave.open(str(se_track_path), "wb") as wf:
                wf.setnchannels(1)
                wf.setsampwidth(2)
                wf.setframerate(sr)
                wf.writeframes(bytes(raw_se))

            ass_content = build_digest_ass_subtitles(plan, timed_lines, total_sec)
            (tmp_dir / "digest.ass").write_text(ass_content, encoding="utf-8-sig")
            (tmp_dir / "wavs.txt").write_text("\n".join(concat_lines), encoding="utf-8")

            subprocess.run(
                ["ffmpeg", "-y", "-loglevel", "error", "-f", "concat", "-safe", "0", "-i", "wavs.txt", "-c", "copy", "merged.wav"],
                cwd=str(tmp_dir),
                check=True,
            )

            total_dur = f"{total_sec:.2f}"
            fade_st = f"{max(0.0, total_sec - 1.5):.2f}"
            audio_filter = (
                f"[1:a]aresample=44100,volume={ms.VOICE_VOLUME}[voice];"
                f"[2:a]aresample=44100,volume={ms.SE_VOLUME}[se];"
                f"[3:a]aresample=44100,volume={ms.BGM_VOLUME},afade=t=out:st={fade_st}:d=1.5[bgm];"
                f"[voice][se][bgm]amix=inputs=3:duration=longest:dropout_transition=0,volume=2.8,alimiter=limit=0.95[aout]"
            )

            if bg_abs:
                vf = (
                    "scale=1920:1080:force_original_aspect_ratio=increase,"
                    "crop=1920:1080,"
                    "eq=brightness=-0.12:contrast=1.04,"
                    "subtitles=digest.ass"
                )
                cmd = [
                    "ffmpeg", "-y", "-loglevel", "error",
                    "-stream_loop", "-1", "-i", str(bg_abs),
                    "-i", "merged.wav",
                    "-i", "se_track.wav",
                    "-stream_loop", "-1", "-i", str(bgm_path.resolve()),
                    "-t", total_dur,
                    "-filter_complex", f"[0:v]{vf}[vout];{audio_filter}",
                    "-map", "[vout]", "-map", "[aout]",
                    "-c:v", "libx264", "-preset", "fast", "-crf", "22",
                    "-c:a", "aac", "-b:a", "192k",
                    "-shortest", str(out_mp4_abs),
                ]
            else:
                cmd = [
                    "ffmpeg", "-y", "-loglevel", "error",
                    "-f", "lavfi", "-i", f"color=c=0x0b0f17:s=1920x1080:r=30:d={total_dur}",
                    "-i", "merged.wav",
                    "-i", "se_track.wav",
                    "-stream_loop", "-1", "-i", str(bgm_path.resolve()),
                    "-t", total_dur,
                    "-filter_complex", f"[0:v]subtitles=digest.ass[vout];{audio_filter}",
                    "-map", "[vout]", "-map", "[aout]",
                    "-c:v", "libx264", "-preset", "fast", "-crf", "22",
                    "-c:a", "aac", "-b:a", "192k",
                    "-shortest", str(out_mp4_abs),
                ]

            print(f"  -> FFmpeg で 16:9 横動画 ({total_sec:.0f}秒) を合成中...")
            subprocess.run(cmd, cwd=str(tmp_dir), check=True)
            print(f"[OK] 横動画を出力しました: {out_mp4}")
            return chapters
    finally:
        ms.VOICE_SPEED_SCALE = orig_speed
        ms.VOICE_POST_PHONEME_LENGTH = orig_post


def upload_digest_to_youtube(
    mp4_path: Path,
    thumb_path: Path,
    title: str,
    description: str,
    tags: list[str],
    access_token: str,
    privacy_status: str = "public",
) -> str:
    """横動画を YouTube Data API v3 でアップロードし、可能ならサムネイル画像も自動設定する。"""
    file_size = mp4_path.stat().st_size
    metadata = {
        "snippet": {
            "title": title[:100],
            "description": description[:4900],
            "tags": tags[:15],
            "categoryId": "20",
            "defaultLanguage": "ja",
            "defaultAudioLanguage": "ja",
        },
        "status": {
            "privacyStatus": privacy_status,
            "selfDeclaredMadeForKids": False,
        },
    }
    meta_bytes = json.dumps(metadata, ensure_ascii=False).encode("utf-8")
    init_req = urllib.request.Request(
        "https://www.googleapis.com/upload/youtube/v3/videos?uploadType=resumable&part=snippet,status",
        data=meta_bytes,
        headers={
            "Authorization": f"Bearer {access_token}",
            "Content-Type": "application/json; charset=UTF-8",
            "X-Upload-Content-Length": str(file_size),
            "X-Upload-Content-Type": "video/mp4",
        },
        method="POST",
    )
    with urllib.request.urlopen(init_req, timeout=30) as resp:
        upload_url = resp.headers.get("Location")
    if not upload_url:
        raise RuntimeError("YouTube Resumable Upload の Location URL が取得できませんでした。")

    put_req = urllib.request.Request(
        upload_url,
        data=mp4_path.read_bytes(),
        headers={
            "Authorization": f"Bearer {access_token}",
            "Content-Length": str(file_size),
            "Content-Type": "video/mp4",
        },
        method="PUT",
    )
    with urllib.request.urlopen(put_req, timeout=600) as resp:
        res_json = json.loads(resp.read().decode("utf-8"))
    video_id = str(res_json.get("id") or "").strip()
    if not video_id:
        raise RuntimeError(f"動画IDが返却されませんでした: {res_json}")

    # サムネイル自動設定を試行（権限不足等で失敗しても動画アップロード自体は成功扱い）
    if thumb_path.exists():
        try:
            thumb_bytes = thumb_path.read_bytes()
            t_req = urllib.request.Request(
                f"https://www.googleapis.com/upload/youtube/v3/thumbnails/set?videoId={video_id}&uploadType=media",
                data=thumb_bytes,
                headers={
                    "Authorization": f"Bearer {access_token}",
                    "Content-Type": "image/png",
                    "Content-Length": str(len(thumb_bytes)),
                },
                method="POST",
            )
            with urllib.request.urlopen(t_req, timeout=30):
                print(f"  [OK] カスタムサムネイルを自動設定しました: {thumb_path.name}")
        except Exception as te:
            print(f"  [INFO] サムネイルAPI自動設定をスキップ（YouTube Studioから {thumb_path} を手動設定可）: {te}")

    return video_id


def _get_cli_opt(argv: list[str], flag: str, default: str = "") -> str:
    for i, a in enumerate(argv):
        if a == flag and i + 1 < len(argv):
            return argv[i + 1].strip()
        if a.startswith(flag + "="):
            return a.split("=", 1)[1].strip()
    return default


def self_test() -> None:
    """API・VOICEVOXなしで横動画プラン生成・ASS生成・チャプター計算・概要欄生成を検証する。"""
    sample_hub = {
        "name": "Wallhack SP-004",
        "slug": "wallhack-sp-004",
        "category": "mousepad",
        "mentions": 21,
        "positive": 10,
        "neutral": 10,
        "negative": 1,
        "amazon_url": "https://www.amazon.co.jp/s?k=Wallhack+SP-004&tag=test-22",
        "rakuten_url": "https://hb.afl.rakuten.co.jp/hgc/test/",
        "co_occurring": [
            {"name": "X-raypad Jade Skates", "category": "skates", "count": 5, "slug": "x-raypad-jade-skates"}
        ],
        "entries": [
            {
                "article_id": "demo1",
                "title_ja": "Wallhack SP-004に最適なソール議論",
                "comment_count": 32,
                "sentiment": "positive",
                "comment_ja": "初動の軽さと一貫した滑走感が圧倒的と高評価。",
            },
            {
                "article_id": "demo2",
                "title_ja": "ガラスパッドのデメリットまとめ",
                "comment_count": 45,
                "sentiment": "negative",
                "comment_ja": "アームカバー必須で埃を噛むと傷つきやすい点に注意。",
            },
        ],
    }
    plan = build_device_digest_plan(sample_hub, "https://aimswamp.github.io/aimlog")
    assert plan["digest_id"] == "device_wallhack-sp-004"
    assert len(plan["lines"]) >= 8
    timed = [
        {**ln, "start": i * 4.0, "end": (i + 1) * 4.0}
        for i, ln in enumerate(plan["lines"])
    ]
    ass = build_digest_ass_subtitles(plan, timed, len(timed) * 4.0 + 1.0)
    assert "PlayResX: 1920" in ass and "PlayResY: 1080" in ass
    assert "エイム沼の海外ログ" in ass
    desc = build_digest_youtube_description(plan, [(0.0, "イントロ"), (12.0, "高評価ポイント")])
    assert "https://aimswamp.github.io/aimlog/devices/wallhack-sp-004.html" in desc
    assert "0:00 イントロ" in desc and "0:12 高評価ポイント" in desc
    print("DIGEST_SELF_TEST_OK")


def main() -> None:
    if "--self-test" in sys.argv:
        self_test()
        return

    ms.load_dotenv()
    articles = pl.load_articles()
    master = pl.load_product_master()
    history = load_digest_history()
    site_base_url = (os.environ.get("SITE_BASE_URL") or "https://aimswamp.github.io/aimlog").strip().rstrip("/")

    mode = _get_cli_opt(sys.argv, "--mode", "device").lower()
    target_device = _get_cli_opt(sys.argv, "--device", "")
    no_upload = "--no-upload" in sys.argv
    keep_mp4 = "--keep-mp4" in sys.argv or no_upload
    privacy = "unlisted" if "--unlisted" in sys.argv else ((os.environ.get("YOUTUBE_PRIVACY_STATUS") or "public").strip() or "public")

    published = [a for a in articles if a.get("status") == "published"]
    if not published:
        print("[ERROR] 公開済み記事がありません。", file=sys.stderr)
        sys.exit(1)

    if mode == "weekly":
        plan = build_weekly_digest_plan(published, site_base_url)
    else:
        hubs = pl.aggregate_device_hubs(published, master, min_mentions=3)
        chosen_hub: dict[str, Any] | None = None
        if target_device:
            q_low = target_device.lower()
            chosen_hub = next(
                (h for h in hubs if q_low in h["name"].lower() or q_low == h["slug"].lower()),
                None,
            )
            if not chosen_hub:
                print(f"[ERROR] 指定デバイス '{target_device}' の集計データが見つかりません。", file=sys.stderr)
                sys.exit(1)
        else:
            # 未投稿の最上位人気デバイスを自動選択
            for h in hubs:
                did = f"device_{h['slug']}"
                if not history.get(did, {}).get("youtube_video_id"):
                    chosen_hub = h
                    break
            if not chosen_hub and hubs:
                chosen_hub = hubs[0]
        if not chosen_hub:
            print("[ERROR] 動画化対象のデバイスが見つかりません。", file=sys.stderr)
            sys.exit(1)
        plan = build_device_digest_plan(chosen_hub, site_base_url)

    digest_id = str(plan["digest_id"])
    out_mp4 = DIGEST_OUT_DIR / f"{digest_id}.mp4"
    out_thumb = DIGEST_OUT_DIR / f"{digest_id}_thumb.png"

    print(f"\n[INFO] 横動画ダイジェスト生成開始: [{digest_id}] {plan['yt_title']}")
    if not ms.check_prerequisites():
        sys.exit(1)
    bgm_path, se_paths = ms.ensure_default_sound_assets()

    bg_files: list[Path] = []
    for ext in ("*.mp4", "*.mov", "*.mkv", "*.webm"):
        bg_files.extend(sorted(ms.BG_DIR.glob(ext)))
    bg_video = random.choice(bg_files) if bg_files else None

    chapters = synthesize_digest_video(plan, bg_video, bgm_path, se_paths, out_mp4, out_thumb)
    description = build_digest_youtube_description(plan, chapters)

    rec = history.get(digest_id, {})
    rec.update({
        "digest_id": digest_id,
        "mode": plan["mode"],
        "title": plan["yt_title"],
        "primary_url": plan["primary_url"],
        "generated_at": dt.datetime.now(dt.timezone.utc).isoformat(),
    })
    history[digest_id] = rec
    save_digest_history(history)

    if not no_upload and out_mp4.exists():
        access_token = ms.get_youtube_access_token()
        if not access_token:
            print("[WARN] YouTube OAuth未設定のためアップロードをスキップしました。")
        else:
            print(f"[INFO] YouTubeへ横動画をアップロード中 ({privacy})...")
            vid = upload_digest_to_youtube(
                out_mp4,
                out_thumb,
                plan["yt_title"],
                description,
                plan["tags"],
                access_token,
                privacy_status=privacy,
            )
            yt_url = f"https://www.youtube.com/watch?v={vid}"
            rec["youtube_video_id"] = vid
            rec["youtube_url"] = yt_url
            rec["youtube_uploaded_at"] = dt.datetime.now(dt.timezone.utc).isoformat()
            save_digest_history(history)
            print(f"[OK] YouTube横動画アップロード完了！ {yt_url}")
            print("     👉 YouTube Studioで直近のShortsの「関連動画」にこの動画を設定すると1タップ誘導できます！")
            if not keep_mp4:
                try:
                    out_mp4.unlink()
                    print(f"[CLEAN] HDD節約のためアップロード済みMP4を削除しました: {out_mp4}")
                except Exception:
                    pass
    else:
        print(f"[INFO] ローカル出力完了: {out_mp4} / サムネイル: {out_thumb}")


if __name__ == "__main__":
    main()
