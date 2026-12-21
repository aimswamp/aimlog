#!/usr/bin/env python3
"""
ショート動画（YouTube Shorts / TikTok）自動合成スクリプト (Phase 2)
- `data/articles.json` の記事から `short_script` を取得
- ローカルで起動中の VOICEVOX Engine (http://127.0.0.1:50021) でセリフ音声を合成
  - ずんだもん (ノーマル: speaker=3)
  - 春日部つむぎ (ノーマル: speaker=8)
- `assets/bg/` 内の手元のAIM練習プレイ動画 (MP4) をランダムな開始位置からシーク＆背景ループ＆縦型 (1080x1920) にクロップ（背景動画の元音声はミュート）
- `assets/bgm/` のBGMと、`assets/se/` の効果音（冒頭フック・話者切り替え・重要ポイント強調）を自動ミックス
- 画面中央のクロスヘア・ターゲットを一切隠さない上下分離レイアウト：
  - 上部: 省略なしの全文記事タイトル（角丸の半透明黒座布団つき大文字）＋ 登場デバイス＆評価ポップアップバッジ
  - 下部: 話者タグを省いて文字サイズを最大化したセリフテロップ（話者別カラーの角丸黒座布団つき）
"""

from __future__ import annotations

import datetime as dt
import http.server
import json
import math
import os
import random
import re
import shutil
import struct
import subprocess
import sys
import tempfile
import time
import urllib.error
import urllib.parse
import urllib.request
import wave
import webbrowser
from pathlib import Path
from typing import Any, Callable

VOICEVOX_URL = "http://127.0.0.1:50021"
SPEAKER_MAP = {
    "zundamon": 3,   # ずんだもん（ノーマル）
    "tsumugi": 8,    # 春日部つむぎ（ノーマル）
    "aoyama": 8,     # 旧データの aoyama も春日部つむぎに自動マッピング
}

# ショート動画向けのテンポ設定（平均視聴率70%超えを狙う1.24倍速・文末の間0.06秒で小気味よく進行）
VOICE_SPEED_SCALE = 1.24
VOICE_POST_PHONEME_LENGTH = 0.06

# ミックス音量設定
VOICE_VOLUME = 1.25
BGM_VOLUME = 0.15
SE_VOLUME = 0.80
# 最初のずんだもんのセリフはディレイなし（0.0秒）で即座に開始する
HOOK_LEAD_SEC = 0.0
# `assets/se/` にユーザーが置ける音声ファイルの拡張子（同名の自動生成 .wav より優先）
SE_USER_EXTS = (".mp3", ".ogg", ".m4a", ".flac", ".wav")
# 効果音ラボの定番SE URL（未配置時に Referer 付きで自動取得を試みる）
SOUNDEFFECT_LAB_URLS = {
    "hook": (
        "https://soundeffect-lab.info/sound/various/mp3/cork-plug1.mp3",
        "https://soundeffect-lab.info/sound/anime/",
    ),  # スポッ（冒頭フック）
    "point": (
        "https://soundeffect-lab.info/sound/anime/mp3/pa1.mp3",
        "https://soundeffect-lab.info/sound/anime/",
    ),  # パッ（重要ポイント表示）
}

ENV_FILE = Path(".env")
ARTICLES_FILE = Path("data/articles.json")
SHORTS_HISTORY_FILE = Path("data/shorts_history.json")
BG_DIR = Path("assets/bg")
BGM_DIR = Path("assets/bgm")
SE_DIR = Path("assets/se")
SHORTS_OUT_DIR = Path("dist/shorts")
RUN_LOCK_FILE = Path("_tmp_run_shorts.lock")

# YouTube Data API v3 の無料クォータ (10,000 units/day, 1本あたり約1,600 units = 最大6本/日) を考慮した1回あたりの上限
DEFAULT_MAX_UPLOADS_PER_RUN = 5
YOUTUBE_OAUTH_SCOPE = "https://www.googleapis.com/auth/youtube.upload"
# ショートフィードの連投ロック（1〜2回再生止まり）を防ぎ、日本のFPS層がアクティブな時間帯に1本ずつ公開するJST時刻スロット
YOUTUBE_SCHEDULE_SLOTS_JST: list[tuple[int, int]] = [
    (7, 30),   # 朝の通勤・通学枠
    (12, 15),  # 昼休み枠
    (18, 0),   # 夕方の帰宅・放課後枠
    (21, 0),   # 夜のゴールデンタイム枠
]
YOUTUBE_MIN_GAP_HOURS = 4.0


# VOICEVOX がアルファベット綴り読み（A-R-T-I-S-A-N 等）や誤読（キーチロン等）するのを防ぐ読み仮名辞書
VOICEVOX_READING_RULES: list[tuple[str, str]] = [
    (r"(?i)\bARTISAN\b", "アーティザン"),
    (r"(?i)\bRaiden\b", "ライデン"),
    (r"(?i)\bHayate\s*Otsu\b", "ハヤテオツ"),
    (r"(?i)\bHien\b", "ヒエン"),
    (r"キ\s*83", "キハチサン"),
    (r"99式", "キュウジュウキュウシキ"),
    (r"(?i)\bVAXEE\b", "ヴァクシー"),
    (r"(?i)\bWLmouse\b", "ダブリューエルマウス"),
    (r"(?i)\bStatic\s+Clicking\b", "スタティッククリッキング"),
    (r"(?i)\bDynamic\s+Clicking\b", "ダイナミッククリッキング"),
    (r"(?i)\bReactive\s+Strafe\s+Tracking\b", "リアクティブストレイフトラッキング"),
    (r"(?i)\bReactive\s+Tracking\b", "リアクティブトラッキング"),
    (r"(?i)\bReactive\s+Clicking\b", "リアクティブクリック"),
    (r"(?i)\bReactive\s+Ground\b", "リアクティブグラウンド"),
    (r"(?i)\bGround\s+Reactive\b", "グラウンドリアクティブ"),
    (r"(?i)\bControl\s+Tracking\b", "コントロールトラッキング"),
    (r"(?i)\bPrecise\s+Tracking\b", "プレサイストラッキング"),
    (r"(?i)\bSmooth\s+Tracking\b", "スムーストラッキング"),
    (r"(?i)\bTarget\s+Switching\b", "ターゲットスイッチング"),
    (r"(?i)\bSpeed\s+Switching\b", "スピードスイッチング"),
    (r"(?i)\bEvasive\s+Switching\b", "イヴェイシブスイッチング"),
    (r"(?i)\bStability\s+Switching\b", "スタビリティスイッチング"),
    (r"(?i)\bStatic\s+Switching\b", "スタティックスイッチング"),
    (r"(?i)\bSmoothness\b", "スムーズネス"),
    (r"(?i)\bStatic\b", "スタティック"),
    (r"(?i)\bDynamic\b", "ダイナミック"),
    (r"(?i)\bReactive\b", "リアクティブ"),
    (r"(?i)\bClicking\b", "クリッキング"),
    (r"(?i)\bTracking\b", "トラッキング"),
    (r"(?i)\bSwitching\b", "スイッチング"),
    (r"(?i)\bKeychron\s*M6\b", "キークロン エムシックス"),
    (r"(?i)\bKeychron\b", "キークロン"),
    (r"(?i)\bMX\s*Master\s*3S\b", "エムエックスマスター スリーエス"),
    (r"(?i)\bMX\s*Master\s*4\b", "エムエックスマスター フォー"),
    (r"(?i)\bMX\s*Master\b", "エムエックスマスター"),
    (r"(?i)\bLogicool\b", "ロジクール"),
    (r"(?i)\bLogitech\b", "ロジクール"),
    (r"(?i)\bG\s*PRO\s*X\s*SUPERLIGHT\s*2\b", "ジープロエックス スーパーライトツー"),
    (r"(?i)\bG\s*PRO\s*X\s*SUPERLIGHT\b", "ジープロエックス スーパーライト"),
    (r"(?i)\bG\s*Pro\s*Superlight\s*2\b", "ジープロ スーパーライトツー"),
    (r"(?i)\bG\s*Pro\s*Superlight\b", "ジープロ スーパーライト"),
    (r"(?i)\bSUPERLIGHT\s*2\b", "スーパーライトツー"),
    (r"(?i)\bSUPERLIGHT\b", "スーパーライト"),
    (r"(?i)\bSuperstrike\s*Pro\s*X3\b", "スーパーストライク プロ エックススリー"),
    (r"(?i)\bSuperstrike\s*X3\b", "スーパーストライク エックススリー"),
    (r"(?i)\bSuperstrike\b", "スーパーストライク"),
    (r"(?i)\bG502\s*X\b", "ジーゴーマルニ エックス"),
    (r"(?i)\bG740\b", "ジーナナヨンマル"),
    (r"(?i)\bViper\s*V4\s*Pro\b", "ヴァイパー ブイフォープロ"),
    (r"(?i)\bViper\s*V3\s*Pro\b", "ヴァイパー ブイスリープロ"),
    (r"(?i)\bViper\s*Ultimate\b", "ヴァイパー アルティメット"),
    (r"(?i)\bViper\b", "ヴァイパー"),
    (r"(?i)\bDeathAdder\s*V3\s*Pro\b", "デスアダー ブイスリープロ"),
    (r"(?i)\bDeathAdder\b", "デスアダー"),
    (r"(?i)\bBasilisk\s*V3\b", "バシリスク ブイスリー"),
    (r"(?i)\bRazer\b", "レイザー"),
    (r"(?i)\bWallhack\s*SP-004\b", "ウォールハック エスピーゼロゼロヨン"),
    (r"(?i)\bWallhack\b", "ウォールハック"),
    (r"(?i)\bSP-004\b", "エスピーゼロゼロヨン"),
    (r"(?i)\bSP-005\b", "エスピーゼロゼロゴ"),
    (r"(?i)\bSuperglide\b", "スーパーグライド"),
    (r"(?i)\bPulsar\b", "パルサー"),
    (r"(?i)\bKovaaK'?s\b", "コバークス"),
    (r"(?i)\bAimlabs?\b", "エイムラボ"),
    (r"(?i)\bVoltaic\b", "ボルチック"),
    (r"(?i)\bX-?raypad\b", "エックスレイパッド"),
    (r"(?i)\bU9\s*titanium\b", "ユーナイン チタン"),
    (r"(?i)\bJade\s*Skates\b", "ジェイドスケート"),
    (r"(?i)\bJade\b", "ジェイド"),
    (r"(?i)\bCorepad\b", "コアパッド"),
    (r"(?i)\bZOWIE\b", "ゾーイ"),
    (r"(?i)\bLamzu\b", "ラムズ"),
    (r"(?i)\bNinjutso\s*Sora\s*V2\b", "ニンジュツォ ソラブイツー"),
    (r"(?i)\bEndgame\s*Gear\b", "エンドゲームギア"),
    (r"(?i)\bOP1\s*8k\b", "オーピーワン エイトケー"),
    (r"(?i)\bOP1\b", "オーピーワン"),
    (r"(?i)\bXM1r?\b", "エックスエムワン"),
    (r"(?i)\bTOPO\s*Glass\b", "トポ グラス"),
    (r"(?i)\bTOPO\b", "トポ"),
    (r"(?i)\bMoonstone\s*Ace\b", "ムーンストーン エース"),
    (r"(?i)\bASUS\b", "エイスース"),
    (r"(?i)\bDarmoshark\s*M9\b", "ダーモシャーク エムナイン"),
    (r"(?i)\bDarmoshark\b", "ダーモシャーク"),
    (r"(?i)\bG-?Wolves\b", "ジーウルブズ"),
    (r"(?i)\bFenrir\s*Asym\b", "フェンリル アシム"),
    (r"(?i)\bFenrir\b", "フェンリル"),
    (r"(?i)\bFlickshot\b", "フリックショット"),
    (r"(?i)\bMX518\b", "エムエックス ゴーイチハチ"),
    (r"(?i)\bIE\s*3\.0\b", "アイイー サンテンゼロ"),
    (r"(?i)\bMad\s*Catz\b", "マッドキャッツ"),
    (r"(?i)\bR\.?A\.?T\.?\s*8\+", "ラット エイトプラス"),
    (r"(?i)\bR\.?A\.?T\.?\b", "ラット"),
    (r"(?i)\bBest\s*Buy\b", "ベストバイ"),
    (r"(?i)\bEloShapes\b", "エロシェイプス"),
    (r"(?i)\bPMM\b", "ピーエムエム"),
    (r"(?i)\bHITS\b", "ヒッツ"),
    (r"(?i)\bPING\b", "ピン"),
    (r"(?i)\bPTFE\b", "ピーティーエフイー"),
    (r"(?i)\bUPE\b", "ユーピーイー"),
    (r"(?i)\bCS2\b", "シーエスツー"),
    (r"(?i)\bVALORANT\b", "ヴァロラント"),
    (r"(?i)\bOverwatch\b", "オーバーウォッチ"),
    (r"(?i)\bOW\b", "オーバーウォッチ"),
    (r"(?i)\bApex\b", "エイペックス"),
    (r"(?i)\bSojourn\b", "ソジョーン"),
    (r"(?i)\bAshe\b", "アッシュ"),
    (r"(?i)\bWindows\b", "ウィンドウズ"),
    (r"(?i)\bPC\b", "ピーシー"),
    (r"(?i)\bFPS\b", "エフピーエス"),
    (r"(?i)\bTTK\b", "ティーティーケー"),
    (r"(?i)\b1440p\b", "イチヨンヨンゼロピー"),
    (r"(?i)\b1080p\b", "フルエイチディー"),
    (r"(?i)\b8K\b", "エイトケー"),
    (r"(?i)\b4K\b", "フォーケー"),
    (r"(?i)\bcm/360\b", "振り向き"),
    (r"(\d+)\s*[Hh]z\b", r"\1ヘルツ"),
    (r"(\d+)\s*ms\b", r"\1ミリ秒"),
    (r"(\d+)\s*g(?!\w)", r"\1グラム"),
    (r"(?i)(\d+)\s*e?DPI", r"\1ディーピーアイ"),
    (r"(?i)\be?DPI\b", "ディーピーアイ"),
]


def to_voicevox_reading(text: str) -> str:
    """字幕用の表記は崩さず、VOICEVOX に渡す読み上げテキストだけ自然なカナに変換する。"""
    out = text
    for pattern, repl in VOICEVOX_READING_RULES:
        # 日本語文字（助詞の「の」「が」等）が直後に続いても \b が境界として機能するよう re.ASCII を指定
        out = re.sub(pattern, repl, out, flags=re.ASCII)
    return out


def normalize_tsumugi_tone(text: str) -> str:
    """旧 aoyama 用の硬い文末（「〜である」「〜だな」「〜だぞ」等）を春日部つむぎの自然な口調に整える。"""
    t = text.strip()
    replacements = [
        ("無難である。", "無難だよ！"),
        ("べきである。", "のがおすすめだよ！"),
        ("推奨されている。", "おすすめされてるよ！"),
        ("である。", "だよ！"),
        ("存在しないな。", "存在しないんだよね。"),
        ("寿命だな。", "寿命なんだよね。"),
        ("注意が必要だな。", "注意してね！"),
        ("必要だな。", "必要だよ！"),
        ("だな。", "だね！"),
        ("ないぞ。", "ないよ！"),
        ("完成するぞ。", "完成するよ！"),
        ("選択だぞ。", "選び方だね！"),
        ("だぞ。", "だよ！"),
        ("からだ。", "からなんだよね。"),
        ("調整しろ。", "調整してね！"),
        ("注意しろ。", "気をつけてね！"),
        ("掴むのだ。", "掴むといいよ！"),
        ("になるのだ。", "になるよ！"),
        ("跳ね上がる。", "上がるよ！"),
        ("軽減できる。", "減らせるよ！"),
        ("候補になる。", "候補になるよ！"),
        ("力みだ。", "力みなんだよね。"),
        ("重要だ。", "大事だよ！"),
    ]
    for old, new in replacements:
        if t.endswith(old):
            t = t[: -len(old)] + new
            break
    t = t.replace("結論から言えば、", "結論から言うと、").replace("だがプレイ前", "でもプレイ前")
    return t


def _char_visual_width(c: str) -> float:
    """
    `Yu Gothic UI` (Bold) の実描画ピクセル比率（全角漢字 = 1.00 基準）に基づいて
    1文字あたりの視覚幅を算出する。
    """
    if c.isascii():
        if c == " ":
            return 0.30
        if c in "iljtfI1.,:;!'|":
            return 0.36
        if c in "mw":
            return 0.76
        if c in "MW":
            return 0.86
        if "A" <= c <= "Z":
            return 0.64
        if "0" <= c <= "9":
            return 0.56
        if "a" <= c <= "z":
            return 0.52
        return 0.50
    code = ord(c)
    # 全角ひらがな・カタカナ・長音符（Yu Gothic UI では漢字の約 0.80〜0.82 倍の幅）
    if (0x3041 <= code <= 0x3096) or (0x30A1 <= code <= 0x30FA) or c == "ー":
        return 0.82
    if c in "、。・，．":
        return 0.65
    if c in "「」『』（）【】〈〉《》〔〕":
        return 0.78
    if c in "！？…～〜｜：；":
        return 0.90
    # 漢字・その他全角記号
    return 1.00


def _visual_len(text: str) -> float:
    return sum(_char_visual_width(c) for c in text)


# ---------------------------------------------------------------------------
# 日本語テロップ改行エンジン用の文字種・文法・複合語テーブル（標準ライブラリのみ）
# ---------------------------------------------------------------------------

# 行頭禁則文字（これらで行が始まるのを禁止する）
_TELOP_LEADING_FORBIDDEN = frozenset(
    "、。！？!?…」』】）)〉》〕］・：:；;｜|～〜ー"
    "っッぁぃぅぇぉゃゅょゎァィゥェォャュョヮヶ％%,."
)
# 行末禁則文字（これらで行が終わるのを禁止する）
_TELOP_TRAILING_FORBIDDEN = frozenset("「『（(【[〈《〔［")
_TELOP_OPEN_TO_CLOSE = {
    "「": "」",
    "『": "』",
    "（": "）",
    "(": ")",
    "【": "】",
    "[": "]",
    "〈": "〉",
    "《": "》",
}
_TELOP_CLOSE_BRACKETS = frozenset(_TELOP_OPEN_TO_CLOSE.values())
_TELOP_STRONG_PUNCT = frozenset("。！？!?｜|：:")
_TELOP_REPEAT_PUNCT = frozenset("!?！？…・ー～〜-")

# 閉じ括弧の直後に続く付属語（ここで切ると行頭助詞になるため繋ぐ）
_POST_BRACKET_PARTICLES = (
    "っていう", "という", "なんだよね", "なんだよ", "なんだ", "なのだ", "なんて",
    "だけど", "だから", "だけど", "けれど", "ながら", "くらい", "ぐらい",
    "ばかり", "みたい", "らしい", "よりも", "からは", "からの", "までは",
    "までの", "だけは", "だけの", "などは", "などの", "っても", "っては",
    "から", "まで", "より", "だけ", "ほど", "など", "とか", "かも",
    "けど", "なら", "たら", "れば", "ても", "でも", "では", "には",
    "とは", "のは", "のが", "のも", "のに", "ので", "のか", "のだ",
    "への", "での", "って", "だし", "しか", "だよ", "だね", "だぞ",
    "だな", "です", "ます", "なく", "ない", "する", "して", "した",
    "され", "でき", "向け", "付き", "入り", "済み",
    "は", "が", "を", "に", "で", "と", "も", "の", "へ", "や",
    "系", "製", "用", "風", "化", "感", "性", "版", "型", "式", "派", "勢", "級",
)

# 数値の直後に来て1まとまりになる単位・助数詞
_NUMERIC_UNIT_PREFIXES = (
    "kHz", "MHz", "GHz", "eDPI", "DPI", "fps", "FPS", "Hz", "ms", "cm", "mm", "kg",
    "ポンド", "ユーロ", "ヶ月", "か月", "ヵ月", "週間", "時間", "ドル", "ミリ", "センチ",
    "g", "K", "k", "p", "%", "％", "円", "年", "月", "日", "分", "秒", "回", "個",
    "本", "枚", "件", "人", "位", "倍", "割", "台", "式", "重", "つ", "番", "代",
    "系", "化", "風", "歳", "割", "点", "種", "選", "強", "弱", "超",
)

# 1文字で前語に強く結合する接尾漢字（前語と切り離さない）
_KANJI_ATTACH_PREV_SUFFIX = frozenset(
    "系製用感性化的別風型式派層勢級版度率数力量差先元口目物屋味癖"
)
# 漢字連続の中で直後に独立語が来やすい限られた接尾漢字（この直後のみ低コストで切れる）
_KANJI_BREAK_AFTER_SUFFIX = frozenset("系製用勢派層級版")
# 1文字で後語に強く結合する接頭漢字（後語と切り離さない）
_PREFIX_KANJI_1 = frozenset("超最超高低新旧非無未大中小全各毎本初再別他同半純元現次前後両単複約数何")
# ひらがな直後の接尾漢字語（つかみ持ち・乗り換え先・使い方・大量買い 等）
_COMPOUND_TAIL_KANJI = (
    "持ち", "方", "込み", "込む", "込ん", "直し", "直す", "換え", "換える",
    "替え", "替える", "返し", "返す", "向き", "回り", "合い", "抜き",
    "向け", "付き", "入り", "済み", "過ぎ", "すぎ", "寄り", "越し", "放せ",
    "先", "買い", "売り", "張り", "貼り", "止め", "滑り", "削れ", "擦れ",
)
# ひらがな接頭辞（直後の漢字・カタカナと切らない）
_HIRA_PREFIXES = ("お", "ご", "ど", "ぶっ", "すっ", "ちょい", "めちゃ")

# ひらがな同士で絶対に途中分断してはならない語・付属語連鎖・補助動詞・頻出語
_HIRA_UNBREAKABLE_SPANS = (
    # 長い補助動詞・文末・接続表現を先に配置
    "なんだよね", "なんだけど", "なんだよ", "なんですか", "なのだ", "なんだ",
    "ちゃってる", "じゃってる", "ちゃった", "じゃった", "ちゃうんだ", "じゃうんだ",
    "てしまう", "てしまっ", "でしまう", "でしまっ", "てくれる", "てくれ",
    "てもらう", "てもらっ", "てあげる", "てみる", "てみて", "てみた",
    "ておく", "ておけ", "ておこ", "ていく", "ていき", "ていっ",
    "てくる", "てきて", "てきた", "ている", "ていて", "ていた", "てい",
    "てある", "てあっ", "てほしい", "てほしく", "ていい", "てダメ", "てない",
    "でいる", "でいて", "でいた", "でみる", "でみて", "でおく", "でくる",
    "でいい", "でない", "てるんだ", "てるのだ", "てるよ", "てるね", "てる",
    "でるんだ", "でるのだ", "でる", "てた", "でた", "ても", "てね", "てよ",
    "ちゃう", "じゃう", "じゃない", "じゃなく", "じゃダメ", "じゃん",
    "っていう", "という", "ってば", "ってない", "ってこと", "っての", "って",
    "そのまま", "このまま", "あのまま", "どのまま",
    "どれくらい", "どれぐらい", "どういう", "どうして", "どうすれば",
    "めちゃくちゃ", "ぶっちゃけ", "なるほど", "そもそも", "とにかく",
    "とりあえず", "おすすめ", "こだわり", "きっかけ", "やっぱり",
    "しっかり", "ちゃんと", "ぴったり", "ゆっくり", "はっきり", "さっぱり",
    "たっぷり", "ばっちり", "きっちり", "がっつり", "すっきり", "あっさり",
    "じっくり", "うっかり", "こっそり", "ぎりぎり", "ほとんど", "あんまり",
    "いろいろ", "いろんな", "たくさん", "いっぱい", "それぞれ", "お互いに",
    "あるいは", "もしくは", "それでは", "それでも", "そのため", "ところが",
    "ところで", "なぜなら", "たとえば", "もちろん", "ちなみに", "いまだに",
    "すこしずつ", "だんだん", "どんどん", "ぜんぜん", "まったく", "けっこう",
    "やり込む", "やり込み", "やり直し", "やらなく", "やらな", "やらない",
    "なくなり", "なくなる", "なくす", "なくし", "なくせ",
    "なりがち", "なりが",
    "埋もれ", "もれちゃ", "もれる", "もれて", "もれた",
    "できる", "できて", "できた", "できな", "でき",
    "やすい", "やすく", "やすさ", "やす",
    "にくい", "にくく", "にくさ", "にく",
    "すぎる", "すぎて", "すぎた", "すぎな", "すぎ",
    "みたい", "らしい", "ばかり", "くらい", "ぐらい", "けれど", "ながら",
    "だから", "だけど", "それで", "そして", "ただし", "しかし", "しかも",
    "さらに", "つまり", "あえて", "いっそ", "むしろ", "かなり", "とても",
    "すごく", "ちょっと", "もっと", "ずっと", "きっと", "やっと", "そっと",
    "ぐっと", "あまり", "わずか", "すべて", "みんな", "まとめ", "やはり",
    "つかみ", "つまみ", "かぶせ", "こちら", "そちら", "あちら", "どちら",
    "こっち", "そっち", "あっち", "どっち", "あそこ", "こんな", "そんな",
    "あんな", "どんな", "わたし", "あなた",
    "からは", "からの", "までは", "までの", "だけは", "だけの", "などは",
    "などの", "よりも", "っては", "っても", "からこそ", "からには",
    "のは", "のが", "のも", "のに", "ので", "のか", "のだ", "なの",
    "では", "でも", "での", "には", "にも", "とは", "とも", "とか", "への",
    "から", "まで", "より", "だけ", "ほど", "など", "かも", "けど",
    "なら", "たら", "れば", "つつ", "だし", "しか", "がち", "がる",
    "する", "して", "した", "しな", "せず", "せよ", "しろ",
    "いる", "いて", "いた", "いな",
    "ある", "あっ", "あり",
    "なる", "なっ", "なり", "なら",
    "れる", "れて", "れた", "られ", "せる", "せて", "せた", "させ",
    "ない", "なく", "なかっ", "たい", "たく", "たかっ",
    "そう", "よう", "はず", "わけ", "ため", "こと", "もの", "まま",
    "だよ", "だね", "だぞ", "だな", "よね", "かな", "のね", "のよ",
    "です", "ます", "まし", "ませ", "でし", "だろ",
    "これ", "それ", "あれ", "どれ", "この", "その", "あの", "どの",
    "ここ", "そこ", "ただ", "また", "あと", "もう", "まだ", "すぐ",
    "まず", "よく", "なぜ", "どう", "どこ", "いつ", "だれ", "なに", "なん",
    "もし", "いま", "ほか",
    "しやすい", "しやすく", "しにくい", "しにくく", "しすぎ",
    "をつけて", "をつけ",
)

# ひらがな文節末（直後にひらがな自立語が来れば切れる）
_HIRA_CLAUSE_ENDS = (
    "けれど", "ながら", "からは", "からの", "までは", "までの", "だけは", "だけの",
    "から", "けど", "ので", "のに", "なら", "たら", "れば", "ても", "でも",
    "つつ", "だし", "だと", "には", "では", "とは", "のは", "のが", "のも",
    "まで", "より", "だけ", "ほど", "など", "とか", "って",
)
_HIRA_SINGLE_PARTICLES = frozenset("はがをにでもへや")

# ひらがなで始まる明確な自立語（接続詞・副詞・指示語・疑問詞・頻出形容詞/動詞）
_HIRA_CONTENT_STARTS = (
    "どれくらい", "どれぐらい", "どういう", "どうして", "どうすれば",
    "めちゃくちゃ", "ぶっちゃけ", "なるほど", "そもそも", "とにかく",
    "とりあえず", "おすすめ", "こだわり", "きっかけ", "やっぱり",
    "しっかり", "ちゃんと", "ぴったり", "ゆっくり", "はっきり", "さっぱり",
    "たっぷり", "ばっちり", "きっちり", "がっつり", "すっきり", "あっさり",
    "じっくり", "うっかり", "こっそり", "ぎりぎり", "ほとんど", "あんまり",
    "いろいろ", "いろんな", "たくさん", "いっぱい", "それぞれ", "お互い",
    "あるいは", "もしくは", "それでは", "それでも", "そのため", "ところが",
    "ところで", "なぜなら", "たとえば", "もちろん", "ちなみに", "いまだに",
    "すこしずつ", "だんだん", "どんどん", "ぜんぜん", "まったく", "けっこう",
    "そのまま", "このまま", "あのまま",
    "だから", "だけど", "それで", "そして", "ただし", "しかし", "しかも",
    "さらに", "つまり", "あえて", "いっそ", "むしろ", "かなり", "とても",
    "すごく", "ちょっと", "もっと", "ずっと", "きっと", "やっと", "そっと",
    "ぐっと", "あまり", "わずか", "すべて", "みんな", "まとめ", "やはり",
    "つかみ", "つまみ", "かぶせ", "こちら", "そちら", "あちら", "どちら",
    "こっち", "そっち", "あっち", "どっち", "あそこ", "こんな", "そんな",
    "あんな", "どんな", "これ", "それ", "あれ", "どれ", "この", "その",
    "あの", "どの", "ここ", "そこ", "ただ", "でも", "また", "あと",
    "もう", "まだ", "すぐ", "まず", "よく", "より", "なぜ", "どう",
    "どこ", "いつ", "だれ", "なに", "なん", "もし", "いま", "ほか",
    "ある", "ない", "いる", "いい", "よい", "すごい", "はやい", "おそい",
    "やすい", "たかい", "おおきい", "ちいさい", "つよい", "よわい",
    "かるい", "おもい", "ながい", "みじかい", "ひろい", "せまい",
    "かたい", "やわらかい", "あつい", "うすい", "まるい", "ひくい",
    "おおい", "すくない", "ちがう", "おなじ", "できる", "わかる",
    "かわる", "つかう", "えらぶ", "さがす", "みつか", "みつけ",
    "ためす", "かえる", "あげる", "さげる", "ふえる", "へる",
    "する", "して", "した", "しな", "なる", "なっ", "なり",
    "やる", "みる", "いく", "くる", "もつ", "とる",
    "だす", "いれる", "でる", "はいる", "あう", "つく", "とまる",
    "すべる", "うごく", "あたる", "はずす", "ねらう", "おす", "ひく",
    "にぎる", "はなす", "きく", "いう", "おもう", "かんじる",
    "なれる", "つかれる", "いたむ", "こわれる", "きえる", "のこる",
    "つづく", "はじまる", "おわる", "のびる", "おちる", "あがる", "さがる",
    "やり込", "やら",
)

# 9文字以上の長い複合カタカナ語の安全な語境界（1行に収まらないときのみ使用）
_KNOWN_KATAKANA_COMPOUNDS: tuple[tuple[str, str], ...] = (
    ("ガラス", "マウスパッド"),
    ("コントロール", "マウスパッド"),
    ("スピード", "マウスパッド"),
    ("バランス", "マウスパッド"),
    ("ゲーミング", "マウスパッド"),
    ("ワイヤレス", "マウス"),
    ("ゲーミング", "マウス"),
    ("センサー", "ローテーション"),
    ("ワイド", "トラッキング"),
    ("ターゲット", "スイッチング"),
    ("ストレイフ", "トラッキング"),
    ("リアクティブ", "トラッキング"),
    ("コントロール", "トラッキング"),
    ("スタティック", "クリッキング"),
    ("ダイナミック", "クリッキング"),
    ("トラッキング", "エイム"),
    ("マイクロ", "フリック"),
    ("アンダー", "フリック"),
    ("スコア", "アタック"),
    ("スコア", "ガチャ"),
    ("フィンガー", "チップ"),
    ("サード", "パーティ"),
    ("プレイ", "スタイル"),
    ("エイム", "トレーナー"),
)

# 英語製品名で直前のブランド/モデル名と強く結びつく短いサフィックス・型番トークン
_ENGLISH_MODEL_SUFFIXES = frozenset({
    "pro", "max", "mini", "air", "plus", "ultra", "lite", "super", "zero",
    "ace", "dex", "se", "se+", "v2", "v3", "v4", "8k", "4k", "2k", "1k",
    "soft", "mid", "xsoft", "firm", "type", "s", "x", "xl", "l", "m",
    "2", "3", "4", "2.0", "3.0", "35k", "dots", "pad", "glass", "gear",
    "studio", "gaming", "edition", "series", "master", "complete",
    "m6", "m9", "a7", "g9", "e1", "x3", "hyperspeed",
})
# 英語フレーズ内の区切り語（vs, and, or 等は自然な切れ目）
_ENGLISH_CONJUNCTIONS = frozenset({"vs", "vs.", "and", "or", "&", "×"})

# 英語ブランド名＋日本語モデル名（間のスペースで切らない）
_BRAND_BEFORE_JA_MODEL = frozenset({
    "artisan", "zowie", "vaxee", "pulsar", "razer", "logicool", "logitech",
    "lamzu", "wallhack", "wlmouse", "x-raypad", "endgame", "atk",
})


def _classify_telop_chars(text: str) -> list[str]:
    """
    テキスト各文字を文字種クラスに分類する。
    長音符 `ー` は直前の文字種（カタカナ or ひらがな）を引き継ぐ。
    """
    classes: list[str] = []
    for ch in text:
        if ch.isspace():
            classes.append("SPACE")
        elif ch.isascii():
            if ch.isalnum():
                classes.append("ASCII")
            elif ch in _TELOP_OPEN_TO_CLOSE:
                classes.append("OPEN_BR")
            elif ch in _TELOP_CLOSE_BRACKETS:
                classes.append("CLOSE_BR")
            elif ch in "!?|:":
                classes.append("STRONG_PUNCT")
            elif ch in ",":
                classes.append("WEAK_PUNCT")
            else:
                classes.append("ASCII_SYM")
        elif ch in _TELOP_OPEN_TO_CLOSE:
            classes.append("OPEN_BR")
        elif ch in _TELOP_CLOSE_BRACKETS:
            classes.append("CLOSE_BR")
        elif ch in _TELOP_STRONG_PUNCT:
            classes.append("STRONG_PUNCT")
        elif ch in "、，・":
            classes.append("WEAK_PUNCT")
        elif ch == "ー":
            if classes and classes[-1] in ("KATA", "HIRA"):
                classes.append(classes[-1])
            else:
                classes.append("KATA")
        else:
            code = ord(ch)
            if 0x3041 <= code <= 0x3096:
                classes.append("HIRA")
            elif 0x30A1 <= code <= 0x30FA:
                classes.append("KATA")
            elif (0x4E00 <= code <= 0x9FFF) or ch in "々〆":
                classes.append("KANJI")
            else:
                classes.append("OTHER")
    return classes


def _compute_telop_break_costs(text: str, hard_max: float) -> list[float]:
    """
    テキスト `text` の各境界インデックス `i` (1 <= i < len(text)) について、
    そこで改行する場合の不自然さコスト（低いほど自然な切れ目）を算出する。
    """
    n = len(text)
    costs = [900.0] * (n + 1)
    costs[0] = 0.0
    costs[n] = 0.0
    if n <= 1:
        return costs

    classes = _classify_telop_chars(text)

    # 1. 事前スキャン: ひらがな不可分スパン（複合助詞・補助動詞・慣用句等）の内部位置をマーク
    protected_hira_cuts: set[int] = set()
    for span in _HIRA_UNBREAKABLE_SPANS:
        start = 0
        slen = len(span)
        while True:
            pos = text.find(span, start)
            if pos == -1:
                break
            for k in range(pos + 1, pos + slen):
                protected_hira_cuts.add(k)
            start = pos + 1

    # 2. 事前スキャン: 括弧ペアの内部位置にペナルティを集計（1行に収まる短い括弧は割らない）
    bracket_inner_penalty = [0.0] * (n + 1)
    open_stack: list[tuple[str, int]] = []
    for idx, ch in enumerate(text):
        if ch in _TELOP_OPEN_TO_CLOSE:
            open_stack.append((_TELOP_OPEN_TO_CLOSE[ch], idx))
        elif ch in _TELOP_CLOSE_BRACKETS and open_stack:
            for s_idx in range(len(open_stack) - 1, -1, -1):
                if open_stack[s_idx][0] == ch:
                    _, open_pos = open_stack.pop(s_idx)
                    span_w = _visual_len(text[open_pos : idx + 1])
                    if span_w <= hard_max * 0.78:
                        pen = 420.0
                    elif span_w <= hard_max * 0.94:
                        pen = 220.0
                    else:
                        pen = 25.0
                    for k in range(open_pos + 1, idx + 1):
                        bracket_inner_penalty[k] += pen
                    break

    # 3. 事前スキャン: 数値（アラビア数字・漢数字）+ 単位/助数詞 および `ヶ/ヵ` 連続を保護
    protected_unit_cuts: set[int] = set()
    for m in re.finditer(r"(?:\d+(?:\.\d+)?(?:[〜～\-]\d+(?:\.\d+)?)?)", text):
        end_pos = m.end()
        for k in range(m.start() + 1, end_pos):
            protected_unit_cuts.add(k)
        tail = text[end_pos:]
        for unit in _NUMERIC_UNIT_PREFIXES:
            if tail.startswith(unit):
                for k in range(end_pos, min(n, end_pos + len(unit))):
                    protected_unit_cuts.add(k)
                break
    # 漢数字・疑問数詞 + 単位（数ヶ月・数週間・何時間・毎日・一発 等）および ヶ/ヵ + 月/所
    for m in re.finditer(r"[数一二三四五六七八九十何毎]+(?:ヶ月|か月|ヵ月|週間|時間|日間|年間|分|秒|回|個|本|枚|件|人|倍|日|年|発|度)", text):
        for k in range(m.start() + 1, m.end()):
            protected_unit_cuts.add(k)
    for m in re.finditer(r"[ヶヵ][月所個]", text):
        for k in range(m.start() + 1, m.end()):
            protected_unit_cuts.add(k)

    # 4. 事前スキャン: 既知の長複合カタカナ語境界をマーク
    kata_compound_cuts: set[int] = set()
    for left_k, right_k in _KNOWN_KATAKANA_COMPOUNDS:
        comb = left_k + right_k
        start = 0
        while True:
            pos = text.find(comb, start)
            if pos == -1:
                break
            kata_compound_cuts.add(pos + len(left_k))
            start = pos + 1

    # 5. 事前スキャン: 単語内部のASCII連続（KovaaK's, SP-004, K/D, SE+, cm/360 等）を保護
    protected_ascii_cuts: set[int] = set()
    for m in re.finditer(r"[A-Za-z0-9]+(?:['’\-\._+][A-Za-z0-9]+)*\+?", text):
        for k in range(m.start() + 1, m.end()):
            protected_ascii_cuts.add(k)
    for m in re.finditer(r"[A-Za-z0-9]{1,4}/[A-Za-z0-9]{1,4}", text):
        for k in range(m.start() + 1, m.end()):
            protected_ascii_cuts.add(k)

    # 6. 各境界 i のベースコストを計算
    for i in range(1, n):
        lc = text[i - 1]
        rc = text[i]
        lcls = classes[i - 1]
        rcls = classes[i]

        # --- 最優先: 絶対禁則・単語途中保護 ---
        if rc in _TELOP_LEADING_FORBIDDEN:
            costs[i] = 30000.0
            continue
        if lc in _TELOP_TRAILING_FORBIDDEN:
            costs[i] = 30000.0
            continue
        if lc in _TELOP_REPEAT_PUNCT and rc in _TELOP_REPEAT_PUNCT:
            costs[i] = 30000.0
            continue
        if i in protected_ascii_cuts or i in protected_unit_cuts:
            costs[i] = 24000.0
            continue

        base = 900.0

        # --- 空白（半角/全角スペース）の直後 ---
        if lcls == "SPACE":
            left_sub = text[:i].rstrip()
            right_sub = text[i:].lstrip()
            if not left_sub or not right_sub:
                costs[i] = 30000.0
                continue
            prev_ch = left_sub[-1]
            next_ch = right_sub[0]
            m_prev = re.search(r"[A-Za-z0-9\-\.\+&×]+$", left_sub)
            m_next = re.match(r"[A-Za-z0-9\-\.\+&×]+", right_sub)
            prev_tok = (m_prev.group(0) if m_prev else "").lower()
            next_tok = (m_next.group(0) if m_next else "").lower()

            if prev_tok in _ENGLISH_CONJUNCTIONS:
                # `... vs | ATK ...` や `A & | B` は自然なフレーズ境界
                base = 24.0
            elif next_tok in _ENGLISH_CONJUNCTIONS:
                base = 42.0
            elif prev_ch.isascii() and prev_ch.isalnum() and next_ch.isascii() and next_ch.isalnum():
                # 英語製品名・型番の内部スペース
                # 末尾の短い数字/型番/サフィックス直前（SUPERLIGHT | 2, Saturn | Pro, OP1 | 8k）は強く保護
                if next_tok in _ENGLISH_MODEL_SUFFIXES or (len(next_tok) <= 2 and any(c.isdigit() for c in next_tok)):
                    base = 560.0
                elif len(prev_tok) <= 2 or prev_tok in _BRAND_BEFORE_JA_MODEL:
                    base = 260.0
                else:
                    base = 200.0
            elif prev_ch.isascii() and prev_ch.isalnum():
                # `ARTISAN 飛燕` のような「英語ブランド名 + 日本語モデル名」は繋ぐ
                if prev_tok in _BRAND_BEFORE_JA_MODEL:
                    base = 280.0
                else:
                    base = 16.0
            else:
                base = 10.0
            costs[i] = base + bracket_inner_penalty[i]
            continue

        if rcls == "SPACE":
            costs[i] = 15000.0
            continue

        # --- 句読点・文末記号・区切り記号の直後 ---
        if lcls == "STRONG_PUNCT":
            if rc in _TELOP_CLOSE_BRACKETS:
                base = 30000.0
            elif any(text[i:].startswith(p) for p in ("って", "と", "なんて", "なの")):
                base = 800.0
            elif lc in "。！？!?":
                # 文の完全な切れ目は最優先ボーナス
                base = -16.0
            else:
                base = -4.0
        elif lcls == "WEAK_PUNCT":
            base = 0.0 if lc in "、，" else 24.0
        elif lc == "…":
            base = 0.0
        elif lc == "/":
            base = 22.0

        # --- 閉じ括弧の直後 ---
        elif lcls == "CLOSE_BR":
            if any(text[i:].startswith(p) for p in _POST_BRACKET_PARTICLES):
                base = 1500.0
            else:
                base = 4.0

        # --- 開き括弧の直前 ---
        elif rcls == "OPEN_BR":
            if lcls == "HIRA":
                base = 6.0
            elif rc in "（(":
                base = 65.0
            else:
                base = 18.0

        # --- ひらがな → 自立語（漢字・カタカナ・英数字）: 日本語の最良文節境界 ---
        elif lcls == "HIRA" and rcls in ("KANJI", "KATA", "ASCII"):
            left_hira_match = re.search(r"[\u3041-\u3096]+$", text[:i])
            left_hira = left_hira_match.group(0) if left_hira_match else ""
            is_hira_prefix = (
                left_hira in _HIRA_PREFIXES
                and (i - len(left_hira) == 0 or classes[i - len(left_hira) - 1] not in ("KANJI", "KATA", "ASCII"))
            )
            is_compound_tail = rcls == "KANJI" and any(text[i:].startswith(t) for t in _COMPOUND_TAIL_KANJI)
            # `気になる` のような「助詞 + 気 + になる」は自立語なので接尾漢字扱いしない
            is_1char_suffix = (
                rcls == "KANJI"
                and rc in _KANJI_ATTACH_PREV_SUFFIX
                and rc != "気"
                and (i + 1 == n or classes[i + 1] != "KANJI")
            )
            if is_hira_prefix or is_compound_tail or is_1char_suffix:
                base = 620.0
            elif any(text[:i].endswith(ce) for ce in _HIRA_CLAUSE_ENDS):
                base = 8.0
            elif lc in _HIRA_SINGLE_PARTICLES:
                base = 12.0
            elif any(text[:i].endswith(dem) for dem in ("この", "その", "あの", "どの", "こんな", "そんな", "あんな", "どんな")):
                base = 42.0
            elif lc in "とて":
                base = 18.0
            elif lc == "の":
                # 連体助詞 `の` は格助詞（はがをにで）より優先度を下げ、修飾対象と離れにくくする
                base = 30.0
            elif lc in "いな":
                # 形容詞・形容動詞の連体形（良い/悪い/遅い/シンプルな + 名詞）はなるべく名詞と繋ぐ
                base = 34.0
            else:
                base = 24.0

        # --- ひらがな → ひらがな（語途中分断を徹底排除し、明確な文節境界のみ許可） ---
        elif lcls == "HIRA" and rcls == "HIRA":
            if i in protected_hira_cuts:
                base = 950.0
            else:
                tail = text[i:]
                head = text[:i]
                starts_content = any(tail.startswith(cw) for cw in _HIRA_CONTENT_STARTS)
                ends_clause = any(head.endswith(ce) for ce in _HIRA_CLAUSE_ENDS)
                ends_particle_after_stem = (
                    lc in _HIRA_SINGLE_PARTICLES
                    and i >= 2
                    and classes[i - 2] in ("KANJI", "KATA", "ASCII", "CLOSE_BR")
                )
                if ends_clause and starts_content:
                    base = 14.0
                elif lc == "ば" and starts_content:
                    # 仮定形（選べば・使えば・挟めば 等）の直後に自立語が続く場合
                    base = 14.0
                elif ends_particle_after_stem and starts_content:
                    base = 18.0
                elif lc in "のとて" and i >= 2 and classes[i - 2] in ("KANJI", "KATA", "ASCII", "CLOSE_BR") and starts_content:
                    base = 24.0
                elif ends_clause and rc not in "はがをにでとものへやねよなだっしかてばうんら":
                    base = 28.0
                elif lc in _HIRA_SINGLE_PARTICLES and starts_content:
                    base = 24.0
                else:
                    base = 950.0

        # --- 自立語（漢字・カタカナ・英数字） → ひらがな（送り仮名・助詞は原則切らない） ---
        elif lcls in ("KANJI", "KATA", "ASCII") and rcls == "HIRA":
            tail = text[i:]
            standalone_hira = (
                "おすすめ", "まとめ", "やっぱり", "やはり", "しかも", "しかし",
                "ただし", "さらに", "つまり", "ちなみに", "そもそも", "とにかく",
                "どれくらい", "どういう", "どうして", "なぜ", "どこ", "いつ",
                "これ", "それ", "あれ", "どれ", "この", "その", "あの", "どの",
                "ここ", "そこ", "もっと", "とても", "かなり", "すごく", "ちょっと",
                "しっかり", "ちゃんと", "あえて", "いっそ", "みんな",
            )
            if any(tail.startswith(w) for w in standalone_hira) and not (i in protected_hira_cuts):
                base = 52.0
            else:
                base = 1400.0

        # --- カタカナ → カタカナ（原則切らない。長複合カタカナ語の既知境界のみ許可） ---
        elif lcls == "KATA" and rcls == "KATA":
            if i in kata_compound_cuts:
                base = 140.0
            else:
                base = 1000.0

        # --- 漢字 → 漢字（熟語を保護。限られた接尾漢字直後かつ後続が接尾漢字でない場合のみ許可） ---
        elif lcls == "KANJI" and rcls == "KANJI":
            if (
                lc in _KANJI_BREAK_AFTER_SUFFIX
                and rc not in _KANJI_ATTACH_PREV_SUFFIX
                and i >= 2
                and classes[i - 2] in ("KANJI", "KATA", "ASCII")
            ):
                base = 64.0
            else:
                base = 880.0

        # --- 異種自立語同士（漢字 ↔ カタカナ ↔ 英数字: 複合名詞なので文節境界より高コスト） ---
        elif lcls == "KANJI" and rcls in ("KATA", "ASCII"):
            if lc == "対" and i >= 2 and classes[i - 2] in ("ASCII", "KATA"):
                # `35K対Logicool` のような製品比較の「対」直後は自然な区切り
                base = 18.0
            elif lc in _KANJI_BREAK_AFTER_SUFFIX:
                base = 34.0
            elif lc in _PREFIX_KANJI_1 and (i == 1 or classes[i - 2] != "KANJI"):
                base = 260.0
            else:
                base = 96.0
        elif lcls == "KATA" and rcls in ("KANJI", "ASCII"):
            if rcls == "KANJI" and rc in _KANJI_ATTACH_PREV_SUFFIX and (i + 1 == n or classes[i + 1] != "KANJI"):
                base = 320.0
            else:
                base = 105.0
        elif lcls == "ASCII" and rcls in ("KANJI", "KATA"):
            if rcls == "KANJI" and rc in _KANJI_ATTACH_PREV_SUFFIX and (i + 1 == n or classes[i + 1] != "KANJI"):
                base = 320.0
            else:
                base = 96.0
        else:
            base = 80.0

        costs[i] = base + bracket_inner_penalty[i]

    return costs


def _is_sentence_end_at(text: str, idx: int) -> bool:
    """位置 `idx` の直前が文末記号（。！？!?）で完結しているかを判定する。"""
    if idx <= 0 or idx > len(text):
        return False
    prev = text[:idx].rstrip()
    return bool(prev) and prev[-1] in "。！？!?｜|：:"


def wrap_japanese_telop(text: str, max_chars: int = 13) -> str:
    """
    日本語テロップ向けに自然な文節・語境界で折り返し、ASS改行コード (`\\N`) を挿入する。
    - `Yu Gothic UI` の実描画比率に基づく視覚幅（全角漢字=1.00 / かな=0.82 / 半角英数=0.52〜0.64）を使用
    - 文節認識（ひらがな→自立語、複合助詞・補助動詞保護、カタカナ語・漢字熟語保護、
      英語製品名・型番保護、括弧ペア非分断、行頭/行末禁則処理）で境界コストを算出
    - 動的計画法（DP）で文章全体の行数・行幅バランス・切れ目の自然さを同時最適化する
    """
    clean = re.sub(r"\s+", " ", text.strip())
    if not clean:
        return ""

    # 実測ベースの視覚幅に対する 1行許容幅・ソフト上限・ハード上限
    single_line_max = max_chars * 1.08
    soft_max = max_chars * 1.04
    hard_max = max_chars * 1.18

    # 累積幅配列（O(1) で任意区間の視覚幅を取得する）
    n = len(clean)
    prefix_w = [0.0] * (n + 1)
    for idx, ch in enumerate(clean):
        prefix_w[idx + 1] = prefix_w[idx] + _char_visual_width(ch)

    total_w = prefix_w[n]
    if total_w <= single_line_max:
        return clean

    break_costs = _compute_telop_break_costs(clean, hard_max)

    def _seg_width(a: int, b: int) -> float:
        # 行頭・行末の空白はトリムされるため、その分の幅を除いた実表示幅を返す
        while a < b and clean[a] == " ":
            a += 1
        while b > a and clean[b - 1] == " ":
            b -= 1
        return prefix_w[b] - prefix_w[a]

    def _solve_for_k(k_lines: int, cur_hard_max: float) -> tuple[float, list[int]] | None:
        ideal_w = total_w / float(k_lines)
        inf = 1e18
        dp = [[inf] * (n + 1) for _ in range(k_lines + 1)]
        prev_pos = [[-1] * (n + 1) for _ in range(k_lines + 1)]
        dp[0][0] = 0.0

        for ln in range(1, k_lines + 1):
            is_last_line = ln == k_lines
            start_candidates = [0] if ln == 1 else [p for p in range(1, n) if dp[ln - 1][p] < inf]
            if not start_candidates:
                return None

            for p in start_candidates:
                base_cost = dp[ln - 1][p]
                end_range = (n,) if is_last_line else range(p + 1, n)
                for q in end_range:
                    w = _seg_width(p, q)
                    if w <= 0.0:
                        continue
                    if w > cur_hard_max:
                        if not is_last_line:
                            break
                        continue

                    seg_cost = 0.0
                    # 1) 切れ目コスト（最終行末は0）
                    if not is_last_line:
                        seg_cost += break_costs[q]
                    # 2) ソフト上限超過ペナルティ
                    if w > soft_max:
                        over = w - soft_max
                        seg_cost += over * over * 20.0 + over * 6.0
                    # 3) 均等バランスペナルティ（文節の自然さを優先しつつ偏りを抑制）
                    diff = w - ideal_w
                    seg_cost += diff * diff * 1.7
                    # 4) 短い孤立行（オーファン）および非文末の極短行ペナルティ
                    if w < 4.2:
                        short = 4.2 - w
                        seg_cost += short * short * 30.0 + 38.0
                    if w < 3.0:
                        seg_cost += 160.0
                    if not is_last_line and w < ideal_w * 0.56 and not _is_sentence_end_at(clean, q):
                        seg_cost += 36.0
                    # 5) 3行以上の中間行だけ極端に短い逆三角形を防ぐ
                    if 1 < ln < k_lines and w < min(5.5, ideal_w * 0.65):
                        seg_cost += 45.0

                    cand = base_cost + seg_cost
                    if cand < dp[ln][q]:
                        dp[ln][q] = cand
                        prev_pos[ln][q] = p

        if dp[k_lines][n] >= inf:
            return None

        cuts: list[int] = []
        cur = n
        for ln in range(k_lines, 0, -1):
            cuts.append(cur)
            cur = prev_pos[ln][cur]
        cuts.append(0)
        cuts.reverse()
        return dp[k_lines][n], cuts

    min_k = max(2, math.ceil(total_w / hard_max))
    max_k = min(n, min_k + 2)
    best_total = 1e18
    best_cuts: list[int] | None = None

    # 行数が1行増えるごとのペナルティ（自然な境界で割るためなら1行増を許容、無駄な増行は抑制）
    extra_line_penalty = 58.0
    for k in range(min_k, max_k + 1):
        res = _solve_for_k(k, hard_max)
        if res is None:
            continue
        cost, cuts = res
        total_score = cost + (k - min_k) * extra_line_penalty
        if total_score < best_total:
            best_total = total_score
            best_cuts = cuts

    # 極端に長い不可分トークン等で解けなかった場合のみハード上限を少し緩めて再探索
    if best_cuts is None:
        relaxed = hard_max * 1.25
        for k in range(min_k, max_k + 2):
            res = _solve_for_k(k, relaxed)
            if res is not None:
                best_cuts = res[1]
                break

    if not best_cuts:
        return clean

    lines = [clean[best_cuts[j] : best_cuts[j + 1]].strip() for j in range(len(best_cuts) - 1)]
    lines = [ln for ln in lines if ln]
    return r"\N".join(lines)


def format_ass_time(seconds: float) -> str:
    """秒数を ASS 字幕フォーマット (H:MM:SS.cc) に変換する。"""
    cs = int(round((seconds % 1) * 100))
    total_sec = int(seconds)
    if cs >= 100:
        total_sec += 1
        cs -= 100
    s = total_sec % 60
    m = (total_sec // 60) % 60
    h = total_sec // 3600
    return f"{h}:{m:02d}:{s:02d}.{cs:02d}"


def format_srt_time(seconds: float) -> str:
    """秒数を SRT 字幕フォーマット (HH:MM:SS,mmm) に変換する（セルフテスト互換用）。"""
    ms = int(round((seconds % 1) * 1000))
    total_sec = int(seconds)
    s = total_sec % 60
    m = (total_sec // 60) % 60
    h = total_sec // 3600
    return f"{h:02d}:{m:02d}:{s:02d},{ms:03d}"


def ensure_default_sound_assets() -> tuple[Path, dict[str, Path]]:
    """
    `assets/se/` および `assets/bgm/` を確認し、ファイルが未配置の場合は
    標準ライブラリの波形合成で耳馴染みの良いデフォルトSE・チルBGMを自動生成する。
    ユーザーが任意の音声ファイルを置いた場合はそちらを優先使用する。
    """
    SE_DIR.mkdir(parents=True, exist_ok=True)
    BGM_DIR.mkdir(parents=True, exist_ok=True)
    sample_rate = 44100

    def _write_wav(path: Path, samples: list[float]) -> None:
        raw = bytearray()
        for s in samples:
            clamped = max(-0.98, min(0.98, s))
            raw.extend(struct.pack("<h", int(clamped * 32767)))
        with wave.open(str(path), "wb") as wf:
            wf.setnchannels(1)
            wf.setsampwidth(2)
            wf.setframerate(sample_rate)
            wf.writeframes(bytes(raw))

    # 1. 効果音ラボの定番SE（「スポッ」= hook.mp3、「パッ」= point.mp3）が未配置なら Referer 付きで自動取得を試みる
    for key, (url, referer) in SOUNDEFFECT_LAB_URLS.items():
        if not any((SE_DIR / f"{key}{ext}").exists() for ext in SE_USER_EXTS):
            target_mp3 = SE_DIR / f"{key}.mp3"
            try:
                req = urllib.request.Request(
                    url,
                    headers={"User-Agent": "Mozilla/5.0", "Referer": referer},
                )
                with urllib.request.urlopen(req, timeout=10) as resp:
                    target_mp3.write_bytes(resp.read())
                print(f"[INFO] 効果音ラボから定番SEを取得しました: {target_mp3}")
            except Exception as exc:
                print(f"[WARN] 効果音ラボからのSE取得をスキップしました ({key}): {exc}")

    # 2. オフライン時用のフォールバック波形生成 (hook.wav = スポッ風バブルポップ / point.wav = パッ風ポップ)
    hook_path = SE_DIR / "hook.wav"
    if not any((SE_DIR / f"hook{ext}").exists() for ext in SE_USER_EXTS):
        dur = 0.16
        n = int(sample_rate * dur)
        buf: list[float] = []
        phase = 0.0
        for i in range(n):
            t = i / sample_rate
            # 「スポッ」に近い急激なピッチアップ (240Hz -> 980Hz)
            freq = 240.0 + 740.0 * ((t / dur) ** 1.7)
            phase += 2 * math.pi * freq / sample_rate
            env = math.sin(math.pi * min(1.0, t / dur)) * math.exp(-t * 9.0)
            buf.append(math.sin(phase) * env * 0.85)
        _write_wav(hook_path, buf)

    point_path = SE_DIR / "point.wav"
    if not any((SE_DIR / f"point{ext}").exists() for ext in SE_USER_EXTS):
        dur = 0.11
        n = int(sample_rate * dur)
        buf = []
        phase = 0.0
        for i in range(n):
            t = i / sample_rate
            # 「パッ」に近い歯切れの良いショートポップ (520Hz -> 1040Hz)
            freq = 520.0 + 520.0 * (t / dur)
            phase += 2 * math.pi * freq / sample_rate
            env = math.exp(-t * 28.0) * min(1.0, t * 500.0)
            buf.append((math.sin(phase) + 0.3 * math.sin(phase * 2.0)) * env * 0.80)
        _write_wav(point_path, buf)

    # 3. BGM: `assets/bgm/` 内のユーザー配置ファイルを最優先（.wav 優先・更新日時が新しい順）し、無ければ Lo-Fi チルシンセループを生成
    bgm_candidates: list[Path] = []
    for ext in ("*.wav", "*.mp3", "*.m4a", "*.ogg"):
        for p in sorted(BGM_DIR.glob(ext)):
            if p.name != "default_chill_loop.wav":
                bgm_candidates.append(p)
    bgm_candidates.sort(key=lambda p: (p.suffix.lower() == ".wav", p.stat().st_mtime), reverse=True)

    if bgm_candidates:
        bgm_path = bgm_candidates[0]
        print(f"[INFO] BGMを使用します: {bgm_path}")
    else:
        bgm_path = BGM_DIR / "default_chill_loop.wav"
        # 16秒（4小節・BPM 90）のローファイ・エレクトリックピアノ風コードループ
        # Voices (200Hz〜1.5kHz) を邪魔しないウォームなローパス風倍音構成
        chords = [
            (220.00, 261.63, 329.63, 392.00),  # Am7
            (174.61, 220.00, 261.63, 349.23),  # Fmaj7
            (196.00, 246.94, 293.66, 392.00),  # G6
            (164.81, 196.00, 246.94, 329.63),  # Em7
        ]
        bar_sec = 3.2
        total_bgm_sec = bar_sec * len(chords)
        n_total = int(sample_rate * total_bgm_sec)
        bgm_buf: list[float] = []
        beat_sec = bar_sec / 4.0
        for i in range(n_total):
            t = i / sample_rate
            bar_idx = min(len(chords) - 1, int(t // bar_sec))
            bar_t = t % bar_sec
            beat_t = t % beat_sec
            chord = chords[bar_idx]

            # コードパッド（ゆっくり減衰するエレピ風）
            pad_env = math.exp(-bar_t * 0.55) * min(1.0, bar_t * 25.0)
            # ループ境界のクリック防止フェード
            if bar_t > bar_sec - 0.06:
                pad_env *= max(0.0, (bar_sec - bar_t) / 0.06)
            pad = sum(math.sin(2 * math.pi * f * t) for f in chord) * 0.16 * pad_env

            # ルートベース音（1拍目と3拍目後半）
            bass_freq = chord[0] * 0.5
            bass_env = math.exp(-beat_t * 4.5) * min(1.0, beat_t * 80.0)
            bass = math.sin(2 * math.pi * bass_freq * t) * 0.24 * bass_env

            # 軽いアルペジオパルス（8分音符）
            arp_step = int((bar_t / (beat_sec * 0.5)) % 4)
            arp_t = bar_t % (beat_sec * 0.5)
            arp_env = math.exp(-arp_t * 14.0) * min(1.0, arp_t * 150.0)
            arp = math.sin(2 * math.pi * (chord[arp_step] * 2.0) * t) * 0.07 * arp_env

            bgm_buf.append(pad + bass + arp)
        _write_wav(bgm_path, bgm_buf)

    se_defaults = {
        "hook": hook_path,
        "point": point_path,
    }
    # ユーザーが `assets/se/hook.mp3` 等を置いていればそちらを優先し、44.1kHz/モノラル/16bit WAV に正規化して使う
    se_resolved = {key: _resolve_se_file(key, default) for key, default in se_defaults.items()}
    return bgm_path, se_resolved


def _resolve_se_file(key: str, default_path: Path) -> Path:
    """
    `assets/se/<key>.<拡張子>` のユーザー配置ファイルを探し、見つかれば FFmpeg で
    44.1kHz・モノラル・16bit WAV（`assets/se/_converted/<key>.wav`）に変換して返す。
    mp3 以外の 24bit WAV 等も SE トラック合成で確実に読めるよう、常に正規化を通す。
    """
    src: Path | None = None
    for ext in SE_USER_EXTS:
        cand = SE_DIR / f"{key}{ext}"
        if cand.exists():
            src = cand
            break
    if src is None:
        src = default_path

    out = SE_DIR / "_converted" / f"{key}.wav"
    out.parent.mkdir(parents=True, exist_ok=True)
    # 変換済みファイルが元ファイルより新しければ再変換しない
    if out.exists() and out.stat().st_mtime >= src.stat().st_mtime:
        return out
    try:
        subprocess.run(
            ["ffmpeg", "-y", "-loglevel", "error", "-i", str(src),
             "-ac", "1", "-ar", "44100", "-sample_fmt", "s16", str(out)],
            check=True,
        )
        if src != default_path:
            print(f"[INFO] カスタムSEを使用します: {src}")
        return out
    except (subprocess.CalledProcessError, FileNotFoundError) as exc:
        print(f"[WARN] SE ファイルの変換に失敗したためデフォルトSEを使用します ({src}): {exc}")
        return default_path


def _read_wav_mono_float(path: Path, target_sr: int = 44100) -> list[float]:
    """WAVファイルを読み込み、target_sr のモノラル float 配列 (-1.0..1.0) に変換する。"""
    with wave.open(str(path), "rb") as wf:
        n_ch = wf.getnchannels()
        sampwidth = wf.getsampwidth()
        sr = wf.getframerate()
        n_frames = wf.getnframes()
        raw = wf.readframes(n_frames)

    if sampwidth == 2:
        fmt = f"<{n_frames * n_ch}h"
        ints = struct.unpack(fmt, raw)
        floats = [ints[i] / 32768.0 for i in range(0, len(ints), n_ch)]
    else:
        return []

    if sr != target_sr and floats:
        # 簡易線形リサンプリング
        ratio = sr / float(target_sr)
        out_len = int(len(floats) / ratio)
        resampled: list[float] = []
        for i in range(out_len):
            src_pos = i * ratio
            idx = int(src_pos)
            frac = src_pos - idx
            if idx + 1 < len(floats):
                resampled.append(floats[idx] * (1.0 - frac) + floats[idx + 1] * frac)
            else:
                resampled.append(floats[idx])
        floats = resampled

    # 素材ごとの録音レベル差（peak 0.4〜0.5等）を揃えるためピーク 0.90 に正規化
    peak = max((abs(v) for v in floats), default=0.0)
    if peak > 0.01:
        scale = 0.90 / peak
        floats = [v * scale for v in floats]
    return floats


def build_se_track_wav(
    timed_lines: list[dict[str, Any]],
    total_sec: float,
    se_paths: dict[str, Path],
    out_wav: Path,
) -> None:
    """
    動画全体の尺に合わせた効果音（SE）トラック WAV を生成する。
    - 動画の先頭 (0秒): hook（冒頭フック音「スポッ」）
    - 重要キーワード（結論・原因・最大・おすすめ・ただし等）を含む解説行の開始時: point（強調音「パッ」）
    - 掛け合いのテンポを崩さないよう、話者交代時にはSEを鳴らさない
    """
    sr = 44100
    total_samples = int(total_sec * sr) + sr
    track = [0.0] * total_samples

    se_samples = {k: _read_wav_mono_float(p, sr) for k, p in se_paths.items()}
    point_keywords = ("結論", "原因", "最大", "重要", "大事", "おすすめ", "ただし", "注意", "解決", "無難")

    # ラスト2セリフ開始時（黄色CTA座布団がポップアップする瞬間）のインデックス
    cta_trigger_idx = max(1, len(timed_lines) - 2)

    for idx, item in enumerate(timed_lines):
        start_idx = max(0, int(item["start"] * sr))
        text = item.get("text", "")

        if idx == 0:
            # 冒頭フック「スポッ」は動画の先頭 (0秒) でやや控えめに鳴らす
            start_idx = 0
            chosen = se_samples.get("hook", [])
            gain = 0.48
        elif (
            idx == cta_trigger_idx
            or idx == len(timed_lines) - 1
            or any(kw in text for kw in point_keywords)
        ):
            # 重要キーワード行およびラスト2行目の黄色CTA座布団ポップアップ表示時に「パッ」を鳴らす
            chosen = se_samples.get("point", [])
            gain = 0.82
        else:
            chosen = []
            gain = 0.0

        for offset, val in enumerate(chosen):
            pos = start_idx + offset
            if pos < total_samples:
                track[pos] += val * gain

    raw = bytearray()
    for s in track[: int(total_sec * sr)]:
        clamped = max(-0.98, min(0.98, s))
        raw.extend(struct.pack("<h", int(clamped * 32767)))

    with wave.open(str(out_wav), "wb") as wf:
        wf.setnchannels(1)
        wf.setsampwidth(2)
        wf.setframerate(sr)
        wf.writeframes(bytes(raw))


def get_video_duration(video_path: Path) -> float:
    """ffprobe を使って動画の総再生秒数を取得する。取得失敗時は 0.0 を返す。"""
    if not shutil.which("ffprobe"):
        return 0.0
    try:
        res = subprocess.run(
            [
                "ffprobe",
                "-v",
                "error",
                "-show_entries",
                "format=duration",
                "-of",
                "csv=p=0",
                str(video_path),
            ],
            capture_output=True,
            text=True,
            check=True,
        )
        return float(res.stdout.strip())
    except Exception:
        return 0.0


def _find_voicevox_engine_exe() -> Path | None:
    """Windows 環境でインストール済みの VOICEVOX Engine (`run.exe`) を自動検索する。"""
    candidates: list[Path] = []
    local_app = os.environ.get("LOCALAPPDATA", "")
    if local_app:
        candidates.append(Path(local_app) / "Programs" / "VOICEVOX" / "vv-engine" / "run.exe")
        candidates.append(Path(local_app) / "Programs" / "VOICEVOX" / "run.exe")
    candidates.append(Path(r"C:\Program Files\VOICEVOX\vv-engine\run.exe"))
    for c in candidates:
        if c.exists():
            return c
    return None


def check_prerequisites(base_url: str = VOICEVOX_URL) -> bool:
    """FFmpeg と VOICEVOX Engine の起動状態を事前チェックし、未起動なら自動起動を試みる。"""
    if not shutil.which("ffmpeg"):
        print(
            "[ERROR] ffmpeg が見つかりません。コマンドプロンプトで `winget install Gyan.FFmpeg` 等を実行し、PATH を通してください。",
            file=sys.stderr,
        )
        return False

    try:
        with urllib.request.urlopen(f"{base_url}/version", timeout=3) as resp:
            version = resp.read().decode("utf-8").strip().strip('"')
            print(f"[INFO] VOICEVOX Engine 接続OK (version: {version})")
            return True
    except Exception:
        pass

    # 未起動の場合はインストール済みの VOICEVOX Engine を自動でバックグラウンド起動する
    engine_exe = _find_voicevox_engine_exe()
    if engine_exe:
        print(f"[INFO] VOICEVOX Engine を自動起動しています: {engine_exe}")
        subprocess.Popen(
            [str(engine_exe)],
            cwd=str(engine_exe.parent),
            stdout=subprocess.DEVNULL,
            stderr=subprocess.DEVNULL,
        )
        for _ in range(30):
            time.sleep(1.0)
            try:
                with urllib.request.urlopen(f"{base_url}/version", timeout=2) as resp:
                    version = resp.read().decode("utf-8").strip().strip('"')
                    print(f"[INFO] VOICEVOX Engine 自動起動＆接続OK (version: {version})")
                    return True
            except Exception:
                continue

    print(
        f"[ERROR] VOICEVOX Engine ({base_url}) に接続できません。\n"
        "        VOICEVOX アプリを起動した状態で再度 `python make_short.py` を実行してください。",
        file=sys.stderr,
    )
    return False


def synthesize_voicevox(text: str, speaker_id: int, out_wav: Path, base_url: str = VOICEVOX_URL) -> float:
    """VOICEVOX Engine API を叩いてWAV音声を生成し、秒数を返す。"""
    reading_text = to_voicevox_reading(text)
    q_url = f"{base_url}/audio_query?text={urllib.parse.quote(reading_text)}&speaker={speaker_id}"
    req_q = urllib.request.Request(q_url, method="POST")
    with urllib.request.urlopen(req_q, timeout=15) as resp:
        query_json = json.loads(resp.read().decode("utf-8"))

    # ショート動画向けに読み上げ速度をテンポアップ (1.20倍) し、文末の間 (0.10秒) でサクサク進める
    query_json["speedScale"] = VOICE_SPEED_SCALE
    query_json["postPhonemeLength"] = VOICE_POST_PHONEME_LENGTH

    s_url = f"{base_url}/synthesis?speaker={speaker_id}"
    req_s = urllib.request.Request(
        s_url,
        data=json.dumps(query_json).encode("utf-8"),
        headers={"Content-Type": "application/json"},
        method="POST",
    )
    with urllib.request.urlopen(req_s, timeout=30) as resp:
        wav_bytes = resp.read()

    out_wav.write_bytes(wav_bytes)
    with wave.open(str(out_wav), "rb") as wf:
        return wf.getnframes() / float(wf.getframerate())


def _ass_rounded_rect_path(width: int, height: int, radius: int = 24) -> str:
    """ASS ベクター描画 (`\\p1`) 用の角丸矩形パス文字列を返す。"""
    w = width
    h = height
    r = min(radius, w // 2, h // 2)
    return (
        f"m {r} 0 "
        f"l {w - r} 0 "
        f"b {w} 0 {w} 0 {w} {r} "
        f"l {w} {h - r} "
        f"b {w} {h} {w} {h} {w - r} {h} "
        f"l {r} {h} "
        f"b 0 {h} 0 {h} 0 {h - r} "
        f"l 0 {r} "
        f"b 0 0 0 0 {r} 0"
    )


def assign_device_overlays(article: dict[str, Any], timed_lines: list[dict[str, Any]]) -> None:
    """
    記事内の登場デバイス (`article['devices']`) を各セリフ行に紐付ける。
    - セリフ内にデバイス名（または主要トークン）が含まれていればその行に優先割り当て
    - まだ表示されていない注目デバイスがあれば中盤〜後半の解説行に割り当てて画面上部サブ枠でポップアップ紹介する
    """
    devices = article.get("devices") or []
    if not devices or not timed_lines:
        return

    sentiment_label = {
        "positive": "【高評価】",
        "neutral": "【賛否両論】",
        "negative": "【要注意】",
    }
    category_icon = {
        "mouse": "◆",
        "mousepad": "■",
        "skates": "▲",
    }

    formatted_devices: list[dict[str, Any]] = []
    for d in devices:
        name = (d.get("name") or "").strip()
        if not name:
            continue
        cat = d.get("category", "mouse")
        sent = d.get("sentiment", "neutral")
        icon = category_icon.get(cat, "◆")
        s_tag = sentiment_label.get(sent, "【注目】")
        # 長すぎるデバイス名は枠内に綺麗に収まるよう調整
        short_name = re.sub(r"\s*ガラスマウスパッド$", "", name)
        tokens = [
            tok for tok in re.split(r"[\s\-/]+", short_name)
            if len(tok) >= 2 and tok.lower() not in ("pro", "gaming", "gears", "edition", "mouse", "soft")
        ]
        formatted_devices.append({
            "display": f"{icon} 登場デバイス：{short_name} {s_tag}",
            "tokens": tokens,
            "sentiment": sent,
        })

    if not formatted_devices:
        return

    used_indices: set[int] = set()
    # 1. セリフ本文にトークンが含まれる行へ優先マッチ
    for line in timed_lines:
        text_lower = line["text"].lower()
        for d_idx, dev in enumerate(formatted_devices):
            if any(tok.lower() in text_lower for tok in dev["tokens"]):
                line["matched_device"] = dev["display"]
                used_indices.add(d_idx)
                break

    # 2. セリフ内で直接名前が出なかった上位デバイスも、2行目以降の空き行で順番にポップアップ表示
    unused_devs = [d for i, d in enumerate(formatted_devices) if i not in used_indices]
    dev_cursor = 0
    for line_idx, line in enumerate(timed_lines):
        if line_idx == 0 or line_idx == len(timed_lines) - 1:
            continue
        if not line.get("matched_device") and dev_cursor < len(unused_devs):
            line["matched_device"] = unused_devs[dev_cursor]["display"]
            dev_cursor += 1


def trim_outro_script(script: list[dict[str, Any]]) -> list[dict[str, Any]]:
    """
    アウトロ（締めの挨拶・宣伝ボイス）が始まると視聴者が即スワイプ離脱して平均視聴率が落ちるため、
    6行以上ある台本の最終行が定型的な締め挨拶（「みんなも〜」「〜してみるのだ」「プロフのリンク〜」等）である場合は
    その最終行をカットし、本編の有益な結論・注意点（7行目）でスパッと動画を終わらせる（ノー・アウトロ方式）。
    """
    if len(script) < 6:
        return list(script)
    last_text = str(script[-1].get("text") or "").strip()
    outro_markers = (
        "みんなも",
        "試してみて",
        "チェックして",
        "見つけて",
        "体験して",
        "見直すのだ",
        "選ぶのだ",
        "伸ばしていこう",
        "プロフ",
        "リンク",
        "概要欄",
        "続報を待つ",
        "鍛えるのだ",
    )
    if any(m in last_text for m in outro_markers) or len(script) >= 8:
        return list(script[:-1])
    return list(script)


def build_cta_context(all_articles: list[dict[str, Any]]) -> tuple[dict[str, int], dict[str, dict[str, Any]]]:
    """
    Webサイト側（pipeline.py）と同一のルールで記事番号マップ（#01〜#N）と
    デバイス別まとめハブ辞書（3スレッド以上登場）を算出する。
    """
    published = [a for a in all_articles if a.get("status") == "published"]
    if not published and all_articles:
        published = list(all_articles)
    published.sort(key=lambda a: a.get("created_at", ""), reverse=True)
    total_pub = len(published)
    art_num_map: dict[str, int] = {
        str(a.get("id") or ""): total_pub - i
        for i, a in enumerate(published)
        if a.get("id")
    }
    device_hub_by_key: dict[str, dict[str, Any]] = {}
    try:
        import pipeline
        _, device_hub_by_key = pipeline.aggregate_device_hubs(published)
    except Exception:
        device_hub_by_key = {}
    return art_num_map, device_hub_by_key


def resolve_article_cta_info(
    article: dict[str, Any],
    art_num_map: dict[str, int],
    device_hub_by_key: dict[str, dict[str, Any]],
) -> dict[str, Any]:
    """1記事分の誘導看板・YouTube概要欄用の記事番号および関連デバイスハブ情報を解決する。"""
    aid = str(article.get("id") or "")
    art_num = art_num_map.get(aid)
    matched_hubs: list[dict[str, Any]] = []
    seen_slugs: set[str] = set()
    try:
        import pipeline
        canon_fn = pipeline._canonical_device_key
    except Exception:
        canon_fn = lambda s: re.sub(r"\s+", " ", str(s or "")).strip().lower()

    for dev in article.get("devices") or []:
        d_name = str(dev.get("name") or "").strip()
        if not d_name:
            continue
        hub = device_hub_by_key.get(canon_fn(d_name))
        if hub and hub["slug"] not in seen_slugs:
            seen_slugs.add(hub["slug"])
            matched_hubs.append(hub)

    matched_hubs.sort(key=lambda h: (int(h.get("mentions", 0)), int(h.get("positive", 0))), reverse=True)
    top_hub = matched_hubs[0] if matched_hubs else None
    hub_links = [
        {"name": h["name"], "slug": h["slug"], "mentions": int(h.get("mentions", 0))}
        for h in matched_hubs[:2]
    ]
    return {
        "article_num": art_num,
        "top_hub": top_hub,
        "hub_links": hub_links,
    }


def build_ass_subtitles(
    article: dict[str, Any],
    timed_lines: list[dict[str, Any]],
    total_sec: float,
    cta_info: dict[str, Any] | None = None,
) -> str:
    """
    1080x1920 縦型ショート動画用の ASS 字幕を生成する。
    - 上部 (y=80..): 記事タイトル全文を大文字＋半透明の角丸黒座布団（エメラルドグリーン枠）で動画終了まで表示し、
      そのすぐ下に登場デバイス＆評価バッジをポップアップ表示
    - 中央下・セリフ座布団の直上 (y=1020..1290):
      ラスト2セリフの間（最後の約6〜8秒間）、視聴者の視線が集中する下部セリフのすぐ真上に
      鮮やかなイエロー・ゴールド座布団でサイト名『エイム沼の海外ログ』入りの特大誘導看板を表示する
    - 下部 (y=1340..1710):
      - セリフ本文のフォントサイズを最大化 (68pt)
      - 話者別カラー（ずんだもん＝グリーン枠、春日部つむぎ＝アンバー枠）の角丸黒座布団を敷いて視認性を最大化
    """
    header = """[Script Info]
ScriptType: v4.00+
PlayResX: 1080
PlayResY: 1920
WrapStyle: 2
ScaledBorderAndShadow: yes

[V4+ Styles]
Format: Name, Fontname, Fontsize, PrimaryColour, SecondaryColour, OutlineColour, BackColour, Bold, Italic, Underline, StrikeOut, ScaleX, ScaleY, Spacing, Angle, BorderStyle, Outline, Shadow, Alignment, MarginL, MarginR, MarginV, Encoding
Style: BoxShape,Yu Gothic UI,20,&H3014100C,&H000000FF,&H2070FF66,&H00000000,0,0,0,0,100,100,0,0,1,3,0,7,0,0,0,1
Style: TopTitle,Yu Gothic UI,58,&H00FFFFFF,&H000000FF,&H00140E08,&H80000000,-1,0,0,0,100,100,1,0,1,7,3,5,40,40,0,1
Style: TopCtaBig,Yu Gothic UI,58,&H00FFFFFF,&H000000FF,&H00081018,&H90000000,-1,0,0,0,100,100,1,0,1,9,4,5,40,40,0,1
Style: DevicePill,Yu Gothic UI,40,&H0088F8FF,&H000000FF,&H00181008,&H80000000,-1,0,0,0,100,100,1,0,1,5,2,5,40,40,0,1
Style: ZundaMain,Yu Gothic UI,68,&H00FFFFFF,&H000000FF,&H00164A0E,&H80000000,-1,0,0,0,100,100,1,0,1,9,3,5,40,40,0,1
Style: TsumugiMain,Yu Gothic UI,68,&H00FFFFFF,&H000000FF,&H00083268,&H80000000,-1,0,0,0,100,100,1,0,1,9,3,5,40,40,0,1

[Events]
Format: Layer, Start, End, Style, Name, MarginL, MarginR, MarginV, Effect, Text
"""
    end_all = format_ass_time(total_sec)
    raw_title = (article.get("title_ja") or "").strip()
    # タイトルは省略せず全文を自然な位置で折り返す（1行あたり約15.5文字幅）
    wrapped_title = wrap_japanese_telop(raw_title, max_chars=15)
    title_lines = wrapped_title.split(r"\N")
    n_title_lines = len(title_lines)

    # 上部タイトル座布団のサイズ・位置計算
    title_box_w = 1000
    title_box_h = n_title_lines * 74 + 46
    title_box_x = (1080 - title_box_w) // 2
    title_box_y = 80
    title_center_y = title_box_y + title_box_h // 2
    title_rect = _ass_rounded_rect_path(title_box_w, title_box_h, radius=26)

    events: list[str] = [
        # Layer 0: 上部タイトルの角丸ダーク座布団（エメラルドグリーンの細枠つき・常時表示）
        (
            f"Dialogue: 0,0:00:00.00,{end_all},BoxShape,,0,0,0,,"
            f"{{\\an7\\pos({title_box_x},{title_box_y})\\p1\\1c&H14100C&\\1a&H28&\\3c&H78FF68&\\3a&H30&\\bord3}}{title_rect}{{\\p0}}"
        ),
        # Layer 1: 上部タイトル全文（省略なし・常時表示）
        f"Dialogue: 1,0:00:00.00,{end_all},TopTitle,,0,0,0,,{{\\an5\\pos(540,{title_center_y})}}{wrapped_title}",
    ]

    # ラスト2セリフの間（最後の約6〜8秒間）、下部セリフ座布団の真上・全動画共通の固定位置 (y=1169..1385) に
    # ダークブラウン座布団＋極太イエロー枠＋サイト名『エイム沼の海外ログ』強調の2行誘導看板を表示する
    cta_box_bottom = 0
    cta_start_idx = len(timed_lines)
    if len(timed_lines) >= 2:
        cta_start_idx = max(1, len(timed_lines) - 2)
        cta_start_time = format_ass_time(timed_lines[cta_start_idx]["start"])
        cta_box_w = 1000
        cta_box_h = 216
        cta_box_x = (1080 - cta_box_w) // 2
        cta_box_y = 1169
        cta_box_bottom = cta_box_y + cta_box_h
        cta_center_y = cta_box_y + cta_box_h // 2
        cta_rect = _ass_rounded_rect_path(cta_box_w, cta_box_h, radius=26)
        has_devices = bool(article.get("devices"))
        art_num = (cta_info or {}).get("article_num")
        top_hub = (cta_info or {}).get("top_hub")
        if art_num:
            num_str = f"#{int(art_num):02d}"
            if top_hub and len(str(top_hub.get("name") or "")) <= 16:
                hub_name = str(top_hub["name"])
                hub_mentions = int(top_hub.get("mentions", 0))
                cta_big_text = (
                    f"{{\\fs46\\1c&HFFFFFF&}}▼ {hub_name}評判({hub_mentions}件)はプロフの\\N"
                    f"{{\\fs58\\1c&H30F0FF&}}『エイム沼の海外ログ』{{\\fs48\\1c&HFFFFFF&}}【{num_str}】へ！"
                )
            elif has_devices:
                cta_big_text = (
                    r"{\fs46\1c&HFFFFFF&}▼ 登場デバイス＆全訳は{\1c&H30F0FF&\fs58}『エイム沼の海外ログ』\N"
                    + f"{{\\fs50\\1c&H30F0FF&}}プロフのリンク ⇒{{\\fs54\\1c&HFFFFFF&}}【{num_str}】{{\\fs50\\1c&H30F0FF&}}で検索！"
                )
            else:
                cta_big_text = (
                    r"{\fs46\1c&HFFFFFF&}▼ スレッドの全文翻訳は{\1c&H30F0FF&\fs58}『エイム沼の海外ログ』\N"
                    + f"{{\\fs50\\1c&H30F0FF&}}プロフのリンク ⇒{{\\fs54\\1c&HFFFFFF&}}【{num_str}】{{\\fs50\\1c&H30F0FF&}}で検索！"
                )
        elif has_devices:
            cta_big_text = (
                r"{\fs50\1c&HFFFFFF&}▼ 登場デバイス＆全訳は{\1c&H30F0FF&\fs62}『エイム沼の海外ログ』\N"
                r"{\fs54\1c&H30F0FF&}下のアイコン ⇒【プロフィールのリンク】へ！"
            )
        else:
            cta_big_text = (
                r"{\fs50\1c&HFFFFFF&}▼ スレッドの全文翻訳は{\1c&H30F0FF&\fs62}『エイム沼の海外ログ』\N"
                r"{\fs54\1c&H30F0FF&}下のアイコン ⇒【プロフィールのリンク】へ！"
            )
        # ダークブラウン座布団 + 極太イエロー枠 (Layer 2 & 3 で固定位置に表示)
        events.append(
            f"Dialogue: 2,{cta_start_time},{end_all},BoxShape,,0,0,0,,"
            f"{{\\fad(140,0)\\an7\\pos({cta_box_x},{cta_box_y})\\p1\\1c&H061C2E&\\1a&H10&\\3c&H30F0FF&\\3a&H00&\\bord7}}{cta_rect}{{\\p0}}"
        )
        events.append(
            f"Dialogue: 3,{cta_start_time},{end_all},TopCtaBig,,0,0,0,,"
            f"{{\\fad(140,0)\\an5\\pos(540,{cta_center_y})}}{cta_big_text}"
        )

    # デバイスバッジの表示Y座標（タイトル座布団のすぐ下、中央のクロスヘアには一切被らない）
    dev_box_w = 980
    dev_box_h = 72
    dev_box_x = (1080 - dev_box_w) // 2
    dev_box_y = title_box_y + title_box_h + 18
    dev_center_y = dev_box_y + dev_box_h // 2
    dev_rect = _ass_rounded_rect_path(dev_box_w, dev_box_h, radius=36)

    for line_idx, item in enumerate(timed_lines):
        st = format_ass_time(item["start"])
        et = format_ass_time(item["end"])
        is_zunda = item["speaker"] == "zundamon"
        main_style = "ZundaMain" if is_zunda else "TsumugiMain"

        # メインセリフの折り返し（基本はフォント68pt・1行13文字幅。CTA表示中の長文セリフ時は看板と被らないよう自動調整）
        in_cta_window = bool(cta_box_bottom and line_idx >= cta_start_idx)
        sub_min_top = (cta_box_bottom + 14) if in_cta_window else 1340
        sub_max_bottom = 1860
        sub_fs = 68
        wrap_chars = 13
        line_h = 86
        pad_h = 54

        wrapped_spoken = wrap_japanese_telop(item["text"], max_chars=wrap_chars)
        spoken_lines = wrapped_spoken.split(r"\N")
        n_spoken_lines = len(spoken_lines)
        sub_box_h = n_spoken_lines * line_h + pad_h
        sub_center_y = 1555
        sub_box_y = sub_center_y - sub_box_h // 2

        if in_cta_window and sub_box_y < sub_min_top:
            # 看板を動かさずに、セリフ枠側を下へ寄せて重なりをゼロにする
            sub_box_y = sub_min_top
            if sub_box_y + sub_box_h > sub_max_bottom:
                # 5〜6行などの超長文セリフ時は画面下端からはみ出さないよう折り返し幅とフォントを軽く調整
                for cand_fs, cand_wrap, cand_lh, cand_pad in (
                    (60, 15, 76, 48),
                    (54, 17, 68, 44),
                    (48, 19, 60, 40),
                ):
                    cand_wrapped = wrap_japanese_telop(item["text"], max_chars=cand_wrap)
                    cand_n = len(cand_wrapped.split(r"\N"))
                    cand_h = cand_n * cand_lh + cand_pad
                    if sub_min_top + cand_h <= sub_max_bottom or cand_fs == 48:
                        sub_fs = cand_fs
                        wrapped_spoken = cand_wrapped
                        sub_box_h = cand_h
                        break
            sub_center_y = sub_box_y + sub_box_h // 2

        sub_box_w = 1000
        sub_box_x = (1080 - sub_box_w) // 2
        sub_rect = _ass_rounded_rect_path(sub_box_w, sub_box_h, radius=28)

        # 話者ごとの座布団枠線カラー（ずんだもん＝グリーン、春日部つむぎ＝アンバーゴールド）
        border_col = "&H68F058&" if is_zunda else "&H40B0FF&"

        events.append(
            f"Dialogue: 0,{st},{et},BoxShape,,0,0,0,,"
            f"{{\\an7\\pos({sub_box_x},{sub_box_y})\\p1\\1c&H120E0B&\\1a&H26&\\3c{border_col}\\3a&H20&\\bord4}}{sub_rect}{{\\p0}}"
        )
        fs_override = f"\\fs{sub_fs}" if sub_fs != 68 else ""
        events.append(
            f"Dialogue: 1,{st},{et},{main_style},,0,0,0,,"
            f"{{\\an5\\pos(540,{sub_center_y}){fs_override}}}{wrapped_spoken}"
        )

        # 登場デバイスバッジがある行は上部サブ枠にポップアップ表示（長文デバイス名は980px座布団内に収まるようフォント自動調整）
        dev_text = item.get("matched_device")
        if dev_text:
            dev_w = _visual_len(dev_text)
            dev_fs_override = ""
            if dev_w > 28.0:
                adj_dev_fs = max(26, int(40 * 28.0 / dev_w))
                dev_fs_override = f"\\fs{adj_dev_fs}"
            events.append(
                f"Dialogue: 0,{st},{et},BoxShape,,0,0,0,,"
                f"{{\\fad(150,150)\\an7\\pos({dev_box_x},{dev_box_y})\\p1\\1c&H1C140E&\\1a&H24&\\3c&H78E8FF&\\3a&H28&\\bord3}}{dev_rect}{{\\p0}}"
            )
            events.append(
                f"Dialogue: 1,{st},{et},DevicePill,,0,0,0,,"
                f"{{\\fad(150,150)\\an5\\pos(540,{dev_center_y}){dev_fs_override}}}{dev_text}"
            )

    return header + "\n".join(events) + "\n"


def build_short_for_article(
    article: dict[str, Any],
    bg_video: Path | None,
    bgm_path: Path,
    se_paths: dict[str, Path],
    out_mp4: Path,
    cta_info: dict[str, Any] | None = None,
) -> None:
    """1記事分のショート動画 (1080x1920 MP4) を合成する。"""
    raw_script = article.get("short_script") or []
    script = trim_outro_script(raw_script)
    if not script:
        print(f"[WARN] 記事 {article.get('id')} に short_script がないためスキップします。")
        return

    out_mp4_abs = out_mp4.resolve()
    out_mp4_abs.parent.mkdir(parents=True, exist_ok=True)
    bg_video_abs = bg_video.resolve() if bg_video else None
    bgm_abs = bgm_path.resolve()

    with tempfile.TemporaryDirectory() as tmp:
        tmp_dir = Path(tmp)
        concat_list_path = tmp_dir / "wavs.txt"
        ass_path = tmp_dir / "captions.ass"
        se_track_path = tmp_dir / "se_track.wav"

        # 冒頭「スポッ」のアタックがクリアに聞こえるよう、声の開始を HOOK_LEAD_SEC (0.18秒) 遅らせる
        hook_lead = HOOK_LEAD_SEC
        current_time = hook_lead
        timed_lines: list[dict[str, Any]] = []
        concat_lines: list[str] = []

        for idx, line in enumerate(script, start=1):
            raw_speaker = line.get("speaker", "zundamon")
            speaker_key = "zundamon" if raw_speaker == "zundamon" else "tsumugi"
            speaker_id = SPEAKER_MAP.get(speaker_key, 8)
            spoken_text = line["text"]
            if speaker_key == "tsumugi":
                spoken_text = normalize_tsumugi_tone(spoken_text)

            wav_name = f"line_{idx:03d}.wav"
            wav_path = tmp_dir / wav_name
            print(f"  -> 音声合成中 ({idx}/{len(script)}) [{speaker_key}]: {spoken_text}")
            duration = synthesize_voicevox(spoken_text, speaker_id, wav_path)

            timed_lines.append({
                "speaker": speaker_key,
                "text": spoken_text,
                "caption": line.get("caption") or "",
                "start": 0.0 if idx == 1 else current_time,
                "end": current_time + duration,
            })
            concat_lines.append(f"file '{wav_name}'")
            current_time += duration

        # 末尾の無音余白を最小限（0.15秒）に引き締めて平均視聴維持率を高める
        total_sec = current_time + 0.15
        # 登場デバイスポップアップの紐付けと SE トラックの生成
        assign_device_overlays(article, timed_lines)
        build_se_track_wav(timed_lines, total_sec, se_paths, se_track_path)

        ass_content = build_ass_subtitles(article, timed_lines, total_sec, cta_info=cta_info)
        ass_path.write_text(ass_content, encoding="utf-8-sig")
        concat_list_path.write_text("\n".join(concat_lines), encoding="utf-8")

        subprocess.run(
            ["ffmpeg", "-y", "-loglevel", "error", "-f", "concat", "-safe", "0", "-i", "wavs.txt", "-c", "copy", "merged.wav"],
            cwd=str(tmp_dir),
            check=True,
        )

        # Windows のドライブレター (C:) によるフィルタのパス解析不具合を防ぐため、cwd=tmp_dir で相対パスを渡す
        total_duration = f"{total_sec:.2f}"
        fade_start = f"{max(0.0, total_sec - 0.8):.2f}"
        # 背景動画の元音声は使わず、VOICEVOX音声(1:a) + SEトラック(2:a) + BGM(3:a) の3系統をクリアにミックス
        lead_ms = int(round(hook_lead * 1000))
        delay_filter = f",adelay={lead_ms}:all=1" if lead_ms > 0 else ""
        audio_filter = (
            f"[1:a]aresample=44100{delay_filter},volume={VOICE_VOLUME}[voice];"
            f"[2:a]aresample=44100,volume={SE_VOLUME}[se];"
            f"[3:a]aresample=44100,volume={BGM_VOLUME},afade=t=out:st={fade_start}:d=0.8[bgm];"
            f"[voice][se][bgm]amix=inputs=3:duration=longest:dropout_transition=0,volume=2.8,alimiter=limit=0.95[aout]"
        )

        tmp_mp4_abs = out_mp4_abs.with_name(f"_tmp_{out_mp4_abs.name}")
        if bg_video_abs:
            bg_dur = get_video_duration(bg_video_abs)
            # 背景動画の開始位置をランダムに決定（動画末尾で切れないよう余白を確保）
            if bg_dur > total_sec + 2.0:
                max_seek = max(0.0, bg_dur - total_sec - 1.0)
                start_offset = random.uniform(0.0, max_seek)
            elif bg_dur > 5.0:
                start_offset = random.uniform(0.0, bg_dur - 3.0)
            else:
                start_offset = 0.0

            if start_offset > 0.0:
                print(f"  -> 背景動画の開始位置: {start_offset:.1f}秒 (総尺: {bg_dur:.1f}秒)")

            vf = (
                "scale=1080:1920:force_original_aspect_ratio=increase,"
                "crop=1080:1920,"
                "eq=brightness=-0.06:contrast=1.04,"
                "subtitles=captions.ass"
            )
            filter_complex = f"[0:v]{vf}[vout];{audio_filter}"
            cmd = [
                "ffmpeg",
                "-y",
                "-loglevel",
                "error",
                "-ss",
                f"{start_offset:.2f}",
                "-stream_loop",
                "-1",
                "-i",
                str(bg_video_abs),
                "-i",
                "merged.wav",
                "-i",
                "se_track.wav",
                "-stream_loop",
                "-1",
                "-i",
                str(bgm_abs),
                "-t",
                total_duration,
                "-filter_complex",
                filter_complex,
                "-map",
                "[vout]",
                "-map",
                "[aout]",
                "-c:v",
                "libx264",
                "-preset",
                "fast",
                "-crf",
                "21",
                "-c:a",
                "aac",
                "-b:a",
                "192k",
                "-shortest",
                str(tmp_mp4_abs),
            ]
        else:
            filter_complex = f"[0:v]subtitles=captions.ass[vout];{audio_filter}"
            cmd = [
                "ffmpeg",
                "-y",
                "-loglevel",
                "error",
                "-f",
                "lavfi",
                "-i",
                f"color=c=0x0b0f17:s=1080x1920:r=30:d={total_duration}",
                "-i",
                "merged.wav",
                "-i",
                "se_track.wav",
                "-stream_loop",
                "-1",
                "-i",
                str(bgm_abs),
                "-t",
                total_duration,
                "-filter_complex",
                filter_complex,
                "-map",
                "[vout]",
                "-map",
                "[aout]",
                "-c:v",
                "libx264",
                "-preset",
                "fast",
                "-crf",
                "21",
                "-c:a",
                "aac",
                "-b:a",
                "192k",
                "-shortest",
                str(tmp_mp4_abs),
            ]

        print("  -> FFmpeg で動画・角丸座布団テロップ・音声・BGM・SEを合成中...")
        try:
            subprocess.run(cmd, cwd=str(tmp_dir), check=True)
            os.replace(tmp_mp4_abs, out_mp4_abs)
        except Exception:
            try:
                tmp_mp4_abs.unlink(missing_ok=True)
            except Exception:
                pass
            raise
        print(f"[OK] ショート動画を出力しました: {out_mp4}")


# ============================================================================
# 6. 環境変数・生成履歴管理（MP4削除後の再生成防止）＆ YouTube Data API v3 自動投稿
# ============================================================================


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


def save_env_var(key: str, value: str, env_path: Path = ENV_FILE) -> None:
    """`.env` ファイル内の指定キーを更新（存在しなければ末尾に追記）し、`os.environ` にも反映する。"""
    os.environ[key] = value
    lines: list[str] = []
    if env_path.exists():
        lines = env_path.read_text(encoding="utf-8").splitlines()

    updated = False
    new_lines: list[str] = []
    for line in lines:
        stripped = line.strip()
        if stripped and not stripped.startswith("#") and "=" in stripped:
            k, _, _ = stripped.partition("=")
            if k.strip() == key:
                new_lines.append(f"{key}={value}")
                updated = True
                continue
        new_lines.append(line)

    if not updated:
        if new_lines and new_lines[-1].strip() != "":
            new_lines.append("")
        new_lines.append(f"{key}={value}")

    env_path.write_text("\n".join(new_lines) + "\n", encoding="utf-8")


def load_shorts_history(history_path: Path = SHORTS_HISTORY_FILE) -> dict[str, dict[str, Any]]:
    """
    ショート動画の生成・YouTubeアップロード履歴を読み込む。
    HDD容量節約のために `dist/shorts/*.mp4` を削除した後でも再生成されないよう永続管理する。
    """
    if not history_path.exists():
        return {}
    try:
        data = json.loads(history_path.read_text(encoding="utf-8"))
        if isinstance(data, dict):
            return data
    except Exception:
        pass
    return {}


def save_shorts_history(history: dict[str, dict[str, Any]], history_path: Path = SHORTS_HISTORY_FILE) -> None:
    """ショート動画の生成・アップロード履歴を JSON ファイルに保存する。"""
    history_path.parent.mkdir(parents=True, exist_ok=True)
    history_path.write_text(
        json.dumps(history, ensure_ascii=False, indent=2) + "\n",
        encoding="utf-8",
    )


def save_articles_json(articles: list[dict[str, Any]], articles_path: Path = ARTICLES_FILE) -> None:
    """`data/articles.json` を整形して上書き保存する。"""
    articles_path.parent.mkdir(parents=True, exist_ok=True)
    articles_path.write_text(
        json.dumps(articles, ensure_ascii=False, indent=2) + "\n",
        encoding="utf-8",
    )


def sync_state_between_articles_and_history(
    articles: list[dict[str, Any]],
    history: dict[str, dict[str, Any]],
    shorts_dir: Path = SHORTS_OUT_DIR,
) -> bool:
    """
    `data/articles.json`・`data/shorts_history.json`・既存の `dist/shorts/*.mp4` の間で
    生成済みフラグ (`short_generated`) と YouTube 投稿情報 (`youtube_video_id` 等) を双方向同期する。
    変更があった場合は True を返す。
    """
    changed = False
    for art in articles:
        aid = str(art.get("id") or "").strip()
        if not aid:
            continue
        h = history.get(aid, {})
        mp4_exists = (shorts_dir / f"{aid}.mp4").exists()

        is_gen = bool(
            art.get("short_generated")
            or h.get("short_generated")
            or art.get("youtube_video_id")
            or h.get("youtube_video_id")
            or mp4_exists
        )
        yt_id = str(art.get("youtube_video_id") or h.get("youtube_video_id") or "").strip()
        yt_url = str(art.get("youtube_url") or h.get("youtube_url") or "").strip()
        if yt_id and not yt_url:
            yt_url = f"https://youtube.com/shorts/{yt_id}"
        yt_at = str(art.get("youtube_uploaded_at") or h.get("youtube_uploaded_at") or "").strip()
        yt_pub_at = str(art.get("youtube_publish_at") or h.get("youtube_publish_at") or "").strip()
        gen_at = str(
            art.get("short_generated_at")
            or h.get("short_generated_at")
            or (dt.datetime.now(dt.timezone.utc).isoformat() if is_gen else "")
        ).strip()

        if is_gen and not art.get("short_generated"):
            art["short_generated"] = True
            changed = True
        if gen_at and art.get("short_generated_at") != gen_at:
            art["short_generated_at"] = gen_at
            changed = True
        if yt_id and art.get("youtube_video_id") != yt_id:
            art["youtube_video_id"] = yt_id
            art["youtube_url"] = yt_url
            if yt_at:
                art["youtube_uploaded_at"] = yt_at
            changed = True
        if yt_pub_at and art.get("youtube_publish_at") != yt_pub_at:
            art["youtube_publish_at"] = yt_pub_at
            changed = True

        if is_gen or yt_id:
            new_h = {
                "id": aid,
                "title_ja": str(art.get("title_ja") or h.get("title_ja") or ""),
                "short_generated": is_gen,
                "short_generated_at": gen_at,
                "youtube_video_id": yt_id,
                "youtube_url": yt_url,
                "youtube_uploaded_at": yt_at,
                "youtube_publish_at": yt_pub_at,
            }
            if history.get(aid) != new_h:
                history[aid] = new_h
                changed = True

    return changed


ALLOWED_AUTO_SYNC_PATHS = {
    "data/articles.json",
    "data/shorts_history.json",
}
ALLOWED_AUTO_SYNC_PREFIXES = ("dist/",)
SHORTS_SYNC_FIELDS = (
    "short_generated_at",
    "youtube_video_id",
    "youtube_url",
    "youtube_uploaded_at",
    "youtube_publish_at",
)


def _is_allowed_auto_sync_path(path_str: str) -> bool:
    """自動マージ＋リセット対象として安全なデータ・ビルド成果物パスかどうかを判定する。"""
    norm = path_str.strip().strip('"').replace("\\", "/")
    while norm.startswith("./"):
        norm = norm[2:]
    return norm in ALLOWED_AUTO_SYNC_PATHS or norm.startswith(ALLOWED_AUTO_SYNC_PREFIXES)


def merge_shorts_history(
    base_history: dict[str, dict[str, Any]],
    incoming_history: dict[str, dict[str, Any]],
) -> dict[str, dict[str, Any]]:
    """
    2つの `shorts_history.json` 辞書をデータ欠損なく和集合マージする。
    同一記事IDで双方に値がある場合は `incoming_history` 側を優先しつつ、空欄は `base_history` で補完する。
    """
    merged: dict[str, dict[str, Any]] = {}
    ordered_ids: list[str] = []
    seen: set[str] = set()
    for src in (base_history, incoming_history):
        for raw_id in src.keys():
            aid = str(raw_id or "").strip()
            if aid and aid not in seen:
                seen.add(aid)
                ordered_ids.append(aid)

    for aid in ordered_ids:
        b = base_history.get(aid) or {}
        inc = incoming_history.get(aid) or {}
        yt_id = str(inc.get("youtube_video_id") or b.get("youtube_video_id") or "").strip()
        yt_url = str(inc.get("youtube_url") or b.get("youtube_url") or "").strip()
        if yt_id and not yt_url:
            yt_url = f"https://youtube.com/shorts/{yt_id}"
        is_gen = bool(b.get("short_generated") or inc.get("short_generated") or yt_id)
        merged[aid] = {
            "id": aid,
            "title_ja": str(inc.get("title_ja") or b.get("title_ja") or ""),
            "short_generated": is_gen,
            "short_generated_at": str(inc.get("short_generated_at") or b.get("short_generated_at") or "").strip(),
            "youtube_video_id": yt_id,
            "youtube_url": yt_url,
            "youtube_uploaded_at": str(inc.get("youtube_uploaded_at") or b.get("youtube_uploaded_at") or "").strip(),
            "youtube_publish_at": str(inc.get("youtube_publish_at") or b.get("youtube_publish_at") or "").strip(),
        }
    return merged


def merge_articles_and_shorts(
    remote_articles: list[dict[str, Any]],
    local_articles: list[dict[str, Any]],
    remote_history: dict[str, dict[str, Any]],
    local_history: dict[str, dict[str, Any]],
    mode: str = "shorts",
) -> tuple[list[dict[str, Any]], dict[str, dict[str, Any]]]:
    """
    リモートとローカルの `articles.json` および `shorts_history.json` をロスなく統合する。
    - mode == "shorts"   (ローカル run_shorts.bat 側): 記事本文・新規記事はリモート優先、ショート履歴はローカル優先の和集合。
    - mode == "pipeline" (GitHub Actions 定期実行側): 記事本文・新規記事はローカル優先、ショート履歴はリモート優先の和集合。
    """
    rem_a: list[dict[str, Any]] = json.loads(json.dumps(remote_articles))
    loc_a: list[dict[str, Any]] = json.loads(json.dumps(local_articles))
    rem_h: dict[str, dict[str, Any]] = json.loads(json.dumps(remote_history))
    loc_h: dict[str, dict[str, Any]] = json.loads(json.dumps(local_history))

    # 記事側だけに記録されているショート情報も取りこぼさないよう、先に履歴辞書へ吸い上げる
    no_mp4_dir = Path("__nonexistent_shorts_scan_dir__")
    sync_state_between_articles_and_history(rem_a, rem_h, shorts_dir=no_mp4_dir)
    sync_state_between_articles_and_history(loc_a, loc_h, shorts_dir=no_mp4_dir)

    if mode == "pipeline":
        primary_articles, secondary_articles = loc_a, rem_a
        merged_history = merge_shorts_history(loc_h, rem_h)
    else:
        primary_articles, secondary_articles = rem_a, loc_a
        merged_history = merge_shorts_history(rem_h, loc_h)

    merged_articles: list[dict[str, Any]] = []
    seen_ids: set[str] = set()
    for src_list in (primary_articles, secondary_articles):
        for art in src_list:
            aid = str(art.get("id") or "").strip()
            if not aid or aid in seen_ids:
                continue
            seen_ids.add(aid)
            merged_articles.append(art)

    # マージ済みの最新ショート履歴を全記事へ確実に反映する
    for art in merged_articles:
        aid = str(art.get("id") or "").strip()
        h = merged_history.get(aid)
        if not h:
            continue
        if h.get("short_generated"):
            art["short_generated"] = True
        for field in SHORTS_SYNC_FIELDS:
            val = str(h.get(field) or "").strip()
            if val:
                art[field] = val

    sync_state_between_articles_and_history(merged_articles, merged_history, shorts_dir=no_mp4_dir)
    return merged_articles, merged_history


def _run_git(args: list[str], cwd: Path | None = None) -> subprocess.CompletedProcess[str]:
    """UTF-8出力・非エスケープパス指定で git コマンドを実行する。"""
    return subprocess.run(
        ["git", "-c", "core.quotepath=false", *args],
        cwd=str(cwd) if cwd else None,
        capture_output=True,
        text=True,
        encoding="utf-8",
        errors="replace",
    )


def _is_git_operation_in_progress(cwd: Path) -> bool:
    """rebase / merge / revert 等の途中状態であれば True を返す。"""
    res = _run_git(["rev-parse", "--git-dir"], cwd=cwd)
    if res.returncode != 0:
        return False
    git_dir = Path(res.stdout.strip())
    if not git_dir.is_absolute():
        git_dir = (cwd / git_dir).resolve()
    return any((git_dir / marker).exists() for marker in ("rebase-merge", "rebase-apply", "MERGE_HEAD", "CHERRY_PICK_HEAD", "REVERT_HEAD"))


def _list_dirty_paths(cwd: Path) -> list[str]:
    """未コミット・未追跡ファイルの一覧（リネーム元先を含む）を返す。"""
    res = _run_git(["status", "--porcelain", "-uall"], cwd=cwd)
    if res.returncode != 0:
        return ["__git_status_error__"]
    paths: list[str] = []
    for raw_line in res.stdout.splitlines():
        if len(raw_line) < 4:
            continue
        body = raw_line[3:].strip()
        if " -> " in body:
            for part in body.split(" -> "):
                paths.append(part.strip().strip('"'))
        else:
            paths.append(body.strip('"'))
    return paths


def _list_ahead_paths(remote: str, branch: str, cwd: Path) -> list[str]:
    """`remote/branch` から分岐したローカル側コミット群が変更した全ファイルパスを返す。"""
    res = _run_git(["diff", "--name-only", f"{remote}/{branch}...HEAD"], cwd=cwd)
    if res.returncode != 0:
        # shallow clone 等で共通祖先が見つからない場合は到達可能コミット一覧にフォールバック
        res = _run_git(["log", "--name-only", "--pretty=format:", f"{remote}/{branch}..HEAD"], cwd=cwd)
        if res.returncode != 0:
            return ["__git_diff_error__"]
    return [line.strip().strip('"') for line in res.stdout.splitlines() if line.strip()]


def _count_commits(rev_range: str, cwd: Path) -> int:
    """指定レンジ内のコミット件数を返す（失敗時は -1）。"""
    res = _run_git(["rev-list", "--count", rev_range], cwd=cwd)
    if res.returncode != 0:
        return -1
    try:
        return int(res.stdout.strip())
    except ValueError:
        return -1


def _load_json_list_safe(path: Path) -> list[dict[str, Any]]:
    if not path.exists():
        return []
    try:
        data = json.loads(path.read_text(encoding="utf-8"))
        return data if isinstance(data, list) else []
    except Exception:
        return []


def _rebuild_site_after_merge(cwd: Path) -> None:
    """統合後の `data/articles.json` と `data/shorts_history.json` から静的サイトを再ビルドする。"""
    pipeline_py = cwd / "pipeline.py"
    if not pipeline_py.exists():
        return
    print("[INFO] 統合後のデータでスプレッドシート同期＆サイト再ビルドを実行します...")
    res = subprocess.run([sys.executable, str(pipeline_py), "--sync-only"], cwd=str(cwd))
    if res.returncode != 0:
        print("[WARN] `--sync-only` に失敗したため `--build-only` でサイトを再ビルドします。", file=sys.stderr)
        subprocess.run([sys.executable, str(pipeline_py), "--build-only"], cwd=str(cwd))


def git_sync_pull(
    remote: str = "origin",
    branch: str = "main",
    cwd: Path | None = None,
) -> int:
    """
    `run_shorts.bat` 開始時の安全な最新取得処理。
    通常の fast-forward だけでなく、前回プッシュ失敗等で `data/`・`dist/` のみが分岐・未コミット状態でも
    コンフリクトを起こさず自動でリモート最新とデータ統合する。
    """
    repo_dir = (cwd or Path.cwd()).resolve()
    if _is_git_operation_in_progress(repo_dir):
        print("[ERROR] Git の rebase / merge が途中状態です。先に状態を確認・解消してください。", file=sys.stderr)
        return 1

    refspec = f"+refs/heads/{branch}:refs/remotes/{remote}/{branch}"
    fetch_res = _run_git(["fetch", remote, refspec], cwd=repo_dir)
    if fetch_res.returncode != 0:
        print(f"[WARN] git fetch に失敗しました: {(fetch_res.stderr or fetch_res.stdout).strip()}", file=sys.stderr)
        return fetch_res.returncode

    dirty_paths = _list_dirty_paths(repo_dir)
    ahead_paths = _list_ahead_paths(remote, branch, repo_dir)
    ahead_cnt = _count_commits(f"{remote}/{branch}..HEAD", repo_dir)
    behind_cnt = _count_commits(f"HEAD..{remote}/{branch}", repo_dir)

    if behind_cnt == 0 and not dirty_paths:
        print("[OK] ローカルはすでに最新です。")
        return 0

    if ahead_cnt == 0 and not dirty_paths:
        ff_res = _run_git(["merge", "--ff-only", f"{remote}/{branch}"], cwd=repo_dir)
        if ff_res.returncode == 0:
            print("[OK] リモートの最新変更を取り込みました。")
            return 0

    # コード等の変更が含まれる場合は自動リセットせず通常の pull --rebase --autostash に委ねる
    unsafe_paths = [p for p in (dirty_paths + ahead_paths) if not _is_allowed_auto_sync_path(p)]
    if unsafe_paths:
        print(f"[INFO] データ以外の変更 ({', '.join(sorted(set(unsafe_paths))[:5])}) を検出したため通常の git pull --rebase を実行します。")
        pull_res = _run_git(["pull", "--rebase", "--autostash", remote, branch], cwd=repo_dir)
        if pull_res.stdout.strip():
            print(pull_res.stdout.strip())
        if pull_res.returncode != 0:
            print(f"[ERROR] git pull に失敗しました: {pull_res.stderr.strip()}", file=sys.stderr)
        return pull_res.returncode

    # `data/articles.json`, `data/shorts_history.json`, `dist/` のみが分岐・変更されている場合はロスゼロ統合
    print("[INFO] リモートとの差分を検出しました。ショート履歴を保持したまま最新データと自動統合します...")
    articles_path = repo_dir / ARTICLES_FILE
    history_path = repo_dir / SHORTS_HISTORY_FILE
    local_articles = _load_json_list_safe(articles_path)
    local_history = load_shorts_history(history_path)

    reset_res = _run_git(["reset", "--hard", f"{remote}/{branch}"], cwd=repo_dir)
    if reset_res.returncode != 0:
        print(f"[ERROR] git reset に失敗しました: {reset_res.stderr.strip()}", file=sys.stderr)
        return reset_res.returncode

    remote_articles = _load_json_list_safe(articles_path)
    remote_history = load_shorts_history(history_path)
    merged_articles, merged_history = merge_articles_and_shorts(
        remote_articles, local_articles, remote_history, local_history, mode="shorts"
    )
    save_articles_json(merged_articles, articles_path)
    save_shorts_history(merged_history, history_path)
    print(f"[OK] 自動統合完了（記事: {len(merged_articles)}件 / ショート履歴: {len(merged_history)}件）")
    return 0


def git_sync_and_push(
    commit_msg: str = "chore: update shorts history and synced site",
    mode: str = "shorts",
    remote: str = "origin",
    branch: str = "main",
    max_retries: int = 3,
    cwd: Path | None = None,
    rebuild_fn: Callable[[Path], None] | None = None,
) -> int:
    """
    `data/` と `dist/` の変更をコミット＆プッシュする。
    裏で GitHub Actions やローカルPCが先にプッシュして競合（rejected）になった場合は、
    自動で最新 `origin/main` を取り込んで `articles.json` / `shorts_history.json` をデータ欠損ゼロで統合し、
    サイトを再ビルドしたうえで最大 `max_retries` 回まで再プッシュする。
    """
    repo_dir = (cwd or Path.cwd()).resolve()
    if _is_git_operation_in_progress(repo_dir):
        print("[ERROR] Git の rebase / merge が途中状態です。先に状態を確認・解消してください。", file=sys.stderr)
        return 1

    rebuilder = rebuild_fn or _rebuild_site_after_merge

    for attempt in range(1, max_retries + 1):
        add_targets = [p for p in ("data/", "dist/") if (repo_dir / p).exists()]
        if add_targets:
            add_res = _run_git(["add", *add_targets], cwd=repo_dir)
            if add_res.returncode != 0:
                print(f"[ERROR] git add に失敗しました: {add_res.stderr.strip()}", file=sys.stderr)
                return add_res.returncode

        staged_diff = _run_git(["diff", "--staged", "--quiet"], cwd=repo_dir)
        if staged_diff.returncode != 0:
            commit_res = _run_git(["commit", "-m", commit_msg], cwd=repo_dir)
            if commit_res.returncode != 0:
                print(f"[ERROR] git commit に失敗しました: {(commit_res.stderr or commit_res.stdout).strip()}", file=sys.stderr)
                return commit_res.returncode
            print(f"[OK] コミットを作成しました ({attempt}/{max_retries}): {commit_msg}")

        ahead_cnt = _count_commits(f"{remote}/{branch}..HEAD", repo_dir)
        if ahead_cnt == 0:
            print("[INFO] プッシュすべき変更はありません。")
            return 0

        push_res = _run_git(["push", remote, branch], cwd=repo_dir)
        if push_res.returncode == 0:
            print(f"[OK] {remote}/{branch} へのプッシュが完了しました！")
            return 0

        err_text = (push_res.stderr or push_res.stdout or "").strip()
        print(f"[WARN] git push に失敗しました (試行 {attempt}/{max_retries}): {err_text}", file=sys.stderr)
        if attempt >= max_retries:
            print("[ERROR] 最大リトライ回数に達したためプッシュを中止しました。", file=sys.stderr)
            return 1

        refspec = f"+refs/heads/{branch}:refs/remotes/{remote}/{branch}"
        fetch_res = _run_git(["fetch", remote, refspec], cwd=repo_dir)
        if fetch_res.returncode != 0:
            print(f"[WARN] git fetch に失敗しました。3秒後に再試行します: {fetch_res.stderr.strip()}", file=sys.stderr)
            time.sleep(3)
            continue

        behind_cnt = _count_commits(f"HEAD..{remote}/{branch}", repo_dir)
        if behind_cnt <= 0:
            # リモート競合ではなく一時的なネットワーク/サーバーエラーの可能性
            print("[INFO] リモートとの分岐は検出されませんでした。3秒後に再プッシュを試みます...")
            time.sleep(3)
            continue

        # 安全ガード: `data/articles.json`, `data/shorts_history.json`, `dist/` 以外の変更がある場合は自動リセットしない
        dirty_paths = _list_dirty_paths(repo_dir)
        ahead_paths = _list_ahead_paths(remote, branch, repo_dir)
        unsafe_paths = [p for p in (dirty_paths + ahead_paths) if not _is_allowed_auto_sync_path(p)]
        if unsafe_paths:
            print(
                "[ERROR] 自動統合の対象外ファイルに変更があるため、安全のため自動リセットを中止しました: "
                + ", ".join(sorted(set(unsafe_paths))[:10]),
                file=sys.stderr,
            )
            return 1

        print(f"[INFO] リモート側が {behind_cnt} コミット先行しています。データ欠損ゼロで自動統合＆再ビルドを行います (mode={mode})...")
        articles_path = repo_dir / ARTICLES_FILE
        history_path = repo_dir / SHORTS_HISTORY_FILE
        local_articles = _load_json_list_safe(articles_path)
        local_history = load_shorts_history(history_path)

        reset_res = _run_git(["reset", "--hard", f"{remote}/{branch}"], cwd=repo_dir)
        if reset_res.returncode != 0:
            print(f"[ERROR] git reset に失敗しました: {reset_res.stderr.strip()}", file=sys.stderr)
            return reset_res.returncode

        remote_articles = _load_json_list_safe(articles_path)
        remote_history = load_shorts_history(history_path)
        merged_articles, merged_history = merge_articles_and_shorts(
            remote_articles, local_articles, remote_history, local_history, mode=mode
        )
        save_articles_json(merged_articles, articles_path)
        save_shorts_history(merged_history, history_path)
        print(f"[OK] データ統合完了（記事: {len(merged_articles)}件 / ショート履歴: {len(merged_history)}件）")
        rebuilder(repo_dir)

    return 1


def acquire_single_instance_lock(lock_path: Path = RUN_LOCK_FILE) -> int | None:
    """
    OS カーネルレベルの非ブロッキング排他ファイルロックを取得する。
    すでに別プロセスがロックを保持している場合は None を返す。
    プロセスが強制終了しても OS が自動解放するため stale ロックが残らない。
    """
    lock_path.parent.mkdir(parents=True, exist_ok=True)
    fd = os.open(str(lock_path), os.O_CREAT | os.O_RDWR)
    try:
        if os.name == "nt":
            import msvcrt

            os.lseek(fd, 0, os.SEEK_SET)
            msvcrt.locking(fd, msvcrt.LK_NBLCK, 1)
        else:
            import fcntl

            fcntl.flock(fd, fcntl.LOCK_EX | fcntl.LOCK_NB)
    except OSError:
        try:
            os.close(fd)
        except OSError:
            pass
        return None

    # ロック領域(offset 0の1バイト)を避けて offset 1 以降にPID等を記録する
    try:
        meta = f"pid={os.getpid()} started={dt.datetime.now(dt.timezone.utc).isoformat()}\n".encode("utf-8")
        os.lseek(fd, 1, os.SEEK_SET)
        os.write(fd, meta)
    except OSError:
        pass
    return fd


def release_single_instance_lock(fd: int | None) -> None:
    """`acquire_single_instance_lock` で取得した排他ロックを安全に解放する。"""
    if fd is None:
        return
    try:
        if os.name == "nt":
            import msvcrt

            os.lseek(fd, 0, os.SEEK_SET)
            msvcrt.locking(fd, msvcrt.LK_UNLCK, 1)
        else:
            import fcntl

            fcntl.flock(fd, fcntl.LOCK_UN)
    except OSError:
        pass
    finally:
        try:
            os.close(fd)
        except OSError:
            pass


def run_shorts_batch_locked(
    extra_args: list[str],
    cwd: Path | None = None,
    lock_path: Path | None = None,
) -> int:
    """
    `run_shorts.bat` の全工程（pull -> sync -> shorts生成/投稿 -> push）を
    単一インスタンスの排他ロック下で順番に実行する。
    すでに別ウィンドウで実行中の場合は終了コード 2 を返して即座に中断する。
    """
    repo_dir = (cwd or Path.cwd()).resolve()
    effective_lock = lock_path or (repo_dir / RUN_LOCK_FILE)
    lock_fd = acquire_single_instance_lock(effective_lock)
    if lock_fd is None:
        print(
            "[WARN] 別の run_shorts.bat / make_short.py がすでに実行中です。"
            "二重実行によるデータ上書きや重複アップロードを防ぐため、この処理を中止します。",
            file=sys.stderr,
        )
        return 2

    child_env = os.environ.copy()
    child_env["AIMLOG_RUN_LOCK_HELD"] = "1"
    make_short_py = str(repo_dir / "make_short.py")
    pipeline_py = str(repo_dir / "pipeline.py")

    try:
        print("[1/4] Pulling latest articles from GitHub (conflict-safe)...")
        r1 = subprocess.run([sys.executable, make_short_py, "--git-sync-pull"], cwd=str(repo_dir), env=child_env)
        if r1.returncode != 0:
            print("[WARN] Failed to pull latest changes. Continuing with current local data...")
        print()

        print("[2/4] Syncing published status from Google Sheets...")
        r2 = subprocess.run([sys.executable, pipeline_py, "--sync-only"], cwd=str(repo_dir), env=child_env)
        if r2.returncode != 0:
            print("[WARN] Sheet sync returned non-zero status. Continuing...")
        print()

        print("[3/4] Generating Shorts and uploading to YouTube...")
        r3 = subprocess.run([sys.executable, make_short_py, *extra_args], cwd=str(repo_dir), env=child_env)
        print()

        print("[4/4] Saving history to GitHub (with auto-merge and retry)...")
        r4 = subprocess.run(
            [sys.executable, make_short_py, "--git-sync-push", "--mode", "shorts"],
            cwd=str(repo_dir),
            env=child_env,
        )
        if r4.returncode != 0:
            return r4.returncode
        return r3.returncode
    finally:
        release_single_instance_lock(lock_fd)


def _parse_cli_value(argv: list[str], flag: str, default: str) -> str:
    """`--flag value` または `--flag=value` 形式のCLI引数を取得する。"""
    for idx, arg in enumerate(argv):
        if arg == flag and idx + 1 < len(argv):
            return argv[idx + 1]
        if arg.startswith(flag + "="):
            return arg.split("=", 1)[1]
    return default


def _detect_client_secret_json() -> tuple[str, str, str] | None:
    """
    プロジェクト直下に Google Cloud Console からダウンロードした `client_secret*.json` があれば
    更新日時が新しい順（かつ `installed`＝デスクトップアプリ優先）で
    `(client_id, client_secret, client_type)` を自動抽出する。
    """
    candidates = sorted(
        Path(".").glob("client_secret*.json"),
        key=lambda p: p.stat().st_mtime,
        reverse=True,
    )
    # まず installed (デスクトップアプリ) を優先探索し、無ければ web を探索
    for preferred_type in ("installed", "web"):
        for p in candidates:
            try:
                data = json.loads(p.read_text(encoding="utf-8"))
                if preferred_type in data and isinstance(data[preferred_type], dict):
                    block = data[preferred_type]
                    cid = str(block.get("client_id") or "").strip()
                    csec = str(block.get("client_secret") or "").strip()
                    if cid and csec:
                        return cid, csec, preferred_type
            except Exception:
                continue
    return None


def get_youtube_client_credentials() -> tuple[str, str] | None:
    """`client_secret*.json` または `.env` から YouTube OAuth クライアントID・シークレットを取得する。"""
    detected = _detect_client_secret_json()
    if detected:
        cid, csec, ctype = detected
        old_cid = (os.environ.get("YOUTUBE_CLIENT_ID") or "").strip()
        if cid != old_cid:
            save_env_var("YOUTUBE_CLIENT_ID", cid)
            save_env_var("YOUTUBE_CLIENT_SECRET", csec)
            print(f"[INFO] `client_secret*.json` ({ctype}) から YouTube OAuth クライアント情報を読み込み `.env` を更新しました。")
        if ctype == "web" and not (os.environ.get("YOUTUBE_REFRESH_TOKEN") or "").strip():
            print(
                "[NOTE] 現在のOAuthクライアントは『ウェブ アプリケーション』として作成されています。\n"
                "       もし `Error 400: redirect_uri_mismatch` が出る場合は、Google Cloud Console の\n"
                "       「承認済みのリダイレクト URI」に `http://127.0.0.1:8765/` を追加して保存してください。"
            )
        return cid, csec

    cid = (os.environ.get("YOUTUBE_CLIENT_ID") or "").strip()
    csec = (os.environ.get("YOUTUBE_CLIENT_SECRET") or "").strip()
    if cid and csec:
        return cid, csec
    return None


def run_youtube_oauth_flow(client_id: str, client_secret: str) -> str:
    """
    ローカルHTTPサーバを一時起動し、ブラウザで Google OAuth 2.0 同意画面を開いて
    リフレッシュトークンを取得・`.env` に保存する。
    """
    port = 8765
    redirect_uri = f"http://127.0.0.1:{port}/"
    auth_code_holder: dict[str, str] = {}

    class _OAuthCallbackHandler(http.server.BaseHTTPRequestHandler):
        def do_GET(self) -> None:
            parsed = urllib.parse.urlparse(self.path)
            qs = urllib.parse.parse_qs(parsed.query)
            if "code" in qs:
                auth_code_holder["code"] = qs["code"][0]
                body = (
                    "<html><head><meta charset='utf-8'><title>認証完了</title></head>"
                    "<body style='font-family:sans-serif;padding:40px;text-align:center;'>"
                    "<h2>YouTube 自動アップロードの認証が完了しました！</h2>"
                    "<p>このブラウザタブを閉じて、ターミナルに戻ってください。</p>"
                    "</body></html>"
                )
                self.send_response(200)
            else:
                err = qs.get("error", ["unknown_error"])[0]
                auth_code_holder["error"] = err
                body = f"<html><head><meta charset='utf-8'></head><body><h2>認証エラー: {err}</h2></body></html>"
                self.send_response(400)
            self.send_header("Content-Type", "text/html; charset=utf-8")
            self.end_headers()
            self.wfile.write(body.encode("utf-8"))

        def log_message(self, format: str, *args: Any) -> None:
            return

    auth_params = {
        "client_id": client_id,
        "redirect_uri": redirect_uri,
        "response_type": "code",
        "scope": YOUTUBE_OAUTH_SCOPE,
        "access_type": "offline",
        "prompt": "consent",
    }
    auth_url = f"https://accounts.google.com/o/oauth2/v2/auth?{urllib.parse.urlencode(auth_params)}"

    print("\n" + "=" * 72)
    print("【YouTube 初回OAuth認証】ブラウザでGoogleアカウント認証画面を開きます...")
    print("自動で開かない場合は、以下のURLをブラウザに貼り付けて開いてください：")
    print(auth_url)
    print("=" * 72 + "\n")

    server = http.server.HTTPServer(("127.0.0.1", port), _OAuthCallbackHandler)
    server.timeout = 180
    webbrowser.open(auth_url)

    while "code" not in auth_code_holder and "error" not in auth_code_holder:
        server.handle_request()
    server.server_close()

    if "error" in auth_code_holder:
        raise RuntimeError(f"Google OAuth 認証がキャンセルまたは失敗しました: {auth_code_holder['error']}")
    code = auth_code_holder.get("code", "")
    if not code:
        raise RuntimeError("Google OAuth 認証コードを取得できませんでした。")

    token_data = urllib.parse.urlencode({
        "code": code,
        "client_id": client_id,
        "client_secret": client_secret,
        "redirect_uri": redirect_uri,
        "grant_type": "authorization_code",
    }).encode("utf-8")

    req = urllib.request.Request(
        "https://oauth2.googleapis.com/token",
        data=token_data,
        headers={"Content-Type": "application/x-www-form-urlencoded"},
        method="POST",
    )
    with urllib.request.urlopen(req, timeout=20) as resp:
        token_json = json.loads(resp.read().decode("utf-8"))

    refresh_token = str(token_json.get("refresh_token") or "").strip()
    if not refresh_token:
        raise RuntimeError("refresh_token が返却されませんでした。Googleアカウントの権限設定を確認してください。")

    save_env_var("YOUTUBE_REFRESH_TOKEN", refresh_token)
    print("[OK] YouTube OAuth 認証が完了し、`.env` に YOUTUBE_REFRESH_TOKEN を保存しました！")
    return refresh_token


def get_youtube_access_token() -> str | None:
    """
    `.env` の認証情報から YouTube Data API v3 用のアクセストークンを取得する。
    `YOUTUBE_CLIENT_ID` と `YOUTUBE_CLIENT_SECRET` が設定済みで `YOUTUBE_REFRESH_TOKEN` が未取得、
    または「テスト中」アプリの7日間有効期限切れ（HTTP 400 invalid_grant）になった場合は、
    自動的にブラウザ認証フローを起動してトークンを更新し、そのまま処理を続行する。
    """
    creds = get_youtube_client_credentials()
    if not creds:
        return None
    client_id, client_secret = creds
    refresh_token = (os.environ.get("YOUTUBE_REFRESH_TOKEN") or "").strip()
    if not refresh_token:
        refresh_token = run_youtube_oauth_flow(client_id, client_secret)

    for attempt in range(2):
        token_data = urllib.parse.urlencode({
            "client_id": client_id,
            "client_secret": client_secret,
            "refresh_token": refresh_token,
            "grant_type": "refresh_token",
        }).encode("utf-8")

        req = urllib.request.Request(
            "https://oauth2.googleapis.com/token",
            data=token_data,
            headers={"Content-Type": "application/x-www-form-urlencoded"},
            method="POST",
        )
        try:
            with urllib.request.urlopen(req, timeout=20) as resp:
                token_json = json.loads(resp.read().decode("utf-8"))
            access_token = str(token_json.get("access_token") or "").strip()
            if not access_token:
                raise RuntimeError("YouTube アクセストークンの更新に失敗しました。")
            return access_token
        except urllib.error.HTTPError as e:
            err_body = ""
            try:
                err_body = e.read().decode("utf-8", errors="replace")
            except Exception:
                pass
            if e.code in (400, 401) and attempt == 0:
                print(
                    f"\n[INFO] YouTube OAuth リフレッシュトークンの有効期限が切れています (HTTP {e.code})。\n"
                    "       自動的にブラウザを開いて再認証を行い、そのままアップロードを続行します..."
                )
                refresh_token = run_youtube_oauth_flow(client_id, client_secret)
                continue
            raise RuntimeError(f"YouTube OAuth トークン更新エラー (HTTP {e.code}): {err_body}") from e
    return None


def build_youtube_metadata(
    article: dict[str, Any],
    cta_info: dict[str, Any] | None = None,
) -> tuple[str, str, list[str]]:
    """
    記事データから YouTube Shorts 用の (タイトル, 概要欄テキスト, タグ配列) を生成する。
    - タイトルは 100 文字制限内に収め、末尾に `#Shorts` を付与
    - 概要欄には要約・記事リンク・登場デバイス・VOICEVOXクレジット表記を記載
    """
    raw_title = (article.get("title_ja") or "").strip()
    if not raw_title or raw_title == "title_ja":
        raw_title = (article.get("title_en") or "海外エイム＆マウス議論まとめ").strip()
    # YouTubeタイトルで利用不可の山括弧 < > を置換
    clean_title = raw_title.replace("<", "＜").replace(">", "＞")
    suffix = " #Shorts"
    if "#shorts" in clean_title.lower():
        title = clean_title[:100]
    else:
        max_base = 100 - len(suffix)
        if len(clean_title) > max_base:
            clean_title = clean_title[: max_base - 1] + "…"
        title = clean_title + suffix

    hook = (article.get("hook_ja") or "").strip()
    points = article.get("consensus_points") or []
    article_url = (article.get("article_url") or "https://aimswamp.com/").strip()
    subreddit = (article.get("subreddit") or "FPSAimTrainer").strip()
    site_base_url = re.sub(r"/articles/.*$", "", article_url).rstrip("/")
    if not site_base_url:
        site_base_url = (os.environ.get("SITE_BASE_URL") or "https://aimswamp.com").strip().rstrip("/")

    art_num = (cta_info or {}).get("article_num")
    if art_num:
        mobile_guide_line = (
            f"📱 スマホの方：チャンネルアイコン ➔ プロフ『エイム沼の海外ログ』で【#{int(art_num):02d}】を検索！"
        )
    else:
        mobile_guide_line = (
            "📱 スマホの方：チャンネルアイコンをタップ ➔ プロフィールのリンク『エイム沼の海外ログ』から1タップで開けます！"
        )

    desc_lines: list[str] = [
        "▼ スレッド全訳・登場デバイスの詳細（Amazon/楽天）はこちら",
        mobile_guide_line,
        f"💻 PC・ブラウザの方：{article_url} （または『エイム沼の海外ログ』で検索）",
        "",
    ]
    if hook:
        desc_lines.append(hook)
        desc_lines.append("")
    if points:
        desc_lines.append("【スレッドの要点】")
        for pt in points[:3]:
            desc_lines.append(f"・{pt}")
        desc_lines.append("")

    devices = article.get("devices") or []
    dev_names = [str(d.get("name") or "").strip() for d in devices if d.get("name")]
    if dev_names:
        desc_lines.append(f"【登場デバイス】{', '.join(dev_names[:6])}")
        desc_lines.append("")

    hub_links = (cta_info or {}).get("hub_links") or []
    if hub_links:
        desc_lines.append("【機種別の海外評判まとめ】")
        for hl in hub_links[:2]:
            desc_lines.append(
                f"・{hl['name']}（{hl['mentions']}スレ集計）: {site_base_url}/devices/{hl['slug']}.html"
            )
        desc_lines.append("")

    desc_lines.extend([
        f"出典: Reddit r/{subreddit}",
        "音声: VOICEVOX:ずんだもん / VOICEVOX:春日部つむぎ",
        "",
        "#Shorts #FPS #エイム #ゲーミングマウス #マウスパッド #KovaaKs #Aimlabs #VALORANT #ApexLegends #ずんだもん",
    ])
    description = "\n".join(desc_lines).replace("<", "＜").replace(">", "＞")[:4900]

    tags = [
        "Shorts",
        "FPS",
        "エイム",
        "エイム練習",
        "ゲーミングマウス",
        "マウスパッド",
        "KovaaKs",
        "Aimlabs",
        "VALORANT",
        "ApexLegends",
        "ずんだもん",
        "春日部つむぎ",
        subreddit,
    ]
    for dn in dev_names[:4]:
        clean_dn = dn.replace("<", "").replace(">", "")
        if len(clean_dn) <= 30 and clean_dn not in tags:
            tags.append(clean_dn)

    return title, description, tags


def _parse_iso_datetime(val: str) -> dt.datetime | None:
    """ISO 8601 文字列を UTC aware な datetime に変換する。"""
    s = (val or "").strip()
    if not s:
        return None
    try:
        if s.endswith("Z"):
            s = s[:-1] + "+00:00"
        d = dt.datetime.fromisoformat(s)
        if d.tzinfo is None:
            d = d.replace(tzinfo=dt.timezone.utc)
        return d.astimezone(dt.timezone.utc)
    except Exception:
        return None


def _next_golden_slot_jst(after_jst: dt.datetime) -> dt.datetime:
    """`after_jst` より後にある直近のゴールデンタイム枠（JST: 07:30, 12:15, 18:00, 21:00）を返す。"""
    jst_tz = dt.timezone(dt.timedelta(hours=9))
    base_date = after_jst.date()
    for day_offset in range(0, 8):
        cur_date = base_date + dt.timedelta(days=day_offset)
        for hour, minute in YOUTUBE_SCHEDULE_SLOTS_JST:
            cand = dt.datetime(cur_date.year, cur_date.month, cur_date.day, hour, minute, 0, tzinfo=jst_tz)
            if cand > after_jst:
                return cand
    return after_jst + dt.timedelta(hours=6)


def plan_youtube_publish_schedule(
    count: int,
    history: dict[str, dict[str, Any]],
    immediate_all: bool = False,
    now_utc: dt.datetime | None = None,
) -> list[str | None]:
    """
    ショートフィードの連投ロック（1〜2回再生止まり）を防ぐため、アップロードする `count` 本の公開スケジュールを計算する。
    - 戻り値の要素が `None` の場合は「即時公開 (public)」
    - 戻り値の要素が ISO 文字列 (`YYYY-MM-DDTHH:MM:SSZ`) の場合は「指定時刻に自動公開される予約投稿 (private + publishAt)」
    - 過去の投稿・予約履歴を参照し、直近4時間以内に投稿がない場合は1本目を即時公開、2本目以降をJSTゴールデンタイム枠へ順番に予約する。
      既に直近で投稿済み、または未来の予約枠が埋まっている場合は、そのさらに後ろの空きゴールデンタイム枠へ自動連結する。
    """
    if count <= 0:
        return []
    if immediate_all:
        return [None] * count

    jst_tz = dt.timezone(dt.timedelta(hours=9))
    if now_utc is None:
        now_utc = dt.datetime.now(dt.timezone.utc)
    now_jst = now_utc.astimezone(jst_tz)

    latest_scheduled_utc: dt.datetime | None = None
    for h in history.values():
        if not h.get("youtube_video_id"):
            continue
        pub_dt = _parse_iso_datetime(str(h.get("youtube_publish_at") or "")) or _parse_iso_datetime(
            str(h.get("youtube_uploaded_at") or "")
        )
        if pub_dt and (latest_scheduled_utc is None or pub_dt > latest_scheduled_utc):
            latest_scheduled_utc = pub_dt

    schedule: list[str | None] = []
    min_gap = dt.timedelta(hours=YOUTUBE_MIN_GAP_HOURS)

    if latest_scheduled_utc is None or (now_utc - latest_scheduled_utc) >= min_gap:
        # 直近4時間以内に公開された動画がなく、未来の予約もなければ1本目は即時公開
        schedule.append(None)
        cursor_jst = now_jst + dt.timedelta(hours=3)
    else:
        # 直近で公開済み、または未来に予約済みの動画がある場合は、最後の公開予定時刻の後ろからスロットを探す
        base_utc = max(now_utc + dt.timedelta(minutes=30), latest_scheduled_utc + dt.timedelta(hours=2, minutes=30))
        cursor_jst = base_utc.astimezone(jst_tz)

    while len(schedule) < count:
        next_slot_jst = _next_golden_slot_jst(cursor_jst)
        slot_utc = next_slot_jst.astimezone(dt.timezone.utc)
        schedule.append(slot_utc.strftime("%Y-%m-%dT%H:%M:%SZ"))
        # 次の動画はその次のゴールデンタイム枠に入るようカーソルを2時間半進める
        cursor_jst = next_slot_jst + dt.timedelta(hours=2, minutes=30)

    return schedule


def format_publish_at_jst_label(publish_at_iso: str | None) -> str:
    """ログ表示用に予約時刻を日本時間（JST）の分かりやすい文字列に変換する。"""
    if not publish_at_iso:
        return "即時公開 (public)"
    dt_utc = _parse_iso_datetime(publish_at_iso)
    if not dt_utc:
        return f"予約公開 ({publish_at_iso})"
    jst_tz = dt.timezone(dt.timedelta(hours=9))
    dt_jst = dt_utc.astimezone(jst_tz)
    return f"予約公開 ({dt_jst.strftime('%Y-%m-%d %H:%M')} JST)"


def upload_video_to_youtube(
    mp4_path: Path,
    article: dict[str, Any],
    access_token: str,
    privacy_status: str = "public",
    publish_at: str | None = None,
    cta_info: dict[str, Any] | None = None,
) -> str:
    """
    YouTube Data API v3 の Resumable Upload プロトコルを用いて MP4 動画をアップロードし、
    発行された YouTube Video ID を返す（標準ライブラリのみ）。
    `publish_at` (ISO 8601 UTC文字列) が指定された場合はスケジュール予約公開 (`private` + `publishAt`) として登録する。
    """
    title, description, tags = build_youtube_metadata(article, cta_info=cta_info)
    file_size = mp4_path.stat().st_size

    status_block: dict[str, Any] = {
        "selfDeclaredMadeForKids": False,
    }
    if publish_at:
        # YouTube API の仕様上、publishAt（予約投稿）を使う場合は privacyStatus を "private" にする必要がある
        status_block["privacyStatus"] = "private"
        status_block["publishAt"] = publish_at
    else:
        status_block["privacyStatus"] = privacy_status

    metadata = {
        "snippet": {
            "title": title,
            "description": description,
            "tags": tags,
            "categoryId": "20",  # Gaming
            "defaultLanguage": "ja",
            "defaultAudioLanguage": "ja",
        },
        "status": status_block,
    }
    meta_bytes = json.dumps(metadata, ensure_ascii=False).encode("utf-8")

    init_url = "https://www.googleapis.com/upload/youtube/v3/videos?uploadType=resumable&part=snippet,status"
    init_req = urllib.request.Request(
        init_url,
        data=meta_bytes,
        headers={
            "Authorization": f"Bearer {access_token}",
            "Content-Type": "application/json; charset=UTF-8",
            "X-Upload-Content-Length": str(file_size),
            "X-Upload-Content-Type": "video/mp4",
        },
        method="POST",
    )

    try:
        with urllib.request.urlopen(init_req, timeout=30) as resp:
            upload_url = resp.headers.get("Location")
    except urllib.error.HTTPError as e:
        err_body = ""
        try:
            err_body = e.read().decode("utf-8", errors="replace")
        except Exception:
            pass
        raise RuntimeError(f"YouTube Upload 初期化エラー (HTTP {e.code}): {err_body}") from e

    if not upload_url:
        raise RuntimeError("YouTube Resumable Upload の Location URL が取得できませんでした。")

    video_bytes = mp4_path.read_bytes()
    put_req = urllib.request.Request(
        upload_url,
        data=video_bytes,
        headers={
            "Authorization": f"Bearer {access_token}",
            "Content-Length": str(file_size),
            "Content-Type": "video/mp4",
        },
        method="PUT",
    )

    try:
        with urllib.request.urlopen(put_req, timeout=300) as resp:
            res_json = json.loads(resp.read().decode("utf-8"))
            video_id = str(res_json.get("id") or "").strip()
            if not video_id:
                raise RuntimeError(f"レスポンスに動画IDが含まれていません: {res_json}")
            return video_id
    except urllib.error.HTTPError as e:
        err_body = ""
        try:
            err_body = e.read().decode("utf-8", errors="replace")
        except Exception:
            pass
        raise RuntimeError(f"YouTube 動画データ送信エラー (HTTP {e.code}): {err_body}") from e


def interactive_youtube_setup() -> None:
    """`python make_short.py --youtube-setup` 実行時の対話式セットアップウィザード。"""
    load_dotenv()
    print("\n" + "=" * 72)
    print("🎬 YouTube Shorts 自動アップロード 初回セットアップ")
    print("=" * 72)
    creds = get_youtube_client_credentials()
    if not creds:
        print(
            "\n【事前準備（Google Cloud Console で1回だけ行います・無料）】\n"
            "1. https://console.cloud.google.com/ を開き、プロジェクトを作成（または選択）\n"
            "2. 「APIとサービス」＞「ライブラリ」から『YouTube Data API v3』を検索して「有効にする」\n"
            "3. 「APIとサービス」＞「OAuth 同意画面」を設定（外部 / テストユーザーに自分のGoogleアカウントを追加）\n"
            "4. 「APIとサービス」＞「認証情報」＞「認証情報を作成」＞「OAuth クライアント ID」\n"
            "   - アプリケーションの種類: 『デスクトップ アプリ』\n"
            "5. 発行された JSON（client_secret_xxx.json）をこのフォルダ（D:\\antigrav\\svngs）に置くか、\n"
            "   以下に クライアントID と クライアントシークレット を貼り付けてください。\n"
        )
        cid = input("YOUTUBE_CLIENT_ID を入力してください: ").strip()
        csec = input("YOUTUBE_CLIENT_SECRET を入力してください: ").strip()
        if not cid or not csec:
            print("[ERROR] クライアントIDまたはシークレットが空のため中断しました。", file=sys.stderr)
            sys.exit(1)
        save_env_var("YOUTUBE_CLIENT_ID", cid)
        save_env_var("YOUTUBE_CLIENT_SECRET", csec)
        creds = (cid, csec)

    run_youtube_oauth_flow(creds[0], creds[1])
    print("\n[DONE] セットアップ完了！次回から `python make_short.py` で自動的にYouTubeへ公開投稿＆MP4削除が行われます。")


def score_article_for_shorts(article: dict[str, Any]) -> float:
    """
    YouTube Shorts の実測アナリティクスに基づき、1,000再生超え＆サイト誘導・アフィリエイト成約が
    出やすい「鉄板テーマ記事」を優先するためのスコアを計算する。
    - 加点:
      1) 全FPS層に刺さる設定・エイム理論 (DPI, 感度, 振り向き, トラッキング, マイクロフリック, 脱力, 持ち方)
      2) 購買直結のデバイス比較・組み合わせ (ガラスパッド, ソール, ARTISAN, Viper, SUPERLIGHT, OP1, Wallhack 等)
      3) 登場デバイス (`devices`) が登録されている記事（画面上部に登場デバイスバッジが表示される）
      4) 元スレッドのコメント数・スコア
    - 減点:
      海外ローカル店舗や個人の身の上話（Best Buy, ギフト券, 盗難, アレルギー, カスタムペイント代行 等）
    """
    title = str(article.get("title_ja") or "")
    hook = str(article.get("hook_ja") or "")
    devs = article.get("devices") or []
    dev_names = " ".join(str(d.get("name") or "") for d in devs if isinstance(d, dict))
    text = f"{title} {hook} {dev_names}".lower()

    score = 0.0

    # 1. 台本行数が充実している（5行以上）記事を最優先ベースにする
    script_len = len(article.get("short_script") or [])
    if script_len >= 5:
        score += 100.0

    # 2. 登場デバイス数ボーナス（画面上部バッジ表示＆アフィリエイト成約に直結）
    if devs:
        score += min(len(devs), 4) * 12.0

    # 3. 1,000再生超え実績のある鉄板キーワード加点
    high_impact_keywords = [
        ("dpi", 28.0),
        ("感度", 22.0),
        ("センシ", 22.0),
        ("ローセンシ", 24.0),
        ("ハイセンシ", 24.0),
        ("ハイセンス", 20.0),
        ("低感度", 22.0),
        ("高感度", 22.0),
        ("振り向き", 20.0),
        ("ガラス", 26.0),
        ("ソール", 26.0),
        ("ptfe", 18.0),
        ("u9", 18.0),
        ("jade", 18.0),
        ("obsidian", 18.0),
        ("artisan", 25.0),
        ("零", 20.0),
        ("飛燕", 20.0),
        ("疾風", 20.0),
        ("雷電", 20.0),
        ("99式", 20.0),
        ("viper", 25.0),
        ("superlight", 25.0),
        ("gpx", 24.0),
        ("deathadder", 20.0),
        ("wallhack", 22.0),
        ("sp-004", 22.0),
        ("op1", 22.0),
        ("zowie", 18.0),
        ("pulsar", 18.0),
        ("lamzu", 18.0),
        ("kovaak", 16.0),
        ("voltaic", 16.0),
        ("トラッキング", 16.0),
        ("マイクロフリック", 18.0),
        ("フリック", 14.0),
        ("クロスヘア", 22.0),
        ("頭に合っている", 22.0),
        ("外す", 18.0),
        ("カクつき", 20.0),
        ("ブレ", 18.0),
        ("脱力", 18.0),
        ("力み", 16.0),
        ("手首", 16.0),
        ("前腕", 16.0),
        ("腕", 14.0),
        ("実戦", 20.0),
        ("1v1", 18.0),
        ("プリエイム", 18.0),
        ("デメリット", 20.0),
        ("つかみ持ち", 18.0),
        ("つまみ持ち", 18.0),
        ("かぶせ持ち", 18.0),
        ("グリップ", 14.0),
        ("軽量", 16.0),
        ("比較", 15.0),
        ("おすすめ", 14.0),
        ("移行", 14.0),
        ("valorant", 18.0),
        ("apex", 18.0),
        ("overwatch", 14.0),
        ("cs2", 14.0),
    ]
    for kw, pts in high_impact_keywords:
        if kw in text:
            score += pts

    # 4. ニッチすぎる個人雑談・海外店舗固有ネタ・マイナーシナリオ探しは後回しにする減点
    low_appeal_keywords = [
        ("盗難", -45.0),
        ("ギフト券", -45.0),
        ("best buy", -45.0),
        ("インシャラー", -40.0),
        ("アレルギー", -35.0),
        ("ペイント代行", -30.0),
        ("見つからない", -30.0),
        ("って良いの", -30.0),
        ("カスタムペイント", -25.0),
        ("探す方法", -25.0),
        ("roblox", -25.0),
        ("krunker", -25.0),
        ("偽物", -20.0),
        ("aliexpress", -20.0),
    ]
    for kw, penalty in low_appeal_keywords:
        if kw in text:
            score += penalty

    # 5. 元スレッドのコメント数による微調整（最大+15点）
    num_comments = int(article.get("num_comments") or 0)
    score += min(num_comments, 50) * 0.3

    return score


def select_balanced_shorts_batch(
    candidates: list[dict[str, Any]],
    budget: int,
) -> list[dict[str, Any]]:
    """
    スコア順ソート済みの候補記事リストから、デバイス系（MouseReview / MousepadReview）と
    エイム理論・感度系（FPSAimTrainer）を 3 : 2 の黄金比率（[Gear, Aim, Gear, Aim, Gear]）で
    交互にピックアップする。
    - デバイス系でアフィリエイト成約を狙いつつ、全FPS層に刺さるエイム・感度論争を混ぜることで
      コメント欄の議論と視聴者層拡大（1,350再生の壁突破）を同時に実現する。
    """
    if budget <= 0 or not candidates:
        return []

    gear_pool = [a for a in candidates if a.get("subreddit") != "FPSAimTrainer"]
    aim_pool = [a for a in candidates if a.get("subreddit") == "FPSAimTrainer"]

    selected: list[dict[str, Any]] = []
    g_idx = 0
    a_idx = 0
    slot = 0

    # 5本周期で [Gear, Aim, Gear, Aim, Gear] の順にピックアップ（片方が尽きたらもう片方で埋める）
    pattern_prefer_aim = (False, True, False, True, False)
    while len(selected) < budget and (g_idx < len(gear_pool) or a_idx < len(aim_pool)):
        want_aim = pattern_prefer_aim[slot % len(pattern_prefer_aim)]
        slot += 1
        if want_aim and a_idx < len(aim_pool):
            selected.append(aim_pool[a_idx])
            a_idx += 1
        elif not want_aim and g_idx < len(gear_pool):
            selected.append(gear_pool[g_idx])
            g_idx += 1
        elif g_idx < len(gear_pool):
            selected.append(gear_pool[g_idx])
            g_idx += 1
        elif a_idx < len(aim_pool):
            selected.append(aim_pool[a_idx])
            a_idx += 1

    return selected


def _parse_max_uploads_arg(argv: list[str]) -> int:
    """コマンドライン引数 `--max-uploads N` または環境変数 `YOUTUBE_MAX_UPLOADS_PER_RUN` から1回あたりの上限を取得する。"""
    for i, arg in enumerate(argv):
        if arg == "--max-uploads" and i + 1 < len(argv):
            try:
                return max(0, int(argv[i + 1]))
            except ValueError:
                pass
        elif arg.startswith("--max-uploads="):
            try:
                return max(0, int(arg.split("=", 1)[1]))
            except ValueError:
                pass
    env_val = (os.environ.get("YOUTUBE_MAX_UPLOADS_PER_RUN") or "").strip()
    if env_val:
        try:
            return max(0, int(env_val))
        except ValueError:
            pass
    return DEFAULT_MAX_UPLOADS_PER_RUN


def main() -> None:
    if "--self-test" in sys.argv:
        assert format_srt_time(65.432) == "00:01:05,432"
        assert "アーティザン" in to_voicevox_reading("ARTISANのパッド")
        assert "キークロン エムシックス" in to_voicevox_reading("Keychron M6が候補")
        assert "スーパーストライク" in to_voicevox_reading("Superstrike X3")
        t, d, tags = build_youtube_metadata({
            "id": "demo",
            "title_ja": "【検証】ガラスマウスパッドのメリットと弱点まとめ",
            "hook_ja": "海外Redditで話題のガラスパッド議論を要約！",
            "consensus_points": ["初動が軽い", "アームカバー必須"],
            "devices": [{"name": "Wallhack SP-004"}],
            "subreddit": "MousepadReview",
        })
        assert t.endswith("#Shorts") and len(t) <= 100
        assert "VOICEVOX:ずんだもん" in d and "Wallhack SP-004" in d
        assert "Shorts" in tags
        # 予約投稿スケジュールのテスト（1本目は即時、2本目以降はJSTゴールデンタイム予約）
        test_now = dt.datetime(2026, 11, 5, 0, 0, 0, tzinfo=dt.timezone.utc)  # 09:00 JST
        sched_empty = plan_youtube_publish_schedule(3, {}, immediate_all=False, now_utc=test_now)
        assert sched_empty[0] is None
        assert sched_empty[1] == "2026-11-05T03:15:00Z"  # 12:15 JST
        assert sched_empty[2] == "2026-11-05T09:00:00Z"  # 18:00 JST
        # 直近投稿ありの場合は1本目から予約枠に入ることを確認
        sched_recent = plan_youtube_publish_schedule(
            2,
            {"prev": {"youtube_video_id": "v1", "youtube_uploaded_at": "2026-11-04T23:00:00Z"}},
            immediate_all=False,
            now_utc=test_now,
        )
        assert sched_recent[0] == "2026-11-05T03:15:00Z"
        assert sched_recent[1] == "2026-11-05T09:00:00Z"
        # 鉄板テーマ優先スコアリングのテスト
        high_art = {
            "title_ja": "400DPIから1600DPIへ移行すべきか？ガラスパッドとViper V3 Proの比較",
            "devices": [{"name": "Razer Viper V3 Pro"}],
            "short_script": [{}] * 8,
        }
        low_art = {
            "title_ja": "Best Buyのギフト券で盗難被害の代替え機探し",
            "devices": [],
            "short_script": [{}] * 8,
        }
        assert score_article_for_shorts(high_art) > score_article_for_shorts(low_art) + 80
        # ノー・アウトロ（最終締め挨拶カット）＆上部特大CTAバナーのテスト
        sample_8 = [{"speaker": "zundamon", "text": f"セリフ{i}"} for i in range(1, 8)] + [
            {"speaker": "zundamon", "text": "みんなも試してみるのだ！"}
        ]
        trimmed = trim_outro_script(sample_8)
        assert len(trimmed) == 7 and trimmed[-1]["text"] == "セリフ7"
        ass_test = build_ass_subtitles(
            {"title_ja": "テストタイトル", "devices": [{"name": "Viper V3 Pro"}]},
            [
                {"speaker": "zundamon", "text": "1行目", "start": 0.0, "end": 2.0},
                {"speaker": "tsumugi", "text": "最後の有益な結論だよ！", "start": 2.0, "end": 4.5},
            ],
            4.65,
        )
        assert "TopCtaBig" in ass_test and "『エイム沼の海外ログ』" in ass_test
        # 日本語テロップ改行エンジン（文節認識・禁則処理・英語製品名保護・括弧保護・幅上限）の回帰テスト
        wrap_checks = [
            ("疾風乙ユーザーがFPS向けに選ぶべきコントロール系ガラスマウスパッドの最適解", 15, ["ガラ\\Nス", "マウスパッ\\Nド"]),
            ("疾風乙から移行できるガラスパッドってないのだ？", 13, ["移行で\\Nきる", "パッドっ\\Nて"]),
            ("海外勢の結論は「アンダーフリック」と「力みをなくすこと」だよ！", 13, ["アンダーフ\\Nリック", "力みをな\\Nくす"]),
            ("予算50ドルでLogicool G9風のマウスを探す海外勢、最終的に選んだのはPulsar Mini", 15, ["選んだの\\Nは", "Pulsar\\NMini"]),
            ("100gから28gの超軽量マウスに変えたらVALORANTがボロボロに…これって普通？", 15, ["\\N…"]),
            ("それは『ドッジ（被弾回避）』の練習が足りてないのかもだよ！", 13, ["』\\Nの", "足りてないの\\Nかも"]),
            ("ただ、慣れるまで数週間から数ヶ月かかる人もいるから、焦らず続けるのがコツだよ！", 13, ["数ヶ\\N月"]),
            ("Abyss Gamingは送料15ドル前後で割引コードも使えるんだよね。", 13, ["15ドル前\\N後"]),
            ("無理にスピードを出そうとしてスコアガチャになっちゃってるんだよね！", 13, ["スコ\\Nアガチャ"]),
            ("零が遅いと感じるならLGG Saturn Proもおすすめされてるよ！", 13, ["Saturn\\NPro"]),
            ("結論から言うと、今の時期だとちょっと微妙かもだよ！", 13, ["今の\\N時期"]),
            ("どうしてPulsar Miniになったのだ？", 13, ["Pulsar\\NMini", "どうして\\NPulsar"]),
            ("10年愛用のハードパッドからの乗り換え先、ガラス製かARTISAN 飛燕か？", 15, ["乗り換え\\N先"]),
            ("ATKやMCHOSEなどの格安中華マウスはなぜ超高性能で安いのか？背景と注意点まとめ", 15, ["格安中\\N華"]),
            ("Razer Basilisk V3 Pro 35K対Logicool G502 X LIGHTSPEEDの比較検討", 15, ["Logicool\\NG502"]),
        ]
        for raw_txt, max_c, forbidden_pats in wrap_checks:
            wrapped = wrap_japanese_telop(raw_txt, max_chars=max_c)
            # 空白以外の文字が1文字も失われないこと
            assert re.sub(r"\s+", "", raw_txt) == re.sub(r"\s+", "", wrapped.replace(r"\N", "")), wrapped
            for fpat in forbidden_pats:
                assert fpat not in wrapped, f"forbidden break {fpat!r} in {wrapped!r}"
            for seg in wrapped.split(r"\N"):
                assert seg and seg[0] not in _TELOP_LEADING_FORBIDDEN, f"leading forbidden in {wrapped!r}"
                assert seg[-1] not in _TELOP_TRAILING_FORBIDDEN, f"trailing forbidden in {wrapped!r}"
                assert _visual_len(seg) <= max_c * 1.20, f"line too wide ({_visual_len(seg):.1f}): {seg!r}"
        # 長文デバイスバッジが980px座布団に収まるよう自動フォント縮小されることを確認
        ass_long_dev = build_ass_subtitles(
            {"title_ja": "テスト", "devices": []},
            [{
                "speaker": "zundamon",
                "text": "1行目",
                "start": 0.0,
                "end": 2.0,
                "matched_device": "■ 登場デバイス：The Mousepad Company AutoCAD Shortcuts Pad 【高評価】",
            }],
            2.15,
        )
        assert re.search(r"DevicePill,,0,0,0,,\{\\fad\(150,150\)\\an5\\pos\(540,\d+\)\\fs(?:2[6-9]|3[0-9])\}", ass_long_dev), ass_long_dev
        # デバイス系 3 : エイム理論系 2 の黄金比ピックアップテスト
        mock_cands = [
            {"id": "g1", "subreddit": "MouseReview"},
            {"id": "g2", "subreddit": "MousepadReview"},
            {"id": "g3", "subreddit": "MouseReview"},
            {"id": "g4", "subreddit": "MouseReview"},
            {"id": "a1", "subreddit": "FPSAimTrainer"},
            {"id": "a2", "subreddit": "FPSAimTrainer"},
            {"id": "a3", "subreddit": "FPSAimTrainer"},
        ]
        picked_5 = select_balanced_shorts_batch(mock_cands, 5)
        assert [x["id"] for x in picked_5] == ["g1", "a1", "g2", "a2", "g3"]
        # 自動マージ（shorts / pipeline 双方の競合解決）＆安全パス判定のテスト
        assert _is_allowed_auto_sync_path("data/articles.json")
        assert _is_allowed_auto_sync_path("data/shorts_history.json")
        assert _is_allowed_auto_sync_path("dist/articles/abc.html")
        assert not _is_allowed_auto_sync_path("pipeline.py")
        assert not _is_allowed_auto_sync_path("data/glossary.csv")

        rem_arts_mock = [
            {"id": "a1", "title_ja": "リモート最新タイトル", "status": "published"},
            {"id": "a2", "title_ja": "リモート新規記事", "status": "draft"},
        ]
        loc_arts_mock = [
            {
                "id": "a1",
                "title_ja": "旧タイトル",
                "status": "published",
                "short_generated": True,
                "short_generated_at": "2026-12-16T01:00:00+00:00",
                "youtube_video_id": "VID_LOCAL",
                "youtube_url": "https://youtube.com/shorts/VID_LOCAL",
                "youtube_uploaded_at": "2026-12-16T01:01:00+00:00",
                "youtube_publish_at": "2026-12-20T22:30:00Z",
            },
        ]
        rem_hist_mock = {"a0": {"id": "a0", "title_ja": "過去動画", "short_generated": True, "youtube_video_id": "VID_OLD"}}
        loc_hist_mock = {
            "a0": {"id": "a0", "title_ja": "過去動画", "short_generated": True, "youtube_video_id": "VID_OLD"},
            "a1": {
                "id": "a1",
                "title_ja": "旧タイトル",
                "short_generated": True,
                "short_generated_at": "2026-12-16T01:00:00+00:00",
                "youtube_video_id": "VID_LOCAL",
                "youtube_url": "https://youtube.com/shorts/VID_LOCAL",
                "youtube_uploaded_at": "2026-12-16T01:01:00+00:00",
                "youtube_publish_at": "2026-12-20T22:30:00Z",
            },
        }
        # shorts モード: リモートの新記事＆更新タイトルを維持しつつローカルのYouTube履歴を統合
        m_arts_s, m_hist_s = merge_articles_and_shorts(rem_arts_mock, loc_arts_mock, rem_hist_mock, loc_hist_mock, mode="shorts")
        assert [x["id"] for x in m_arts_s] == ["a1", "a2"]
        assert m_arts_s[0]["title_ja"] == "リモート最新タイトル"
        assert m_arts_s[0]["youtube_video_id"] == "VID_LOCAL"
        assert m_arts_s[0]["youtube_publish_at"] == "2026-12-20T22:30:00Z"
        assert set(m_hist_s.keys()) == {"a0", "a1"}
        # pipeline モード: CI側（ローカル）の新記事を維持しつつ、リモートにプッシュされたYouTube履歴を統合
        m_arts_p, m_hist_p = merge_articles_and_shorts(loc_arts_mock, rem_arts_mock, loc_hist_mock, rem_hist_mock, mode="pipeline")
        assert [x["id"] for x in m_arts_p] == ["a1", "a2"]
        assert m_arts_p[0]["title_ja"] == "リモート最新タイトル"
        assert m_arts_p[0]["youtube_video_id"] == "VID_LOCAL"
        assert set(m_hist_p.keys()) == {"a0", "a1"}
        # OS排他ロックの取得・解放後再取得テスト
        with tempfile.TemporaryDirectory() as lock_tmp:
            t_lock = Path(lock_tmp) / "_tmp_test.lock"
            fd1 = acquire_single_instance_lock(t_lock)
            assert fd1 is not None
            release_single_instance_lock(fd1)
            fd2 = acquire_single_instance_lock(t_lock)
            assert fd2 is not None
            release_single_instance_lock(fd2)
        print("SHORT_SELF_TEST_OK")
        return

    load_dotenv()

    if "--run-batch-locked" in sys.argv:
        extra = [a for a in sys.argv[1:] if a != "--run-batch-locked"]
        sys.exit(run_shorts_batch_locked(extra))

    if "--git-sync-pull" in sys.argv:
        sys.exit(git_sync_pull())

    if "--git-sync-push" in sys.argv:
        mode = _parse_cli_value(sys.argv, "--mode", "shorts").strip().lower()
        if mode not in ("shorts", "pipeline"):
            mode = "shorts"
        commit_msg = _parse_cli_value(
            sys.argv,
            "--commit-msg",
            "chore: update shorts history and synced site",
        )
        try:
            max_retries = max(1, int(_parse_cli_value(sys.argv, "--max-retries", "3")))
        except ValueError:
            max_retries = 3
        sys.exit(git_sync_and_push(commit_msg=commit_msg, mode=mode, max_retries=max_retries))

    if "--youtube-setup" in sys.argv:
        interactive_youtube_setup()
        return

    own_lock_fd: int | None = None
    if os.environ.get("AIMLOG_RUN_LOCK_HELD") != "1":
        own_lock_fd = acquire_single_instance_lock()
        if own_lock_fd is None:
            print(
                "[WARN] 別の run_shorts.bat / make_short.py がすでに実行中です。"
                "多重起動によるデータ競合を防ぐため終了します。",
                file=sys.stderr,
            )
            sys.exit(2)

    try:
        _run_shorts_main(sys.argv)
    finally:
        release_single_instance_lock(own_lock_fd)


def _run_shorts_main(argv: list[str]) -> None:
    if not ARTICLES_FILE.exists():
        print("[ERROR] `data/articles.json` が見つかりません。先に `python pipeline.py` を実行してください。", file=sys.stderr)
        sys.exit(1)

    articles: list[dict[str, Any]] = json.loads(ARTICLES_FILE.read_text(encoding="utf-8"))
    history = load_shorts_history()
    if sync_state_between_articles_and_history(articles, history):
        save_articles_json(articles)
        save_shorts_history(history)

    target_articles = [a for a in articles if a.get("status") == "published"]
    if not target_articles:
        print("[INFO] `published` 状態の記事がないため、`draft` 記事を対象にします。")
        target_articles = list(articles)

    # 1,000再生超え＆アフィリエイト成約が出やすい鉄板テーマ（DPI・ガラスパッド・人気デバイス比較等）のスコア順で優先処理する
    target_articles.sort(
        key=lambda a: (score_article_for_shorts(a), a.get("created_at", "")),
        reverse=True,
    )

    force_regen = "--force" in sys.argv
    upload_only = "--upload-only" in sys.argv
    no_upload = "--no-upload" in sys.argv
    keep_mp4 = "--keep-mp4" in sys.argv or (os.environ.get("YOUTUBE_KEEP_MP4") or "").strip().lower() in ("1", "true", "yes")
    privacy_status = (os.environ.get("YOUTUBE_PRIVACY_STATUS") or "public").strip() or "public"
    max_uploads = _parse_max_uploads_arg(sys.argv)
    art_num_map, device_hub_by_key = build_cta_context(articles)

    # --- Step 1: 未生成記事のショート動画生成（一度生成した記事はMP4を消しても再生成しない） ---
    generated_count = 0
    if not upload_only:
        existing_ready_mp4s = sum(
            1 for art in target_articles
            if (SHORTS_OUT_DIR / f"{art['id']}.mp4").exists()
            and not (art.get("youtube_video_id") or history.get(str(art.get("id") or ""), {}).get("youtube_video_id"))
        )

        need_gen_articles = [
            art for art in target_articles
            if force_regen or not (
                art.get("short_generated")
                or history.get(str(art.get("id") or ""), {}).get("short_generated")
                or art.get("youtube_video_id")
                or (SHORTS_OUT_DIR / f"{art['id']}.mp4").exists()
            )
        ]

        # HDD圧迫＆長時間待機を防ぐため、`--all` 指定時以外は今回のアップロード上限（max_uploads）に必要な本数だけ生成する
        # さらに デバイス系(MouseReview/MousepadReview) 3 : エイム理論系(FPSAimTrainer) 2 の黄金比で交互に選出する
        if "--all" not in sys.argv and not force_regen and max_uploads > 0:
            gen_budget = max(0, max_uploads - existing_ready_mp4s)
            if len(need_gen_articles) > gen_budget:
                print(
                    f"[INFO] 未生成の公開記事が {len(need_gen_articles)} 件あります。"
                    f"HDD節約のため、今回のアップロード枠（最大{max_uploads}本、既存未投稿MP4 {existing_ready_mp4s}本）に合わせて "
                    f"デバイス系・エイム理論系をバランス良く {gen_budget} 本ピックアップして生成します。"
                )
                need_gen_articles = select_balanced_shorts_batch(need_gen_articles, gen_budget)
        else:
            need_gen_articles = select_balanced_shorts_batch(need_gen_articles, len(need_gen_articles))

        if need_gen_articles:
            if not check_prerequisites():
                sys.exit(1)
            bgm_path, se_paths = ensure_default_sound_assets()

            BG_DIR.mkdir(parents=True, exist_ok=True)
            bg_files: list[Path] = []
            for ext in ("*.mp4", "*.mov", "*.mkv", "*.webm"):
                bg_files.extend(sorted(BG_DIR.glob(ext)))
            if not bg_files:
                print("[WARN] `assets/bg/` に背景用の動画 (.mp4 等) が見つからないため、ダーク背景で動画を生成します。")
            else:
                random.shuffle(bg_files)
                print(f"[INFO] `assets/bg/` から背景動画 {len(bg_files)} 本を検出し、ランダム順に選択します。")

            last_bg: Path | None = None
            bg_pool: list[Path] = []
            for idx, art in enumerate(need_gen_articles):
                aid = str(art["id"])
                out_mp4 = SHORTS_OUT_DIR / f"{aid}.mp4"
                bg: Path | None = None
                if bg_files:
                    if not bg_pool:
                        bg_pool = list(bg_files)
                        random.shuffle(bg_pool)
                        # 2本以上素材がある場合は、前の周回の最後と同じ動画が連続しないよう調整
                        if len(bg_pool) > 1 and bg_pool[0] == last_bg:
                            bg_pool.append(bg_pool.pop(0))
                    bg = bg_pool.pop(0)
                    last_bg = bg
                print(f"\n[INFO] ({idx + 1}/{len(need_gen_articles)}) ショート動画生成開始: [{aid}] {art.get('title_ja')}")
                if bg:
                    print(f"  -> 使用する背景動画: {bg.name}")
                cta_info = resolve_article_cta_info(art, art_num_map, device_hub_by_key)
                build_short_for_article(art, bg, bgm_path, se_paths, out_mp4, cta_info=cta_info)
                if out_mp4.exists():
                    now_iso = dt.datetime.now(dt.timezone.utc).isoformat()
                    art["short_generated"] = True
                    art["short_generated_at"] = now_iso
                    sync_state_between_articles_and_history(articles, history)
                    save_articles_json(articles)
                    save_shorts_history(history)
                    generated_count += 1
        elif existing_ready_mp4s > 0:
            print(f"[INFO] 既に未アップロードの生成済みMP4が {existing_ready_mp4s} 本あるため、新規生成をスキップしてアップロードに進みます。")
        else:
            print("[INFO] すべての対象記事はショート動画生成済みです（生成済み動画はMP4削除後も再生成されません）。")

    # --- Step 2: YouTube Shorts への自動アップロード ＆ アップロード完了後の MP4 自動削除 ---
    uploaded_count = 0
    deleted_count = 0
    if not no_upload:
        pending_uploads: list[tuple[dict[str, Any], Path]] = []
        for art in target_articles:
            aid = str(art.get("id") or "").strip()
            if not aid:
                continue
            mp4_path = SHORTS_OUT_DIR / f"{aid}.mp4"
            already_uploaded = bool(
                art.get("youtube_video_id")
                or history.get(aid, {}).get("youtube_video_id")
            )
            if mp4_path.exists():
                if already_uploaded and not keep_mp4:
                    # 既にYouTube投稿済みの動画ファイルが残っていれば自動削除してHDDを空ける
                    try:
                        mp4_path.unlink()
                        deleted_count += 1
                        print(f"[CLEAN] YouTube投稿済みのローカル動画を削除しました: {mp4_path}")
                    except Exception as e:
                        print(f"[WARN] 動画削除失敗 ({mp4_path}): {e}", file=sys.stderr)
                elif not already_uploaded:
                    pending_uploads.append((art, mp4_path))

        if pending_uploads:
            # 予約投稿の公開順も デバイス系 3 : エイム理論系 2 の交互順になるよう整列する
            balanced_upload_arts = select_balanced_shorts_batch(
                [art for art, _ in pending_uploads],
                len(pending_uploads),
            )
            mp4_by_id = {str(art.get("id")): p for art, p in pending_uploads}
            pending_uploads = [(art, mp4_by_id[str(art.get("id"))]) for art in balanced_upload_arts]
            try:
                access_token = get_youtube_access_token()
            except Exception as e:
                print(f"[WARN] YouTube OAuth 認証に失敗したためアップロードをスキップしました: {e}", file=sys.stderr)
                access_token = None

            if not access_token:
                print(
                    "\n[INFO] YouTube 自動アップロードを行うには、初回のみ以下のコマンドでOAuth設定を行ってください：\n"
                    "       python make_short.py --youtube-setup\n"
                    f"       （未アップロードの動画 {len(pending_uploads)} 本は {SHORTS_OUT_DIR} に保持されています）"
                )
            else:
                to_upload = pending_uploads[:max_uploads] if max_uploads > 0 else []
                immediate_all = "--now" in sys.argv
                schedule_list = plan_youtube_publish_schedule(
                    len(to_upload),
                    history,
                    immediate_all=immediate_all,
                )
                mode_desc = "全件即時公開 (--now)" if immediate_all else "連投ロック防止・ゴールデンタイム自動予約モード (07:30 / 12:15 / 18:00 / 21:00 JST)"
                print(
                    f"\n[INFO] YouTube Shorts 自動アップロードを開始します "
                    f"(対象: {len(to_upload)}/{len(pending_uploads)}本 / モード: {mode_desc})"
                )
                for idx, ((art, mp4_path), pub_at) in enumerate(zip(to_upload, schedule_list), start=1):
                    aid = str(art["id"])
                    pub_label = format_publish_at_jst_label(pub_at)
                    print(f"  -> ({idx}/{len(to_upload)}) アップロード中 [{pub_label}]: [{aid}] {art.get('title_ja')} ...")
                    try:
                        cta_info = resolve_article_cta_info(art, art_num_map, device_hub_by_key)
                        video_id = upload_video_to_youtube(
                            mp4_path,
                            art,
                            access_token,
                            privacy_status=privacy_status,
                            publish_at=pub_at,
                            cta_info=cta_info,
                        )
                        yt_url = f"https://youtube.com/shorts/{video_id}"
                        now_iso = dt.datetime.now(dt.timezone.utc).isoformat()
                        effective_pub_at = pub_at or now_iso
                        art["short_generated"] = True
                        art["youtube_video_id"] = video_id
                        art["youtube_url"] = yt_url
                        art["youtube_uploaded_at"] = now_iso
                        art["youtube_publish_at"] = effective_pub_at
                        sync_state_between_articles_and_history(articles, history)
                        save_articles_json(articles)
                        save_shorts_history(history)
                        uploaded_count += 1
                        print(f"  [OK] YouTubeアップロード完了 ({pub_label}): {yt_url}")

                        if not keep_mp4:
                            try:
                                mp4_path.unlink()
                                deleted_count += 1
                                print(f"  [CLEAN] HDD容量節約のためアップロード済みMP4を削除しました: {mp4_path}")
                            except Exception as del_err:
                                print(f"  [WARN] MP4削除失敗 ({mp4_path}): {del_err}", file=sys.stderr)
                    except Exception as up_err:
                        err_msg = str(up_err)
                        print(f"  [WARN] YouTubeアップロード失敗 ({aid}): {err_msg}", file=sys.stderr)
                        if "quotaExceeded" in err_msg or "uploadLimitExceeded" in err_msg:
                            print("  [INFO] YouTube API の1日あたりアップロード上限に達したため、残りは次回実行時に持ち越します。")
                            break

    if generated_count > 0 or uploaded_count > 0:
        try:
            import pipeline
            pipeline.build_site(articles, master=pipeline.load_product_master())
            print("[INFO] トップページの『注目スレッド』を最新のショート動画に合わせて更新しました。")
        except Exception as build_err:
            print(f"[WARN] サイトHTMLの再生成に失敗しました: {build_err}", file=sys.stderr)

    print(
        f"\n[DONE] 処理完了！（新規動画生成: {generated_count}本 / "
        f"YouTube投稿: {uploaded_count}本 / HDD解放削除: {deleted_count}本）"
    )


if __name__ == "__main__":
    main()


