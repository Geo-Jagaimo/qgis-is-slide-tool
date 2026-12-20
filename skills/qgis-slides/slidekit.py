# -*- coding: utf-8 -*-
"""
slidekit — QGIS のマップキャンバス用スライドに、スライドを追加・整理するための補助ライブラリ

デッキの決まり
    スライド 1 枚 = プロジェクトの空間ブックマーク（名前が数字で始まる）+ 同じ名前の地図テーマ
    文字は、スライドごとの注記レイヤに「地図上の単位」の大きさで置く

使い方（QGIS の Python から。Mapsuke のコードブロックでも同じ）
    import runpy
    kit = runpy.run_path("<このファイルのパス>")
    deck = kit["Deck"](iface)
    print(deck.describe())
    r = deck.add_card("タイトル", bullets=["要点1", "要点2"])
    print(r)
    deck.preview(r["name"])

座標はすべてプロジェクトの座標参照系。大きさの単位 u は「スライド枠の高さの 1/100」。
QGIS 3.44（Qt5）で動作を確認。Qt6 でも動くように、列挙はスコープつきの名前で書いている。
"""

import base64
import contextlib
import json
import math
import os
import re
import tempfile

from qgis.core import (
    Qgis,
    QgsAnnotationLayer,
    QgsAnnotationPointTextItem,
    QgsAnnotationPolygonItem,
    QgsBookmark,
    QgsCategorizedSymbolRenderer,
    QgsCoordinateTransform,
    QgsExpression,
    QgsExpressionContext,
    QgsExpressionContextUtils,
    QgsFeature,
    QgsFeatureRequest,
    QgsFillSymbol,
    QgsGeometry,
    QgsLayerTreeGroup,
    QgsLayoutExporter,
    QgsLineString,
    QgsLineSymbol,
    QgsMapRendererCustomPainterJob,
    QgsMapSettings,
    QgsMapThemeCollection,
    QgsMarkerSymbol,
    QgsPoint,
    QgsPointXY,
    QgsPolygon,
    QgsProcessingUtils,
    QgsProject,
    QgsRectangle,
    QgsReferencedRectangle,
    QgsRendererCategory,
    QgsTextFormat,
    QgsVectorLayer,
)
from qgis.PyQt.QtCore import QSize, Qt
from qgis.PyQt.QtGui import QColor, QFont, QFontDatabase, QFontMetricsF, QImage, QPainter

__version__ = "0.1.0"

SLIDE_RE = re.compile(r"^\s*(\d+)[\s._:：\-]*(.*)$")
ASPECT = 16.0 / 9.0
WIDTH_U = 100.0 * ASPECT  # スライド枠の幅（u）
OWNER_KEY = "qgis_slides/bookmark"  # slidekit が作ったレイヤに付ける目印（値はブックマークの ID）
KIND_KEY = "qgis_slides/kind"
FOCUS_KEY = "qgis_slides/focus"
PANEL_KEY = "qgis_slides/panel"
BOOKMARK_GROUP = "スライド"
FRAMES_LAYER_NAME = "スライド枠"
PAGES_LAYER_NAME = "スライド一覧"  # 印刷レイアウトの地図帳で使うレイヤ（スライド 1 枚 = 1 地物）

FAMILIES = [
    "LINE Seed JP",
    "Hiragino Kaku Gothic ProN",
    "Hiragino Sans",
    "Yu Gothic UI",
    "Yu Gothic",
    "Meiryo",
    "Noto Sans JP",
    "Noto Sans CJK JP",
    "IPAexGothic",
    "IPAGothic",
]
FONT_FOLDER = "fonts"  # プロジェクトと同じ場所の、書体を入れたフォルダ（LINE Seed JP を同梱）

# 色は MIERUNE Slide Design System に合わせる（デモのスライドと同じ）
STYLE = {
    "text": "#141414",  # 見出し・本文（黒 92%）
    "muted": "#333333",  # セクション名・注釈（黒 80%）
    "half": "#808080",  # 出典など（黒 50%）
    "accent": "#3D38F5",  # セクションマーカー、箇条書きの印
    "accent2": "#44A8F9",  # 列の見出しの印（青）
    "accent3": "#6D5AFF",  # 列の見出しの印（紫）
    "rail_top": "#44A8F9",  # 左端のレール（上の色。上から黒が重なる）
    "rail_bottom": "#6D5AFF",
    "card": "255,255,255,255",
    "panel": "255,255,255,255",
    "highlight": "#44A8F9",  # highlight_style で目立たせる地物
    "rest": "#f5f7f9",  # そのほかの地物
    "rest_line": "#c5cdd3",
}
RAIL_U = 30 / 10.8  # 左端のレールの幅（1080px の画面で 30px）

# 大きさと位置は、1920x1080 の画面での px（デザインシステムの値）を u に直して使う
PX = 1 / 10.8
MARGIN_U = 88 * PX
H1, BODY, SUB, EYEBROW, SECTION_SIZE, STATEMENT = (v * PX for v in (96, 60, 48, 40, 36, 152))
PANEL_U = 72.0  # 地図スライドで文字を置く面の幅（u）

# 行頭・行末に置かない文字（かんたんな禁則）
_NO_START = set("、。，．,.!?！？)）」』】〕］｝〉》・:;：；ー〜～…‥%％々ゝゞぁぃぅぇぉっゃゅょゎァィゥェォッャュョヮ")
_NO_END = set("(（「『【〔［｛〈《“‘")
# 英数字の並びとカタカナ語は、途中で折り返さない
_TOKEN = re.compile(r"[A-Za-z0-9_@#$&+\-./:=~%']+|[\u30a1-\u30fa\u30fc]+|\s+|.", re.S)


def _map_units():
    return Qgis.RenderUnit.MapUnits if hasattr(Qgis, "RenderUnit") else 1


def _font_families():
    try:
        names = QFontDatabase.families()
    except TypeError:
        names = QFontDatabase().families()
    # 同じ名前の書体が複数あると「LINE Seed JP [FWKS]」のように提供元が付くので、外して比べる
    return {re.sub(r"\s*\[[^\]]*\]$", "", n) for n in names}


def _load_project_fonts(project):
    """OS に LINE Seed JP がなければ、プロジェクトの fonts フォルダの書体を、この QGIS の起動中だけ読み込む。"""
    if FAMILIES[0] in _font_families() or not project.homePath():
        return
    folder = os.path.join(project.homePath(), FONT_FOLDER)
    if os.path.isdir(folder):
        for name in sorted(os.listdir(folder)):
            if name.lower().endswith((".ttf", ".otf")):
                QFontDatabase.addApplicationFont(os.path.join(folder, name))


class Typesetter:
    """文字幅を測って、行に分ける。幅の単位は em（文字の大きさ 1 に対する比）。"""

    PX = 200

    def __init__(self, families=None):
        self.families = list(families or FAMILIES)
        installed = _font_families()
        self.family = next((f for f in self.families if f in installed), None)
        self.fallback = self.family is None
        if self.family is None:
            self.family = QFont().defaultFamily()
        self._metrics = {}
        self._cache = {}

    def _fm(self, bold):
        if bold not in self._metrics:
            font = QFont(self.family)
            font.setBold(bool(bold))
            font.setPixelSize(self.PX)
            self._metrics[bold] = QFontMetricsF(font)
        return self._metrics[bold]

    def baseline(self, size, lh, bold=False):
        """行の箱（高さ size*lh）の上端から、ベースラインまでの距離。"""
        fm = self._fm(bool(bold))
        asc, desc = fm.ascent() / self.PX, fm.descent() / self.PX
        return (lh - asc - desc) * size / 2 + asc * size

    def width(self, text, bold=False):
        fm = self._fm(bool(bold))
        total = 0.0
        for ch in text:
            key = (ch, bool(bold))
            if key not in self._cache:
                self._cache[key] = fm.horizontalAdvance(ch) / self.PX
            total += self._cache[key]
        return total * 1.03  # 描画との誤差ぶんの余裕

    def wrap(self, text, max_em, bold=False):
        lines = []
        for para in str(text).split("\n"):
            start = len(lines)
            tokens = []
            for tok in _TOKEN.findall(para):
                if len(tok) > 1 and not tok.isspace() and self.width(tok, bold) > max_em:
                    tokens.extend(tok)  # 長すぎる英数字の並びは 1 文字ずつに分ける
                else:
                    tokens.append(tok)
            cur, cur_w = [], 0.0
            for tok in tokens:
                w = self.width(tok, bold)
                if not cur and tok.isspace():
                    continue
                if cur and cur_w + w > max_em and not tok.isspace():
                    carry = []
                    if tok[0] in _NO_START and len(cur) > 1:
                        carry.insert(0, cur.pop())
                    while len(cur) > 1 and cur[-1][-1] in _NO_END:
                        carry.insert(0, cur.pop())
                    while cur and cur[-1].isspace():
                        cur.pop()
                    lines.append("".join(cur))
                    cur = [t for t in carry if not t.isspace()] + [tok]
                    cur_w = self.width("".join(cur), bold)
                else:
                    cur.append(tok)
                    cur_w += w
            done = "".join(cur).rstrip()
            # 最終行が 1〜2 文字だけになるのを避ける（前の行から数文字送る）
            if lines and len(lines) > start and 0 < len(done) <= 2 and len(lines[-1]) >= 8:
                prev = lines[-1]
                k = 2
                while k < 5 and not self._can_break(prev[:-k], prev[-k:]):
                    k += 1
                if self._can_break(prev[:-k], prev[-k:]) and self.width(prev[-k:] + done, bold) <= max_em:
                    lines[-1], done = prev[:-k].rstrip(), prev[-k:].lstrip() + done
            lines.append(done)
        return lines

    @staticmethod
    def _can_break(a, b):
        if not a or not b or b[0] in _NO_START or a[-1] in _NO_END:
            return False
        if _script(a[-1]) == "kata" and _script(b[0]) == "kata":
            return False
        return not (a[-1].isascii() and b[0].isascii() and a[-1].isalnum() and b[0].isalnum())

    def balance(self, lines, max_em, bold=False):
        """2 行に分かれた見出しを、長さがそろう位置（できれば助詞や読点の後ろ）で分け直す。"""
        if len(lines) != 2:
            return lines
        full = lines[0] + lines[1]
        best = None
        for i in range(2, len(full) - 1):
            a, b = full[:i], full[i:]
            if not self._can_break(a, b):
                continue
            wa, wb = self.width(a.rstrip(), bold), self.width(b.lstrip(), bold)
            if wa > max_em or wb > max_em:
                continue
            score = abs(wa - wb)
            if a[-1] in "はがをにでへともや、。，,・":
                score -= 4.0
            elif _script(a[-1]) == _script(b[0]) and _script(a[-1]) in ("kata", "kanji", "latin"):
                score += 3.0  # 語の途中で切れやすい
            if best is None or score < best[0]:
                best = (score, a.rstrip(), b.lstrip())
        return [best[1], best[2]] if best else lines

    def fit(self, text, width_u, sizes, max_lines, bold=False, balance=False):
        """sizes を大きい順に試し、max_lines 行に収まる最初の大きさを返す。"""
        lines = []
        for size in sizes:
            lines = self.wrap(text, width_u / size, bold)
            if len(lines) <= max_lines:
                if balance and "\n" not in str(text):
                    lines = self.balance(lines, width_u / size, bold)
                return size, lines, False
        return sizes[-1], lines, True


def _script(ch):
    code = ord(ch)
    if 0x30A0 <= code <= 0x30FF:
        return "kata"
    if 0x3040 <= code <= 0x309F:
        return "hira"
    if 0x4E00 <= code <= 0x9FFF:
        return "kanji"
    if ch.isascii() and ch.isalnum():
        return "latin"
    return "other"


def _steps(start, stop, step=0.1):
    values, v = [], start
    while v >= stop - 1e-9:
        values.append(round(v, 2))
        v -= step
    return values


def _rect(value):
    if value is None:
        return None
    if isinstance(value, QgsRectangle):
        return QgsRectangle(value)
    x0, y0, x1, y1 = [float(v) for v in value]
    return QgsRectangle(min(x0, x1), min(y0, y1), max(x0, x1), max(y0, y1))


def _rect_list(rect):
    return [round(rect.xMinimum(), 3), round(rect.yMinimum(), 3), round(rect.xMaximum(), 3), round(rect.yMaximum(), 3)]


def _to_aspect(rect):
    """rect を含む最小の 16:9 の矩形（中心は同じ）。"""
    w, h = rect.width(), rect.height()
    if w <= 0 or h <= 0:
        raise ValueError("範囲の幅と高さは正の値にしてください")
    if abs(w / h - ASPECT) < ASPECT * 0.002:
        return QgsRectangle(rect)
    if w / h < ASPECT:
        w = h * ASPECT
    else:
        h = w / ASPECT
    c = rect.center()
    return QgsRectangle(c.x() - w / 2, c.y() - h / 2, c.x() + w / 2, c.y() + h / 2)


def _rounded(x0, y0, x1, y1, r, n=6):
    r = max(0.0, min(r, (x1 - x0) / 2.0, (y1 - y0) / 2.0))
    if r <= 0:
        return [(x0, y0), (x1, y0), (x1, y1), (x0, y1), (x0, y0)]
    pts = []
    for cx, cy, a0 in ((x1 - r, y0 + r, -90), (x1 - r, y1 - r, 0), (x0 + r, y1 - r, 90), (x0 + r, y0 + r, 180)):
        for i in range(n + 1):
            a = math.radians(a0 + 90.0 * i / n)
            pts.append((cx + r * math.cos(a), cy + r * math.sin(a)))
    pts.append(pts[0])
    return pts


def _embed_image(path, max_edge=1600):
    """画像をプロジェクトに埋め込める形（base64:…）にして、(source, 縦横比, 形式) を返す。"""
    path = os.path.expanduser(str(path))
    if not os.path.isfile(path):
        raise FileNotFoundError("画像が見つかりません: " + path)
    raster = getattr(Qgis.PictureFormat, "Raster")
    svg = getattr(Qgis.PictureFormat, "SVG")
    if path.lower().endswith(".svg"):
        with open(path, "rb") as f:
            data = f.read()
        from qgis.PyQt.QtSvg import QSvgRenderer

        size = QSvgRenderer(path).defaultSize()
        ratio = size.width() / float(size.height()) if size.height() else ASPECT
        return "base64:" + base64.b64encode(data).decode("ascii"), ratio, svg
    image = QImage(path)
    if image.isNull():
        raise ValueError("画像を読み込めません: " + path)
    ratio = image.width() / float(image.height())
    if max(image.width(), image.height()) > max_edge:
        image = image.scaled(
            max_edge, max_edge, Qt.AspectRatioMode.KeepAspectRatio, Qt.TransformationMode.SmoothTransformation
        )
        handle, tmp = tempfile.mkstemp(suffix=".png")
        os.close(handle)
        try:
            image.save(tmp, "PNG")
            with open(tmp, "rb") as f:
                data = f.read()
        finally:
            os.remove(tmp)
    else:
        with open(path, "rb") as f:
            data = f.read()
    return "base64:" + base64.b64encode(data).decode("ascii"), ratio, raster


class Sheet:
    """1 枚のスライド枠の上に注記を置く。座標は枠の左上を原点にした u（右が +x、下が +y）。"""

    def __init__(self, layer, frame, style, typesetter):
        self.layer = layer
        self.frame = frame
        self.u = frame.height() / 100.0
        self.style = style
        self.ts = typesetter

    def mx(self, x):
        return self.frame.xMinimum() + x * self.u

    def my(self, y):
        return self.frame.yMaximum() - y * self.u

    def rect(self, x0, y0, x1, y1, fill, stroke=None, radius=0.0, z=10, stroke_width=0.2):
        pts = _rounded(self.mx(x0), self.my(y1), self.mx(x1), self.my(y0), radius * self.u)
        item = QgsAnnotationPolygonItem(QgsPolygon(QgsLineString([QgsPoint(x, y) for x, y in pts])))
        props = {"color": fill, "outline_style": "no"}
        if stroke:
            props.update({"outline_style": "solid", "outline_color": stroke, "outline_width": str(stroke_width)})
        item.setSymbol(QgsFillSymbol.createSimple(props))
        item.setZIndex(z)
        self.layer.addItem(item)

    def card(self, x0, y0, x1, y1, fill=None, z=5):
        """白い面（角丸・影・枠線なし）。"""
        self.rect(x0, y0, x1, y1, fill or self.style["card"], z=z)

    def rail(self, z=7):
        """スライドの左端のレール：青→紫のグラデーションに、上から黒が消えていく影を重ねる。"""
        from qgis.core import QgsGradientFillSymbolLayer

        def gradient(c1, c2, p2):
            return QgsGradientFillSymbolLayer.create(
                {
                    "color": c1,
                    "gradient_color2": c2,
                    "color_type": "0",
                    "type": "0",
                    "coordinate_mode": "0",
                    "spread": "0",
                    "reference_point1": "0.5,0",
                    "reference_point2": p2,
                    "reference_point1_iscentroid": "0",
                    "reference_point2_iscentroid": "0",
                }
            )

        top, bottom = QColor(self.style["rail_top"]), QColor(self.style["rail_bottom"])
        base = gradient("%d,%d,%d,255" % top.getRgb()[:3], "%d,%d,%d,255" % bottom.getRgb()[:3], "0.5,1")
        shade = gradient("0,0,0,255", "0,0,0,0", "0.5,0.8606")
        pts = _rounded(self.mx(0), self.my(100), self.mx(RAIL_U), self.my(0), 0)
        item = QgsAnnotationPolygonItem(QgsPolygon(QgsLineString([QgsPoint(x, y) for x, y in pts])))
        item.setSymbol(QgsFillSymbol([base, shade]))
        item.setZIndex(z)
        self.layer.addItem(item)

    def section(self, x, top, label, size, z=20):
        """セクション名：3 つの四角のマーカー＋ラベル＋短い罫線。top は行の箱の上端。"""
        d = size * 0.352
        y0 = top + size * 0.167
        for gx, gy in ((0, 0), (1, 1), (0, 2)):
            self.rect(x + gx * d, y0 + gy * d, x + (gx + 1) * d, y0 + (gy + 1) * d, self.style["accent"], z=z)
        tx = x + size * 1.037
        ry = self.text_box(tx, top, label, size, self.style["muted"], lh=1.4, z=z) + size * 0.611
        self.rect(tx, ry, tx + size * 2.083, ry + size * 0.042, self.style["muted"], z=z)
        return ry

    def text_box(self, x, top, lines, size, color=None, bold=False, lh=1.5, tracking=-0.01, align="left", z=20):
        """行の箱の上端 top から文字を置き、最後の行の箱の下端を返す。"""
        if isinstance(lines, str):
            lines = [lines]
        if not lines:
            return top
        baseline = top + self.ts.baseline(size, lh, bold)
        self.text(x, baseline, lines, size, color, bold, align, size * lh, z, tracking)
        return top + len(lines) * size * lh

    def text(self, x, y, lines, size, color=None, bold=False, align="left", pitch=None, z=20, tracking=0.0):
        """lines の 1 行目のベースラインを (x, y) に置く。pitch は行送り（u）。"""
        if isinstance(lines, str):
            lines = [lines]
        lines = [ln for ln in lines]
        if not lines:
            return y
        pitch = pitch or size * 1.5
        fmt = QgsTextFormat()
        font = QFont(self.ts.family)
        font.setBold(bool(bold))
        if tracking:
            font.setLetterSpacing(QFont.SpacingType.AbsoluteSpacing, tracking * size * self.u)
        fmt.setFont(font)
        fmt.setFamilies(self.ts.families)
        fmt.setSize(size * self.u)
        fmt.setSizeUnit(_map_units())
        fmt.setColor(QColor(color or self.style["text"]))
        fmt.setLineHeight(pitch * self.u)
        fmt.setLineHeightUnit(_map_units())
        last = y + (len(lines) - 1) * pitch  # 複数行の注記は、最終行のベースラインが基準になる
        item = QgsAnnotationPointTextItem("\n".join(lines), QgsPointXY(self.mx(x), self.my(last)))
        item.setFormat(fmt)
        item.setAlignment(
            {
                "left": Qt.AlignmentFlag.AlignLeft,
                "center": Qt.AlignmentFlag.AlignHCenter,
                "right": Qt.AlignmentFlag.AlignRight,
            }[align]
        )
        item.setZIndex(z)
        self.layer.addItem(item)
        return last

    def picture(self, x0, y0, x1, y1, source, fmt, z=12):
        from qgis.core import QgsAnnotationPictureItem

        bounds = QgsRectangle(self.mx(x0), self.my(y1), self.mx(x1), self.my(y0))
        item = QgsAnnotationPictureItem(fmt, source, bounds)
        item.setZIndex(z)
        self.layer.addItem(item)

    # ---- 組み合わせ -------------------------------------------------------
    @staticmethod
    def _items(items):
        norm = []
        for it in items:
            if isinstance(it, (list, tuple)):
                norm.append((str(it[0]), [str(c) for c in (it[1] if len(it) > 1 else [])]))
            else:
                norm.append((str(it), []))
        return norm

    def plan_bullets(self, items, width, avail, sizes, marker=True, max_gap=0.0):
        """箇条書きを幅 width・高さ avail に収める大きさを決める（描画はしない）。"""
        norm = self._items(items)
        plan = None
        for size in sizes:
            pitch = size * 1.5
            sub = size * 0.8
            indent = size * 1.267 if marker else 0.0  # 「・」の幅＋16px（60px の文字のとき）
            blocks, total = [], 0.0
            for text, children in norm:
                lines = self.ts.wrap(text, (width - indent) / size)
                if len(lines) == 2:  # 2 行に分かれるときは、読みやすい位置で分け直す
                    lines = self.ts.balance(lines, (width - indent) / size)
                kids = [self.ts.wrap(c, (width - indent - sub * 1.267) / sub) for c in children]
                h = len(lines) * pitch + sum(len(k) for k in kids) * sub * 1.5
                blocks.append((lines, kids, h))
                total += h
            gap = size * max_gap
            height = total + gap * (max(1, len(blocks)) - 1)
            plan = {
                "size": size,
                "pitch": pitch,
                "sub": sub,
                "indent": indent,
                "blocks": blocks,
                "gap": gap,
                "fits": height <= avail + 1e-6,
            }
            if plan["fits"]:
                break
        return plan

    def bullets(self, items, x0, y0, x1, y1, sizes, report, color=None, marker=True, max_gap=0.0, gap=None):
        """箇条書き（文字列、または (文字列, [子の文字列…])）を箱 (x0,y0)-(x1,y1) に収める。

        印は「・」、2 行目以降は字下げ。最後の行の箱の下端の y を返す。
        """
        if not items:
            return y0
        plan = self.plan_bullets(items, x1 - x0, y1 - y0, sizes, marker, max_gap)
        size, sub, indent = plan["size"], plan["sub"], plan["indent"]
        gap = plan["gap"] if gap is None else gap
        report["body_size"] = size
        report["body_lines"] = sum(len(b[0]) + sum(len(k) for k in b[1]) for b in plan["blocks"])
        if not plan["fits"]:
            report["overflow"] = True
        y = y0
        for lines, kids, h in plan["blocks"]:
            if marker:
                self.text_box(x0, y, "・", size, color)
            yy = self.text_box(x0 + indent, y, lines, size, color)
            for k in kids:
                self.text_box(x0 + indent, yy, "・", sub, self.style["muted"])
                yy = self.text_box(x0 + indent + sub * 1.267, yy, k, sub, self.style["muted"])
            y += h + gap
        return y - gap

    def image_fit(self, path, x0, y0, x1, y1, report):
        source, ratio, fmt = _embed_image(path)
        w, h = x1 - x0, y1 - y0
        if w / h > ratio:
            iw, ih = h * ratio, h
        else:
            iw, ih = w, w / ratio
        cx, cy = (x0 + x1) / 2.0, (y0 + y1) / 2.0
        self.picture(cx - iw / 2, cy - ih / 2, cx + iw / 2, cy + ih / 2, source, fmt)
        report["image"] = os.path.basename(str(path))


class Deck:
    """いま開いているプロジェクトのスライド一式。"""

    def __init__(self, iface=None, project=None, style=None):
        self.iface = iface
        self.project = project or QgsProject.instance()
        self.style = dict(STYLE)
        _load_project_fonts(self.project)
        families = self._detect_families()
        if style:
            families = style.get("families", families)
            self.style.update({k: v for k, v in style.items() if k != "families"})
        self.ts = Typesetter(families)

    # ------------------------------------------------------------ 読み取り
    def _detect_families(self):
        for layer in self.project.mapLayers().values():
            if isinstance(layer, QgsAnnotationLayer):
                for item in layer.items().values():
                    if isinstance(item, QgsAnnotationPointTextItem):
                        fmt = item.format()
                        families = list(fmt.families())
                        if families:
                            return families
        return list(FAMILIES)

    def _crs(self):
        return self.project.crs()

    def _frame_of(self, bookmark):
        ext = bookmark.extent()
        rect = QgsRectangle(ext)
        crs = ext.crs()
        if crs.isValid() and self._crs().isValid() and crs != self._crs():
            rect = QgsCoordinateTransform(crs, self._crs(), self.project).transformBoundingBox(rect)
        return rect

    def slides(self):
        """番号順のスライド一覧。"""
        themes = self.project.mapThemeCollection()
        found = []
        for b in self.project.bookmarkManager().bookmarks():
            m = SLIDE_RE.match(b.name())
            if m:
                found.append(
                    {
                        "no": int(m.group(1)),
                        "digits": len(m.group(1)),
                        "name": b.name(),
                        "title": m.group(2).strip(),
                        "id": b.id(),
                        "frame": self._frame_of(b),
                        "has_theme": themes.hasMapTheme(b.name()),
                    }
                )
        found.sort(key=lambda s: (s["no"], s["name"]))
        return found

    def _find(self, ref, slides=None):
        slides = self.slides() if slides is None else slides
        if isinstance(ref, int) or (isinstance(ref, str) and ref.strip().isdigit()):
            hits = [s for s in slides if s["no"] == int(ref)]
        else:
            hits = [s for s in slides if s["name"] == ref] or [s for s in slides if s["title"] == ref]
        if not hits:
            raise KeyError("スライドが見つかりません: %r（ある名前: %s）" % (ref, [s["name"] for s in slides]))
        return hits[0]

    def _overview(self, slides):
        """ほかのスライドを全部含む「全体を見渡すスライド」。なければ None。"""
        if len(slides) < 3:
            return None
        widest = max(reversed(slides), key=lambda s: s["frame"].width())
        others = [o for o in slides if o is not widest]
        inside = sum(1 for o in others if widest["frame"].contains(o["frame"].center()))
        return widest if inside * 10 >= len(others) * 6 else None

    def _digits(self, slides, count=None):
        return max([2, len(str(count or len(slides)))] + [s["digits"] for s in slides])

    def _theme_layers(self, name):
        themes = self.project.mapThemeCollection()
        out = {}
        if not themes.hasMapTheme(name):
            return out
        for lr in themes.mapThemeState(name).layerRecords():
            layer = lr.layer()
            if layer is not None and lr.isVisible:
                out[layer.id()] = lr.currentStyle if lr.usingCurrentStyle else None
        return out

    def _backdrop(self, slides):
        """半分より多くのスライドで表示されているレイヤ（とそのいちばん多いスタイル）。"""
        named = [s for s in slides if s["has_theme"]]
        if not named:
            return self._current_layers()
        counts, styles = {}, {}
        for s in named:
            for lid, style in self._theme_layers(s["name"]).items():
                counts[lid] = counts.get(lid, 0) + 1
                styles.setdefault(lid, {})
                styles[lid][style] = styles[lid].get(style, 0) + 1
        out = {}
        for lid, n in counts.items():
            if self._panel_of_map(lid):
                continue  # 地図スライドのパネルは、そのスライドだけのもの
            if n * 2 > len(named):
                out[lid] = max(styles[lid].items(), key=lambda kv: kv[1])[0]
        return out

    def _common(self, slides):
        """全部のスライドで表示されているレイヤ。"""
        named = [s for s in slides if s["has_theme"]]
        if not named:
            return {}
        sets = [self._theme_layers(s["name"]) for s in named]
        return {
            lid: style
            for lid, style in sets[0].items()
            if all(lid in other for other in sets[1:]) and not self._panel_of_map(lid)
        }

    def _panel_of_map(self, lid):
        """slidekit が作った、地図スライドのパネル（そのスライドだけで表示するもの）か。"""
        layer = self.project.mapLayer(lid)
        return bool(layer is not None and layer.customProperty(OWNER_KEY) and layer.customProperty(KIND_KEY) == "map")

    def _current_layers(self):
        out = {}
        for node in self.project.layerTreeRoot().findLayers():
            layer = node.layer()
            if layer is not None and node.isVisible():
                out[layer.id()] = layer.styleManager().currentStyle()
        return out

    def _private(self, lid, backdrop):
        """ほかのスライド専用の文字レイヤか（いまの表示状態から新しいスライドを作るときに、持ち込まない）。"""
        layer = self.project.mapLayer(lid)
        if not isinstance(layer, QgsAnnotationLayer):
            return False
        if layer.customProperty(OWNER_KEY):
            return self._panel_of_map(lid)
        return bool(re.match(r"^\d+\s", layer.name())) and lid not in backdrop

    def layers_of(self, ref):
        """そのスライドで表示されているレイヤ {レイヤID: スタイル名}。そのスライド専用の文字レイヤは除く。

        add_map(layers=…) の出発点に使う（ここから足したり、スタイル名を差し替えたりする）。
        """
        slides = self.slides()
        slide = self._find(ref, slides)
        number = SLIDE_RE.match(slide["name"]).group(1)
        common = self._common(slides)
        out = {}
        for lid, style in self._theme_layers(slide["name"]).items():
            layer = self.project.mapLayer(lid)
            if (
                isinstance(layer, QgsAnnotationLayer)
                and lid not in common
                and (layer.customProperty(OWNER_KEY) == slide["id"] or re.match(r"^%s\s" % number, layer.name()))
            ):
                continue
            out[lid] = style
        return out

    def _layer(self, layer):
        if isinstance(layer, str):
            found = self.project.mapLayer(layer)
            if found is None:
                raise KeyError("レイヤが見つかりません: " + layer)
            return found
        return layer

    @contextlib.contextmanager
    def new_style(self, layer, name, overwrite=False):
        """レイヤに新しいスタイル name を足し、with の中だけそのスタイルに切り替える。

            with deck.new_style(layer_id, "強調") as layer:
                layer.setRenderer(...)        # ここでの変更は、新しいスタイルにだけ入る

        with を抜けると元のスタイルに戻る。既存のスタイル（ほかのスライドが使っている見た目）は変わらない。
        同じ名前のスタイルがあるときはエラー（上書きしてよければ overwrite=True）。
        """
        layer = self._layer(layer)
        manager = layer.styleManager()
        original = manager.currentStyle()
        name = str(name).strip()
        if not name:
            raise ValueError("スタイル名が空です")
        existed = name in manager.styles()
        if existed and not overwrite:
            raise ValueError(
                "レイヤ %r には、すでにスタイル %r があります（別の名前にするか overwrite=True）" % (layer.name(), name)
            )
        if not existed:
            manager.addStyleFromLayer(name)
        manager.setCurrentStyle(name)
        try:
            yield layer
        except Exception:
            manager.setCurrentStyle(original)
            if not existed and name != original:
                manager.removeStyle(name)
            raise
        else:
            manager.setCurrentStyle(original)

    def highlight_style(
        self, layer, expression, name, color=None, rest=None, label="", rest_label="そのほか", overwrite=False
    ):
        """expression に合う地物だけを目立たせるスタイル name を、レイヤに足す。スタイル名を返す。

        いま使われているスタイルは変えない。返ってきた名前を add_map(layers={レイヤID: 名前}) に渡す。
        color は目立たせる色、rest はそのほかの色（省略時は既定の配色）。label と rest_label は凡例の文字。
        """
        layer = self._layer(layer)
        if not isinstance(layer, QgsVectorLayer):
            raise ValueError("highlight_style はベクタレイヤ用です")
        parsed = QgsExpression(expression)
        if parsed.hasParserError():
            raise ValueError("式が正しくありません: %s" % parsed.parserErrorString())
        st = self.style
        geometry = layer.geometryType()

        def symbol(hit):
            if geometry == Qgis.GeometryType.Polygon:
                return QgsFillSymbol.createSimple(
                    {"color": color or st["highlight"], "outline_color": "#ffffff", "outline_width": "0.3"}
                    if hit
                    else {"color": rest or st["rest"], "outline_color": st["rest_line"], "outline_width": "0.15"}
                )
            if geometry == Qgis.GeometryType.Line:
                return QgsLineSymbol.createSimple(
                    {"color": color or st["highlight"], "width": "0.9"}
                    if hit
                    else {"color": rest or st["rest_line"], "width": "0.3"}
                )
            return QgsMarkerSymbol.createSimple(
                {
                    "name": "circle",
                    "color": color or st["highlight"],
                    "outline_color": "#ffffff",
                    "outline_width": "0.4",
                    "size": "3.2",
                }
                if hit
                else {
                    "name": "circle",
                    "color": rest or st["rest_line"],
                    "outline_color": "#ffffff",
                    "outline_width": "0.2",
                    "size": "1.8",
                }
            )

        with self.new_style(layer, name, overwrite) as target:
            # ルールに基づくレンダラは使わない（Python で作った Rule は、扱いによって QGIS を落とすことがある）
            categories = [
                QgsRendererCategory(1, symbol(True), label or str(name)),
                QgsRendererCategory(0, symbol(False), rest_label),
            ]
            target.setRenderer(QgsCategorizedSymbolRenderer("if(%s, 1, 0)" % expression, categories))
        return str(name).strip()

    def bbox(self, layer, expression="", buffer=0.0):
        """レイヤ（ID かレイヤ）の地物の範囲を、プロジェクトの座標参照系で返す。expression で地物を絞れる。"""
        layer = self._layer(layer)
        request = QgsFeatureRequest()
        if expression:
            request.setFilterExpression(expression)
        rect = None
        for feature in layer.getFeatures(request):
            geometry = feature.geometry()
            if geometry is None or geometry.isEmpty():
                continue
            box = geometry.boundingBox()
            if rect is None:
                rect = QgsRectangle(box)
            else:
                rect.combineExtentWith(box)
        if rect is None:
            raise ValueError("条件に合う地物がありません: %r" % expression)
        if layer.crs().isValid() and self._crs().isValid() and layer.crs() != self._crs():
            rect = QgsCoordinateTransform(layer.crs(), self._crs(), self.project).transformBoundingBox(rect)
        return rect.buffered(buffer) if buffer else rect

    def _is_card(self, slide, slides, overview):
        kinds = [layer.customProperty(KIND_KEY) for layer in self._owned(slide["id"])]
        if kinds:
            return "card" in kinds
        others = [o for o in slides if o is not slide and o is not overview]
        return bool(others) and not any(slide["frame"].intersects(o["frame"]) for o in others)

    def next_card_frame(self):
        """次のカード用の空き枠（16:9）。既存のカードの並びに続けて、右へ、埋まったら下の段へ。"""
        slides = self.slides()
        overview = self._overview(slides)
        frames = [s["frame"] for s in slides if s is not overview]
        cards = [s["frame"] for s in slides if s is not overview and self._is_card(s, slides, overview)]
        mains = [f for f in frames if not any(f is c for c in cards)]
        if mains:
            main = max(mains, key=lambda f: f.width())
        elif self.iface is not None:
            main = _to_aspect(self.iface.mapCanvas().extent())
        else:
            main = _to_aspect(self.project.viewSettings().defaultViewExtent()) if frames == [] else frames[0]
        if cards:
            width = sorted(c.width() for c in cards)[len(cards) // 2]
        else:
            width = main.width() * 0.2647
        height = width / ASPECT
        gap = width * 0.17
        first_row = []
        if cards:
            top = max(c.yMaximum() for c in cards)
            first_row = sorted((c for c in cards if abs(c.yMaximum() - top) < height * 0.5), key=lambda c: c.xMinimum())
            left = first_row[0].xMinimum()
            steps = [b.xMinimum() - a.xMinimum() for a, b in zip(first_row, first_row[1:])]
            steps = [step for step in steps if width * 1.02 < step < width * 1.6]
            if steps:
                gap = min(steps) - width  # いまの並びの間隔に合わせる
        columns = max(1, int((main.width() + gap) // (width + gap)), len(first_row))
        if not cards:
            left = main.xMinimum() + (main.width() - (columns * width + (columns - 1) * gap)) / 2.0
            top = main.yMinimum() - gap
        shrink = min(width, height) * 0.01
        for row in range(0, 200):
            for col in range(columns):
                x0 = left + col * (width + gap)
                y1 = top - row * (height + gap)
                cand = QgsRectangle(x0, y1 - height, x0 + width, y1)
                probe = QgsRectangle(
                    cand.xMinimum() + shrink,
                    cand.yMinimum() + shrink,
                    cand.xMaximum() - shrink,
                    cand.yMaximum() - shrink,
                )
                if not any(probe.intersects(f) for f in frames):
                    return cand
        raise RuntimeError("空いている場所が見つかりません")

    def describe(self):
        """デッキの現状（JSON 文字列）。最初に print して、番号・並び・空き枠を確かめる。"""
        slides = self.slides()
        overview = self._overview(slides)

        def dump(value):
            return json.dumps(value, ensure_ascii=False)

        rows = []
        for s in slides:
            row = {
                "name": s["name"],
                "kind": "overview" if s is overview else "card" if self._is_card(s, slides, overview) else "map",
                "frame": _rect_list(s["frame"]),
            }
            if not s["has_theme"]:
                row["theme"] = False  # 同じ名前の地図テーマがない
            rows.append("  " + dump(row))
        info = [
            ("project", self.project.fileName() or None),
            ("crs", self._crs().authid()),
            (
                "default_insert",
                ("before %s" % overview["name"])
                if overview is not None and slides and slides[-1] is overview
                else "end",
            ),
            ("next_card_frame", _rect_list(self.next_card_frame())),
            ("backdrop_layers", [self._layer_label(lid, st) for lid, st in self._backdrop(slides).items()]),
            ("frames_layer", getattr(self._frames_layer(), "name", lambda: None)()),
            ("pdf_layout", getattr(self._pdf_layout(), "name", lambda: None)()),
            ("font", self.ts.family + ("（日本語フォントが見つからないので代替）" if self.ts.fallback else "")),
            ("controller_loaded", self._controller() is not None),
            ("slidekit", __version__),
        ]
        return (
            '{\n "slides": [\n'
            + ",\n".join(rows)
            + "\n ],\n"
            + ",\n".join(" %s: %s" % (dump(k), dump(v)) for k, v in info)
            + "\n}"
        )

    def _layer_label(self, lid, style):
        layer = self.project.mapLayer(lid)
        name = layer.name() if layer is not None else lid
        return name if not style or style in ("default", "デフォルト") else "%s（%s）" % (name, style)

    # ------------------------------------------------------------ 作成
    def _new_layer(self, name, kind):
        layer = QgsAnnotationLayer(name, QgsAnnotationLayer.LayerOptions(self.project.transformContext()))
        layer.setCrs(self._crs())
        layer.setCustomProperty(KIND_KEY, kind)
        self.project.addMapLayer(layer, False)
        root = self.project.layerTreeRoot()
        counts = {}
        for node in root.findLayers():
            if isinstance(node.layer(), QgsAnnotationLayer) and isinstance(node.parent(), QgsLayerTreeGroup):
                key = node.parent()
                counts[key] = counts.get(key, 0) + 1
        group = max(counts.items(), key=lambda kv: kv[1])[0] if counts else root
        group.insertLayer(0, layer)
        return layer

    def _record(self, layers):
        record = QgsMapThemeCollection.MapThemeRecord()
        groups = set()
        root = self.project.layerTreeRoot()
        for lid, style in layers.items():
            layer = self.project.mapLayer(lid)
            if layer is None:
                continue
            lr = QgsMapThemeCollection.MapThemeLayerRecord(layer)
            lr.isVisible = True
            lr.usingCurrentStyle = True
            lr.currentStyle = style if style else layer.styleManager().currentStyle()
            record.addLayerRecord(lr)
            node = root.findLayer(lid)
            parent = node.parent() if node is not None else None
            while parent is not None and parent is not root and isinstance(parent, QgsLayerTreeGroup):
                groups.add(parent.name())
                parent = parent.parent()
        record.setHasCheckedStateInfo(True)
        record.setCheckedGroupNodes(groups)
        return record

    def _add_to_all_themes(self, layer, slides):
        themes = self.project.mapThemeCollection()
        for s in slides:
            if not s["has_theme"]:
                continue
            record = themes.mapThemeState(s["name"])
            if any(lr.layer() is not None and lr.layer().id() == layer.id() for lr in record.layerRecords()):
                continue
            lr = QgsMapThemeCollection.MapThemeLayerRecord(layer)
            lr.isVisible = True
            lr.usingCurrentStyle = True
            lr.currentStyle = layer.styleManager().currentStyle()
            record.addLayerRecord(lr)
            themes.update(s["name"], record)

    def _position(self, before, slides):
        """挿入位置（0 始まり）。before: None=自動、"end"=最後、スライド名か番号=その前。"""
        if before in (None, ""):
            overview = self._overview(slides)
            if overview is not None and slides and slides[-1] is overview:
                return len(slides) - 1
            return len(slides)
        if before == "end":
            return len(slides)
        target = self._find(before, slides)
        return slides.index(target)

    def _renumber(self, ordered, reserve=None):
        """ordered の順に 1 から番号を振り直す。reserve の位置（0 始まり）は空けておく。

        地図テーマ、ブックマーク、番号で始まる名前の注記レイヤをまとめて直す。
        """
        count = len(ordered) + (1 if reserve is not None else 0)
        digits = self._digits(ordered, count)
        plan = []
        for i, s in enumerate(ordered):
            no = i + 1 + (1 if reserve is not None and i >= reserve else 0)
            new = "%0*d %s" % (digits, no, s["title"])
            if new != s["name"]:
                plan.append((s, new))
        if not plan:
            return digits
        themes = self.project.mapThemeCollection()
        manager = self.project.bookmarkManager()
        # レイヤ名は、直す前の番号をもとに先に決めておく（順に直すと番号が重なるため）
        layer_names = {}
        for s, new in plan:
            old_no = SLIDE_RE.match(s["name"]).group(1)
            new_no = SLIDE_RE.match(new).group(1)
            for layer in self.project.mapLayers().values():
                if not isinstance(layer, QgsAnnotationLayer):
                    continue
                if layer.customProperty(OWNER_KEY) == s["id"]:
                    layer_names[layer.id()] = new
                elif layer.customProperty(OWNER_KEY) is None:
                    m = re.match(r"^(\d+)(\s.*)$", layer.name())
                    if m and m.group(1) == old_no:
                        layer_names[layer.id()] = new_no + m.group(2)
        temporary = {}
        for i, (s, new) in enumerate(plan):  # 名前の衝突を避けるため、いったん仮の名前にする
            if s["has_theme"]:
                temporary[s["id"]] = "__slidekit_tmp_%d__" % i
                themes.renameMapTheme(s["name"], temporary[s["id"]])
        for s, new in plan:
            if s["id"] in temporary:
                themes.renameMapTheme(temporary[s["id"]], new)
            bookmark = manager.bookmarkById(s["id"])
            bookmark.setName(new)
            manager.updateBookmark(bookmark)
            s["name"] = new
        for lid, name in layer_names.items():
            self.project.mapLayer(lid).setName(name)
        return digits

    def _register(self, title, frame, layers, before, own_layers, kind):
        slides = self.slides()
        if any(s["title"] == title for s in slides):
            raise ValueError("同じタイトルのスライドがあります: %r（直すなら先に deck.remove() する）" % title)
        pos = self._position(before, slides)
        digits = self._renumber(slides, reserve=pos)
        name = "%0*d %s" % (digits, pos + 1, title)
        bookmark = QgsBookmark()
        bookmark.setName(name)
        groups = [b.group() for b in self.project.bookmarkManager().bookmarks() if SLIDE_RE.match(b.name())]
        bookmark.setGroup(max(set(groups), key=groups.count) if groups else BOOKMARK_GROUP)
        bookmark.setExtent(QgsReferencedRectangle(frame, self._crs()))
        added = self.project.bookmarkManager().addBookmark(bookmark)
        bookmark_id = added[0] if isinstance(added, (tuple, list)) else added
        for layer in own_layers:
            layer.setName(name)
            layer.setCustomProperty(OWNER_KEY, bookmark_id)
        self.project.mapThemeCollection().insert(name, self._record(layers))
        if kind == "card":
            for layer in own_layers:
                self._add_to_all_themes(layer, self.slides())
        variables = self.project.customVariables()
        if "slide_total" in variables:
            QgsExpressionContextUtils.setProjectVariable(self.project, "slide_total", len(self.slides()))
        return name

    def _header(self, sheet, title, kicker, x0, x1, report, sizes, max_lines=2):
        """セクション名とタイトルを置き、タイトルの箱の下端の y を返す。"""
        top = MARGIN_U
        if kicker:
            sheet.section(x0, 36 * PX, kicker, SECTION_SIZE)
            top = 158 * PX
        # まず 1 行で（見出しの 7 割の大きさまで）、だめなら行を増やす
        size, lines, over = self.ts.fit(title, x1 - x0, [v for v in sizes if v >= sizes[0] * 0.7], 1, bold=True)
        if over:
            size, lines, over = self.ts.fit(title, x1 - x0, sizes, max(1, max_lines - 1), bold=True, balance=True)
        if over:  # 小さくしても収まらないときだけ、行を 1 つ増やす
            size, lines, over = self.ts.fit(title, x1 - x0, sizes, max_lines, bold=True, balance=True)
        report["title_size"] = size
        report["title_lines"] = len(lines)
        if over:
            report["overflow"] = True
            report.setdefault("warnings", []).append(
                "タイトルが長すぎます。%d 行に収まるよう短くしてください" % max_lines
            )
        return sheet.text_box(x0, top, lines, size, self.style["text"], bold=True, tracking=-0.02), size

    def add_card(
        self,
        title,
        layout="bullets",
        kicker="",
        bullets=(),
        body="",
        columns=(),
        message="",
        subtitle="",
        image="",
        note="",
        before=None,
        frame=None,
        show=None,
    ):
        """地図の空き地にカード型のスライドを 1 枚追加する。

        layout
            "bullets"   箇条書き（bullets）と本文（body）。image を渡すと右側に画像
            "statement" 伝えたい一文（message）を大きく中央に
            "columns"   2〜3 列の箱（columns=[{"heading":…, "text":…, "bullets":[…]}, …]）
            "image"     画像を大きく（image）、下に note
            "title"     章の扉。タイトルを大きく、下に subtitle
        before  None=自動（最後が全体を見渡すスライドならその前、なければ最後）、"end"、スライド名か番号
        frame   置く場所を指定するとき (xmin, ymin, xmax, ymax)。省略すると空き枠を探す
        show    このスライドでだけ追加で表示するレイヤ {レイヤID: スタイル名か None}
        戻り値  {"name", "frame", "layer_id", "fit": {…}, "warnings": […]}
        """
        if layout not in ("bullets", "statement", "columns", "image", "title"):
            raise ValueError("layout は bullets / statement / columns / image / title のどれかにしてください")
        title = str(title).strip()
        if not title:
            raise ValueError("title が空です")
        frame = _to_aspect(_rect(frame)) if frame is not None else self.next_card_frame()
        slides = self.slides()
        layers = dict(self._backdrop(slides))
        layers.update(show or {})
        layer = self._new_layer(title, "card")
        try:
            sheet = Sheet(layer, frame, self.style, self.ts)
            report = {"layout": layout, "overflow": False}
            self._draw_card(
                sheet, layout, title, kicker, bullets, body, columns, message, subtitle, image, note, report
            )
            layers[layer.id()] = None
            name = self._register(title, frame, layers, before, [layer], "card")
        except Exception:
            self.project.removeMapLayer(layer.id())
            raise
        return self._result(name, frame, layer, report)

    def _draw_card(self, sheet, layout, title, kicker, bullets, body, columns, message, subtitle, image, note, report):
        st = self.style
        L, R = MARGIN_U, WIDTH_U - MARGIN_U
        sheet.card(0, 0, WIDTH_U, 100)
        sheet.rail()
        bottom = 960 * PX
        if note:
            size, lines, over = self.ts.fit(note, R - L, _steps(EYEBROW, 2.8), 2)
            top = 1008 * PX - len(lines) * size * 1.4
            sheet.text_box(L, top, lines, size, st["muted"], lh=1.4)
            bottom = top - 48 * PX
            report["overflow"] = report["overflow"] or over

        if layout == "title":
            top = 213 * PX
            if kicker:
                top = sheet.text_box(L, top, kicker, EYEBROW, st["muted"], lh=1.4) + 76 * PX
            size, lines, over = self.ts.fit(title, R - L, _steps(STATEMENT, H1, 0.2), 2, bold=True, balance=True)
            report.update(title_size=size, title_lines=len(lines), overflow=report["overflow"] or over)
            top = sheet.text_box(L, top, lines, size, st["text"], bold=True, lh=1.3, tracking=-0.02)
            if subtitle:
                s2, l2, o2 = self.ts.fit(subtitle, R - L, _steps(SUB, 2.8), 2)
                sheet.text_box(L, top + 48 * PX, l2, s2, st["muted"])
            return

        top, tsize = self._header(sheet, title, kicker, L, R, report, _steps(H1, 5.6, 0.2))
        top += 24 * PX

        if layout == "statement":
            size, lines, over = self.ts.fit(
                message or body, R - L, _steps(STATEMENT, 6.0, 0.2), 3, bold=True, balance=True
            )
            report.update(body_size=size, body_lines=len(lines))
            if over:
                report["overflow"] = True
            s2, l2 = None, []
            if subtitle:
                s2, l2, o2 = self.ts.fit(subtitle, R - L, _steps(SUB, 2.8), 2)
            block = len(lines) * size * 1.3 + (48 * PX + len(l2) * s2 * 1.5 if l2 else 0.0)
            y = max(top + 48 * PX, (top + bottom - block) / 2.0)
            end = sheet.text_box(L, y, lines, size, st["text"], bold=True, lh=1.3, tracking=-0.02)
            if l2:
                sheet.text_box(L, end + 48 * PX, l2, s2, st["muted"])
            return

        if layout == "columns":
            cols = [dict(c) for c in columns][:3]
            if len(cols) < 2:
                raise ValueError("columns には 2〜3 個の {'heading':…, 'text':…} を渡してください")
            gap = 64 * PX
            width = (R - L - gap * (len(cols) - 1)) / len(cols)
            colors = [st["accent2"], st["accent3"], st["accent"]]
            y0 = top + 48 * PX
            boxes, worst = [], False
            for i, col in enumerate(cols):
                x0 = L + i * (width + gap)
                color = col.get("color") or colors[i % len(colors)]
                sheet.rect(x0, y0, x0 + 75 * PX, y0 + 6 * PX, color)  # 列の頭の短い線
                hs, hl, ho = self.ts.fit(str(col.get("heading", "")), width, _steps(SUB, 3.4), 2, bold=True)
                hend = sheet.text_box(x0, y0 + 30 * PX, hl, hs, st["text"], bold=True, lh=1.4)
                items = list(col.get("bullets") or [])
                text = str(col.get("text") or "")
                marker = bool(items)
                if text:
                    items = [p for p in text.split("\n") if p.strip()] + items
                boxes.append((x0, hend + 16 * PX, items, marker))
                worst = worst or ho
            # 列ごとに収まる大きさを見積もり、いちばん小さい大きさに全列をそろえる
            plans = [
                sheet.plan_bullets(items, width, bottom - box_top, _steps(EYEBROW, 2.8), marker)
                for x0, box_top, items, marker in boxes
                if items
            ]
            if plans:
                size = min(p["size"] for p in plans)
                top_line = max(box_top for x0, box_top, items, marker in boxes)
                for x0, box_top, items, marker in boxes:
                    if items:
                        rep = {}
                        sheet.bullets(items, x0, top_line, x0 + width, bottom, [size], rep, marker=marker)
                        worst = worst or rep.get("overflow", False)
                report["body_size"] = size
            report["overflow"] = report["overflow"] or worst
            return

        if layout == "image":
            if not image:
                raise ValueError("layout='image' には image（画像ファイルのパス）が必要です")
            sheet.image_fit(image, L, top + 24 * PX, R, bottom, report)
            return

        # bullets
        x1 = R
        if image:
            split = L + (R - L) * 0.52
            sheet.image_fit(image, split + 64 * PX, top, R, bottom, report)
            x1 = split
        items = [p for p in str(body).split("\n") if p.strip()] if body else []
        y = top
        if items:
            rep = {}
            limit = bottom if not bullets else top + (bottom - top) * 0.4
            y = sheet.bullets(items, L, top, x1, limit, _steps(BODY, 3.4), rep, marker=False) + 48 * PX
            report.update(rep)
        if bullets:
            rep = {}
            sheet.bullets(list(bullets), L, y, x1, bottom, _steps(BODY, 3.4), rep)
            report["body_size"] = min(rep.get("body_size", 9), report.get("body_size", 9))
            report["body_lines"] = rep.get("body_lines", 0) + report.get("body_lines", 0)
            report["overflow"] = report["overflow"] or rep.get("overflow", False)

    def add_map(
        self,
        title,
        kicker="",
        bullets=(),
        body="",
        note="",
        extent=None,
        focus=None,
        panel="right",
        panel_card=True,
        layers=None,
        before=None,
    ):
        """地図を見せるスライドを 1 枚追加する。文字は地図の上のパネルに置く。

        extent  スライドの範囲 (xmin, ymin, xmax, ymax)。16:9 に広げて使う。省略時はいまのキャンバス
        focus   見せたい対象の範囲。パネルと重ならない位置に収まるよう、スライドの範囲を決める
        panel   "right" / "left" / "none"（文字なし）
        panel_card  True=白い台紙つき、False=台紙なし（海や無地の背景の上に直接置くとき）
        layers  表示するレイヤ {レイヤID: スタイル名か None}。省略時は、いまレイヤパネルで表示中のレイヤ
                （ほかのスライド専用の文字レイヤは除く）
        """
        if panel not in ("right", "left", "none"):
            raise ValueError("panel は right / left / none のどれかにしてください")
        title = str(title).strip()
        if not title:
            raise ValueError("title が空です")
        if focus is not None:
            frame = self.frame_around(focus, panel)
        elif extent is not None:
            frame = _to_aspect(_rect(extent))
        elif self.iface is not None:
            frame = _to_aspect(self.iface.mapCanvas().extent())
        else:
            raise ValueError("extent か focus を指定してください")
        slides = self.slides()
        visible = dict(self._common(slides))
        if layers is None:
            backdrop = self._backdrop(slides)
            visible.update(
                {
                    lid: style
                    for lid, style in self._current_layers().items()
                    if lid in visible or not self._private(lid, backdrop)
                }
            )
        elif isinstance(layers, dict):
            visible.update(layers)
        else:
            visible.update({lid: None for lid in layers})
        missing = [lid for lid in visible if self.project.mapLayer(lid) is None]
        if missing:
            raise KeyError("レイヤが見つかりません: %s" % missing)
        own = []
        report = {"layout": "map", "overflow": False}
        layer = None
        try:
            if panel != "none":
                layer = self._new_layer(title, "map")
                own.append(layer)
                sheet = Sheet(layer, frame, self.style, self.ts)
                self._draw_panel(sheet, title, kicker, bullets, body, note, panel, panel_card, report)
                visible[layer.id()] = None
                layer.setCustomProperty(PANEL_KEY, panel)
                if focus is not None:
                    layer.setCustomProperty(FOCUS_KEY, ",".join(repr(v) for v in _rect_list(_rect(focus))))
            name = self._register(title, frame, visible, before, own, "map")
        except Exception:
            if layer is not None:
                self.project.removeMapLayer(layer.id())
            raise
        return self._result(name, frame, layer, report)

    def frame_around(self, focus, panel="right"):
        """対象の範囲 focus が、パネルと重ならない側に収まる 16:9 のスライド範囲を返す。"""
        focus = _rect(focus)
        if focus.width() <= 0 and focus.height() <= 0:
            raise ValueError("focus が点 1 つです。bbox(..., buffer=距離) などで広げてから渡してください")
        if panel == "none":
            fx0, fx1, fy0, fy1 = 0.06, 0.94, 0.07, 0.88
        elif panel == "right":
            fx0, fx1, fy0, fy1 = 0.05, 0.97 - PANEL_U / WIDTH_U, 0.07, 0.88
        else:
            fx0, fx1, fy0, fy1 = PANEL_U / WIDTH_U + 0.03, 0.96, 0.07, 0.88
        w = max(focus.width() / (fx1 - fx0), focus.height() / (fy1 - fy0) * ASPECT, 1e-9)
        h = w / ASPECT
        c = focus.center()
        x0 = c.x() - (fx0 + fx1) / 2.0 * w
        y1 = c.y() + (fy0 + fy1) / 2.0 * h
        return QgsRectangle(x0, y1 - h, x0 + w, y1)

    def _draw_panel(self, sheet, title, kicker, bullets, body, note, side, card, report):
        if side == "right":
            x0, x1 = WIDTH_U - PANEL_U, WIDTH_U
            ix0, ix1 = x0 + 56 * PX, WIDTH_U - MARGIN_U
        else:
            x0, x1 = 0.0, PANEL_U
            ix0, ix1 = MARGIN_U, PANEL_U - 56 * PX
        if card:
            sheet.card(x0, 0, x1, 100, fill=self.style["panel"])  # 上下の端までの白い面（角丸・影なし）
        sheet.rail()
        end = self._panel_content(sheet, title, kicker, bullets, body, note, ix0, ix1, report)
        if end > 960 * PX + 1e-6:
            report["overflow"] = True

    def _panel_content(self, sheet, title, kicker, bullets, body, note, x0, x1, report):
        st = self.style
        y, tsize = self._header(sheet, title, kicker, x0, x1, report, _steps(H1, 5.0, 0.2), max_lines=3)
        if not (body or bullets or note):
            return y
        y += 24 * PX
        limit = 960 * PX - (110 * PX if note else 0.0)
        paragraphs = [p for p in str(body).split("\n") if p.strip()] if body else []
        if paragraphs:
            rep = {}
            box = max(y + SUB * 1.5, limit if not bullets else y + (limit - y) * 0.4)
            y = sheet.bullets(paragraphs, x0, y, x1, box, _steps(SUB, 3.0), rep, marker=False)
            report.update(rep)
            if bullets:
                y += 24 * PX
        if bullets:
            rep = {}
            y = sheet.bullets(list(bullets), x0, y, x1, max(y + SUB * 1.5, limit), _steps(SUB, 3.0), rep)
            report["body_size"] = min(rep.get("body_size", 9), report.get("body_size", 9))
            report["overflow"] = report.get("overflow", False) or rep.get("overflow", False)
        if note:
            size, lines, over = self.ts.fit(note, x1 - x0, _steps(EYEBROW, 2.8), 3)
            y = sheet.text_box(x0, y + 48 * PX, lines, size, st["muted"], lh=1.4)
        return y

    def _result(self, name, frame, layer, report):
        warnings = report.pop("warnings", [])
        if report.get("overflow"):
            warnings.append("文字が枠に収まっていません。内容を減らすか、スライドを分けてください")
        if self.ts.fallback:
            warnings.append("日本語フォントが見つからず、代替フォントで組んでいます")
        overview = self._overview(self.slides())
        if overview is not None and not overview["frame"].contains(frame):
            warnings.append(
                "全体を見渡すスライド %r の範囲の外です。deck.fit_overview() で広げられます" % overview["name"]
            )
        return {
            "name": name,
            "frame": _rect_list(frame),
            "layer_id": layer.id() if layer is not None else None,
            "fit": report,
            "warnings": warnings,
        }

    # ------------------------------------------------------------ 整理
    def _owned(self, bookmark_id):
        return [lyr for lyr in self.project.mapLayers().values() if lyr.customProperty(OWNER_KEY) == bookmark_id]

    def remove(self, ref):
        """スライドを消す（ブックマーク、地図テーマ、slidekit が作った注記レイヤ）。残りは番号を詰める。"""
        slides = self.slides()
        slide = self._find(ref, slides)
        owned = self._owned(slide["id"])
        kept = [
            lyr.name()
            for lyr in self.project.mapLayers().values()
            if re.match(r"^%s\s" % SLIDE_RE.match(slide["name"]).group(1), lyr.name()) and lyr not in owned
        ]
        for layer in owned:
            self.project.removeMapLayer(layer.id())
        themes = self.project.mapThemeCollection()
        if themes.hasMapTheme(slide["name"]):
            themes.removeMapTheme(slide["name"])
        self.project.bookmarkManager().removeBookmark(slide["id"])
        self._renumber([s for s in slides if s is not slide])
        return {"removed": slide["name"], "layers_removed": len(owned), "layers_left": kept}

    def replace(self, ref, **kwargs):
        """slidekit で作ったスライドを、同じ番号・同じ場所のまま作り直す（内容の直しに使う）。

        kwargs は add_card / add_map と同じ。title を省くと元のタイトルのまま。
        """
        slides = self.slides()
        slide = self._find(ref, slides)
        kinds = [layer.customProperty(KIND_KEY) for layer in self._owned(slide["id"])]
        if not kinds:
            raise ValueError("%r は slidekit で作ったスライドではないので、作り直せません" % slide["name"])
        index = slides.index(slide)
        following = slides[index + 1]["title"] if index + 1 < len(slides) else "end"
        title = kwargs.pop("title", slide["title"])
        kwargs.setdefault("before", following)
        if "card" in kinds:
            kwargs.setdefault("frame", slide["frame"])
            self.remove(slide["name"])
            return self.add_card(title, **kwargs)
        if not ("extent" in kwargs or "focus" in kwargs):
            owned = self._owned(slide["id"])[0]
            stored = owned.customProperty(FOCUS_KEY)
            moved = "panel" in kwargs and kwargs["panel"] != owned.customProperty(PANEL_KEY)
            if stored and moved:  # パネルの向きを変えるときは、対象が隠れないよう範囲を決め直す
                kwargs["focus"] = [float(v) for v in str(stored).split(",")]
            else:
                kwargs["extent"] = slide["frame"]
                if stored:
                    kwargs["_focus_note"] = stored
        kwargs.setdefault("panel", self._owned(slide["id"])[0].customProperty(PANEL_KEY) or "right")
        note = kwargs.pop("_focus_note", None)
        kwargs.setdefault("layers", self.layers_of(slide["name"]))
        self.remove(slide["name"])
        result = self.add_map(title, **kwargs)
        if note and result["layer_id"]:
            self.project.mapLayer(result["layer_id"]).setCustomProperty(FOCUS_KEY, note)
        return result

    def reorder(self, names):
        """names（スライド名・タイトル・番号の並び）の順に番号を振り直す。挙げなかったものは元の順で後ろに続く。"""
        slides = self.slides()
        picked = []
        for ref in names:
            s = self._find(ref, slides)
            if s not in picked:
                picked.append(s)
        ordered = picked + [s for s in slides if s not in picked]
        self._renumber(ordered)
        return [s["name"] for s in self.slides()]

    def _frames_layer(self):
        for layer in self.project.mapLayers().values():
            if (
                isinstance(layer, QgsVectorLayer)
                and layer.name() == FRAMES_LAYER_NAME
                and layer.fields().indexOf("スライド") >= 0
            ):
                return layer
        return None

    def _pages_layer(self):
        for layer in self.project.mapLayers().values():
            if (
                isinstance(layer, QgsVectorLayer)
                and layer.name() == PAGES_LAYER_NAME
                and layer.fields().indexOf("name") >= 0
            ):
                return layer
        return None

    def _pdf_layout(self):
        """スライドを PDF にするための印刷レイアウト（「スライド一覧」をカバレッジレイヤにした地図帳）。"""
        pages = self._pages_layer()
        if pages is None:
            return None
        for layout in self.project.layoutManager().printLayouts():
            atlas = layout.atlas()
            if atlas.enabled() and atlas.coverageLayer() is not None and atlas.coverageLayer().id() == pages.id():
                return layout
        return None

    def sync_pages(self):
        """「スライド一覧」レイヤ（印刷レイアウトの地図帳が 1 ページずつ送るレイヤ）を、ブックマークから作り直す。

        レイヤのデータ（ファイル）をその場で書き換える。レイヤがないプロジェクトでは何もしない。
        """
        layer = self._pages_layer()
        if layer is None:
            return {"pages_layer": None}
        if layer.isEditable():
            raise RuntimeError("「スライド一覧」レイヤが編集中です。編集を終えてから実行してください")
        fields = layer.fields()
        manager = self.project.bookmarkManager()
        wanted = []
        for slide in self.slides():
            bookmark = manager.bookmarkById(slide["id"])
            rotation = bookmark.rotation() if hasattr(bookmark, "rotation") else 0.0
            source = bookmark.extent().crs() if bookmark.extent().crs().isValid() else self._crs()
            # 16:9 の画面に映る範囲（回転しているときは、回した四角形）
            ms = QgsMapSettings()
            ms.setDestinationCrs(source)
            ms.setOutputSize(QSize(1600, 900))
            ms.setExtent(QgsRectangle(bookmark.extent()))
            ms.setRotation(rotation)
            corners = [QgsPointXY(point.x(), point.y()) for point in ms.visiblePolygon()]
            geometry = QgsGeometry.fromPolygonXY([corners + corners[:1]])
            if layer.crs().isValid() and source != layer.crs():
                geometry.transform(QgsCoordinateTransform(source, layer.crs(), self.project))
            wanted.append((bookmark.name(), bookmark.group(), rotation, geometry))
        current = sorted((f["name"], f.geometry().asWkt(1)) for f in layer.getFeatures())
        if current == sorted((name, geometry.asWkt(1)) for name, _, _, geometry in wanted):
            return {"pages_layer": layer.name(), "pages": len(wanted), "changed": False}
        features = []
        for name, group, rotation, geometry in wanted:
            f = QgsFeature(fields)
            f["name"] = name
            if fields.indexOf("group") >= 0:
                f["group"] = group
            if fields.indexOf("rotation") >= 0:
                f["rotation"] = rotation
            f.setGeometry(geometry)
            features.append(f)
        provider = layer.dataProvider()
        provider.deleteFeatures([f.id() for f in layer.getFeatures()])
        ok = provider.addFeatures(features)[0]
        layer.updateExtents()
        layer.triggerRepaint()
        return {"pages_layer": layer.name(), "pages": len(features), "changed": True, "pages_ok": bool(ok)}

    def export_pdf(self, path):
        """スライドを 1 枚 1 ページの PDF に書き出す。プロジェクトに入っている印刷レイアウト（地図帳）を使う。

        その印刷レイアウトがないプロジェクトではエラーになる（作り方は docs/howto.md の「スライドを PDF にする」）。
        """
        layout = self._pdf_layout()
        if layout is None:
            raise RuntimeError(
                "スライドを PDF にする印刷レイアウトがありません"
                "（「スライド一覧」レイヤをカバレッジレイヤにした地図帳が必要です）"
            )
        path = os.path.abspath(os.path.expanduser(str(path)))
        if not path.lower().endswith(".pdf"):
            path += ".pdf"
        os.makedirs(os.path.dirname(path), exist_ok=True)
        pages = self.sync_pages()
        settings = QgsLayoutExporter.PdfExportSettings()
        settings.dpi = layout.renderContext().dpi()
        result, error = QgsLayoutExporter.exportToPdf(layout.atlas(), path, settings)
        if result != QgsLayoutExporter.Success:
            raise RuntimeError("PDF を書き出せませんでした: %s" % (error or result))
        return {"path": path, "pages": pages.get("pages"), "layout": layout.name()}

    def sync_frames(self):
        """「スライド枠」レイヤをブックマークから作り直す。レイヤのデータ（ファイル）をその場で書き換える。

        印刷レイアウト用の「スライド一覧」レイヤがあれば、それも作り直す（sync_pages）。
        """
        pages = self.sync_pages()
        layer = self._frames_layer()
        if layer is None:
            return dict({"frames_layer": None}, **pages)
        slides = self.slides()
        overview = self._overview(slides)
        groups, rects = {}, {}
        for s in slides:
            if s is overview:
                continue
            tol = s["frame"].width() * 1e-4
            key = tuple(int(round(v / tol)) for v in _rect_list(s["frame"]))
            groups.setdefault(key, []).append(SLIDE_RE.match(s["name"]).group(1))
            rects.setdefault(key, s["frame"])
        provider = layer.dataProvider()
        ids = [f.id() for f in layer.getFeatures()]
        features = []
        for key, numbers in groups.items():
            f = QgsFeature(layer.fields())
            f.setGeometry(QgsGeometry.fromRect(rects[key]))
            f["スライド"] = " · ".join(numbers)
            if layer.fields().indexOf("label_x") >= 0:
                f["label_x"] = rects[key].xMinimum()
            if layer.fields().indexOf("label_y") >= 0:
                f["label_y"] = rects[key].yMaximum()
            features.append(f)
        if layer.isEditable():
            raise RuntimeError("「スライド枠」レイヤが編集中です。編集を終えてから実行してください")
        ok = provider.addFeatures(features)[0]
        if ok:
            provider.deleteFeatures(ids)
        layer.updateExtents()
        layer.triggerRepaint()
        return dict({"frames_layer": layer.name(), "frames": len(features), "ok": bool(ok)}, **pages)

    def fit_overview(self, margin=0.04):
        """全体を見渡すスライドの範囲を、ほかの全スライドが入るように広げる（狭めはしない）。"""
        slides = self.slides()
        overview = self._overview(slides)
        if overview is None:
            return {"overview": None}
        box = QgsRectangle(overview["frame"])
        others = [s["frame"] for s in slides if s is not overview]
        inner = QgsRectangle(others[0])
        for frame in others[1:]:
            inner.combineExtentWith(frame)
        if box.contains(inner):
            return {"overview": overview["name"], "changed": False}
        inner.combineExtentWith(box)
        grown = _to_aspect(inner.buffered(max(inner.width(), inner.height()) * margin))
        manager = self.project.bookmarkManager()
        b = manager.bookmarkById(overview["id"])
        b.setExtent(QgsReferencedRectangle(grown, self._crs()))
        manager.updateBookmark(b)
        return {"overview": overview["name"], "changed": True, "frame": _rect_list(grown)}

    # ------------------------------------------------------------ 確認
    def render(self, ref, path=None, width=1600):
        """スライドを画像（PNG）に描いて、そのパスを返す。地図整飾（下端のスライド名と出典）は描かれない。"""
        slide = self._find(ref)
        themes = self.project.mapThemeCollection()
        ms = QgsMapSettings()
        ms.setDestinationCrs(self._crs())
        ms.setBackgroundColor(self.project.backgroundColor())
        height = int(round(width / ASPECT))
        ms.setOutputSize(QSize(int(width), height))
        ms.setOutputDpi(96)
        if slide["has_theme"]:
            ms.setLayers(themes.mapThemeVisibleLayers(slide["name"]))
            ms.setLayerStyleOverrides(themes.mapThemeStyleOverrides(slide["name"]))
        else:
            ms.setLayers(self.project.layerTreeRoot().checkedLayers())
        ms.setExtent(QgsRectangle(slide["frame"]))
        context = QgsExpressionContext()
        context.appendScope(QgsExpressionContextUtils.globalScope())
        context.appendScope(QgsExpressionContextUtils.projectScope(self.project))
        context.appendScope(QgsExpressionContextUtils.mapSettingsScope(ms))
        ms.setExpressionContext(context)
        image = QImage(int(width), height, QImage.Format.Format_ARGB32_Premultiplied)
        image.fill(self.project.backgroundColor())
        painter = QPainter(image)
        try:
            QgsMapRendererCustomPainterJob(ms, painter).renderSynchronously()
        finally:
            painter.end()
        if path is None:
            handle, path = tempfile.mkstemp(
                prefix="slide-%s-" % SLIDE_RE.match(slide["name"]).group(1),
                suffix=".png",
                dir=QgsProcessingUtils.tempFolder(),
            )
            os.close(handle)
        image.save(path, "PNG")
        return path

    def preview(self, *refs, attach=True):
        """スライドを画像にして確認する。1 枚ならそのまま、複数なら 2 列に並べた 1 枚の画像にする。

        Mapsuke の中では、画像をエージェントの次のリクエストに添付する（mapsuke:view_image）。
        """
        refs = [r for group in refs for r in (group if isinstance(group, (list, tuple)) else [group])]
        if not refs:
            raise ValueError("スライド名か番号を 1 つ以上渡してください")
        if len(refs) == 1:
            path = self.render(refs[0])
        else:
            refs = refs[:6]
            tile_w, gap = 784, 12
            tile_h = int(round(tile_w / ASPECT))
            rows = (len(refs) + 1) // 2
            sheet = QImage(
                tile_w * 2 + gap * 3, tile_h * rows + gap * (rows + 1), QImage.Format.Format_ARGB32_Premultiplied
            )
            sheet.fill(QColor("#2b3640"))
            painter = QPainter(sheet)
            try:
                for i, ref in enumerate(refs):
                    tile = QImage(self.render(ref, width=tile_w * 2)).scaled(
                        tile_w, tile_h, Qt.AspectRatioMode.IgnoreAspectRatio, Qt.TransformationMode.SmoothTransformation
                    )
                    painter.drawImage(gap + (i % 2) * (tile_w + gap), gap + (i // 2) * (tile_h + gap), tile)
            finally:
                painter.end()
            handle, path = tempfile.mkstemp(prefix="slides-", suffix=".png", dir=QgsProcessingUtils.tempFolder())
            os.close(handle)
            sheet.save(path, "PNG")
        attached = False
        if attach:
            try:
                import processing
                from qgis.core import QgsApplication

                if QgsApplication.processingRegistry().algorithmById("mapsuke:view_image") is not None:
                    processing.run("mapsuke:view_image", {"INPUT": path})
                    attached = True
            except Exception as exc:  # 添付できなくても、画像のパスは返す
                attached = "failed: %s" % exc
        return {"image": path, "attached": attached}

    def _controller(self):
        try:
            import qgis.utils

            return getattr(qgis.utils, "_qgis_slides", None)
        except Exception:
            return None

    def goto(self, ref, animate=False):
        """キャンバスをそのスライドの表示にする（スライド送りのスクリプトが入っていれば、それを使う）。"""
        slide = self._find(ref)
        controller = self._controller()
        if controller is not None:
            controller.reload()
            names = [s["name"] for s in controller.slides]
            if slide["name"] in names:
                controller.goto(names.index(slide["name"]), animate=animate)
                return slide["name"]
        if self.iface is None:
            return slide["name"]
        themes = self.project.mapThemeCollection()
        if slide["has_theme"]:
            themes.applyTheme(slide["name"], self.project.layerTreeRoot(), self.iface.layerTreeView().layerTreeModel())
        canvas = self.iface.mapCanvas()
        f = slide["frame"]
        mupp = max(f.width() / max(1, canvas.width()), f.height() / max(1, canvas.height()))
        c = f.center()
        canvas.setExtent(
            QgsRectangle(
                c.x() - mupp * canvas.width() / 2,
                c.y() - mupp * canvas.height() / 2,
                c.x() + mupp * canvas.width() / 2,
                c.y() + mupp * canvas.height() / 2,
            )
        )
        canvas.refresh()
        return slide["name"]
