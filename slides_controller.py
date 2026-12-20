# -*- coding: utf-8 -*-
"""
QGIS Slides — マップキャンバスをスライドのように送るための小さなコントローラ

    スライド = 空間ブックマーク（どこを見せるか）+ 同じ名前の地図テーマ（何をどう見せるか）

・プロジェクトのブックマークのうち、名前が数字で始まるものをスライドとして番号順に並べます。
・同じ名前の地図テーマがあれば適用します（なければ表示状態はそのまま）。
・表示中のレイヤに時系列設定があれば、スライドに入ったときにアニメーションを再生します。
・プロジェクト変数 @slide_title / @slide_no / @slide_total を更新します（地図整飾などで利用）。

キー操作（マップキャンバスにフォーカスがあるとき）
    PageDown / PageUp : 次へ / 前へ        Home / End : 最初 / 最後
    .（ピリオド）     : いまのスライドの位置に戻る
発表モード中はウィンドウ全体で有効になり、→ / ← も使えます。Esc で発表モードを終了します。

書体：スライドの文字は LINE Seed JP で組んでいます。OS に入っていなければ、プロジェクトの
fonts フォルダにある書体を、この QGIS を閉じるまでのあいだだけ読み込んで使います（OS には入れません）。

このファイルはプロジェクトのマクロ（プロジェクト → プロパティ → マクロ）にも同じ内容で
埋め込まれています。マクロを使わない場合は、Python コンソールのエディタで開いて実行してください。
"""

import glob
import math
import os
import re
from contextlib import contextmanager

from qgis.PyQt.QtCore import QElapsedTimer, QMetaObject, QObject, QRectF, QSize, Qt, QTimer
from qgis.PyQt.QtGui import QColor, QFontDatabase, QKeySequence, QPainter
from qgis.PyQt.QtWidgets import QAbstractButton, QComboBox, QDockWidget, QInputDialog, QToolBar, QWidget

try:  # Qt6
    from qgis.PyQt.QtGui import QAction, QShortcut
except ImportError:  # Qt5
    from qgis.PyQt.QtWidgets import QAction, QShortcut

import qgis.utils
from qgis.core import (
    Qgis,
    QgsAnnotationLayer,
    QgsBookmark,
    QgsCoordinateTransform,
    QgsFeature,
    QgsGeometry,
    QgsLayoutItemLabel,
    QgsMapSettings,
    QgsMapThemeCollection,
    QgsPalLayerSettings,
    QgsPointXY,
    QgsProject,
    QgsRectangle,
    QgsReferencedRectangle,
    QgsSettings,
    QgsTemporalNavigationObject,
    QgsVectorLayer,
    QgsVectorLayerSimpleLabeling,
)

SLIDE_RE = re.compile(r"^\s*(\d+)[\s._:：\-]*(.*)$")
FONT_FAMILY = "LINE Seed JP"  # スライドの書体
FONT_FOLDER = "fonts"  # プロジェクトと同じ場所の、書体を入れたフォルダ
BOOKMARK_GROUP = "スライド"
PAGES_LAYER = "スライド一覧"  # 印刷レイアウトの地図帳で使うレイヤ（スライド 1 枚 = 1 地物）


def _nav_mode(*names):
    """時系列ナビゲーションのモード（QGIS のバージョンで列挙の場所が違う）"""
    for holder in (getattr(Qgis, "TemporalNavigationMode", None), QgsTemporalNavigationObject):
        for name in names:
            if holder is not None and hasattr(holder, name):
                return getattr(holder, name)
    return None


MODE_OFF = _nav_mode("Disabled", "NavigationOff")
MODE_ANIMATED = _nav_mode("Animated")


class TransitionOverlay(QWidget):
    """スライド間の移動を描くための一時的な覆い。

    移動前と移動後のキャンバス画像を、地図上の位置と縮尺を保ったまま重ねて描くので、
    地図の再描画を待たずに滑らかにズーム／パンして見せられる。
    """

    def __init__(self, canvas):
        super().__init__(canvas.parentWidget())
        self.setAttribute(Qt.WidgetAttribute.WA_TransparentForMouseEvents, True)
        self.background = QColor("#ffffff")
        self.view = (0.0, 0.0, 1.0)  # 画面中心の地図座標と、1ピクセルあたりの地図単位
        self.layers = []  # [(画像の辞書, 不透明度), ...] 下から順
        self.hide()

    def paintEvent(self, event):
        painter = QPainter(self)
        painter.fillRect(self.rect(), self.background)
        painter.setRenderHint(QPainter.RenderHint.SmoothPixmapTransform, True)
        cx, cy, mupp = self.view
        width, height = float(self.width()), float(self.height())
        for image, alpha in self.layers:
            if alpha <= 0.0:
                continue
            pix = image["pix"]
            ratio = pix.devicePixelRatio() or 1.0
            w, h = pix.width() / ratio, pix.height() / ratio
            scale = image["mupp"] / mupp
            left = (image["cx"] - cx) / mupp + width / 2.0 - w * scale / 2.0
            top = (cy - image["cy"]) / mupp + height / 2.0 - h * scale / 2.0
            x0, y0 = max(0.0, left), max(0.0, top)
            x1, y1 = min(width, left + w * scale), min(height, top + h * scale)
            if x1 <= x0 or y1 <= y0:
                continue
            source = QRectF(
                (x0 - left) / scale * ratio,
                (y0 - top) / scale * ratio,
                (x1 - x0) / scale * ratio,
                (y1 - y0) / scale * ratio,
            )
            painter.setOpacity(min(1.0, alpha))
            painter.drawPixmap(QRectF(x0, y0, x1 - x0, y1 - y0), pix, source)
        painter.end()


class SlideController(QObject):
    def __init__(self, iface):
        super().__init__(iface.mainWindow())
        self.iface = iface
        self.canvas = iface.mapCanvas()
        self.project = QgsProject.instance()
        self.slides = []
        self.index = 0
        self._presenting = False
        self._was_fullscreen = False
        self._widgets_before = "all"
        self._transition = None
        self._play_on_arrival = False
        self._overlay = TransitionOverlay(self.canvas) if self.canvas.parentWidget() is not None else None
        self._clock = QElapsedTimer()
        self._timer = QTimer(self)
        self._timer.setInterval(16)
        self._timer.timeout.connect(self._tick)
        self._build_ui()
        manager = self.project.bookmarkManager()
        self._signals = [
            (manager.bookmarkAdded, self.reload),
            (manager.bookmarkRemoved, self.reload),
            (manager.bookmarkChanged, self.reload),
            (self.project.readProject, self.reload),
            (self.project.cleared, self.reload),
            (self.canvas.mapCanvasRefreshed, self._on_canvas_refreshed),
        ]
        for signal, slot in self._signals:
            signal.connect(slot)
        self.reload()

    # ------------------------------------------------------------------ UI
    def _build_ui(self):
        window = self.iface.mainWindow()
        self.toolbar = QToolBar("QGIS Slides", window)
        self.toolbar.setObjectName("QgisSlidesToolbar")
        window.addToolBar(self.toolbar)

        def action(text, tip, slot):
            a = QAction(text, self.toolbar)
            a.setToolTip(tip)
            a.triggered.connect(lambda *_: slot())
            self.toolbar.addAction(a)
            return a

        action("◀ 前へ", "前のスライド（PageUp）", self.previous)
        self.combo = QComboBox(self.toolbar)
        self.combo.setMinimumContentsLength(18)
        self.combo.setToolTip("スライドを選んで移動")
        self.combo.activated.connect(lambda i: self.goto(i))
        self.toolbar.addWidget(self.combo)
        action("次へ ▶", "次のスライド（PageDown）", self.next)
        action("戻る", "いまのスライドの位置に戻る（.）", self.refocus)
        self.toolbar.addSeparator()
        self.present_action = action("発表モード", "地図だけを全画面で表示（Esc で終了）", self.toggle_presentation)
        self.toolbar.addSeparator()
        action("＋追加", "いまの表示状態を新しいスライドとして保存", self.add_slide)
        action("上書き", "いまの表示状態で、このスライドを上書き", self.update_slide)

        def shortcuts(parent, context, keys):
            made = []
            for key, slot in keys:
                s = QShortcut(QKeySequence(key), parent)
                s.setContext(context)
                s.activated.connect(slot)
                made.append(s)
            return made

        keys = [
            ("PgDown", self.next),
            ("PgUp", self.previous),
            ("Home", self.first),
            ("End", self.last),
            (".", self.refocus),
        ]
        # ふだんはキャンバスにフォーカスがあるときだけ効く
        self._canvas_keys = shortcuts(self.canvas, Qt.ShortcutContext.WidgetWithChildrenShortcut, keys)
        # 発表モード中はウィンドウ全体で効く
        self._window_keys = shortcuts(
            window,
            Qt.ShortcutContext.WindowShortcut,
            keys + [("Right", self.next), ("Left", self.previous), ("Esc", self.toggle_presentation)],
        )
        self._update_shortcut_scope()

    def _update_shortcut_scope(self):
        for s in self._canvas_keys:
            s.setEnabled(not self._presenting)
        for s in self._window_keys:
            s.setEnabled(self._presenting)

    def unload(self):
        self._finish_transition(arrive=False)
        if self._overlay is not None:
            self._overlay.deleteLater()
            self._overlay = None
        for signal, slot in self._signals:
            try:
                signal.disconnect(slot)
            except Exception:
                pass
        if self._presenting:
            try:
                self.toggle_presentation()
            except Exception:
                pass
        try:
            self._stop_temporal()
        except Exception:
            pass
        for s in self._canvas_keys + self._window_keys:
            s.setEnabled(False)
            s.deleteLater()
        self._canvas_keys, self._window_keys = [], []
        self.iface.mainWindow().removeToolBar(self.toolbar)
        self.toolbar.deleteLater()
        self.deleteLater()

    # ------------------------------------------------------------ スライド
    def reload(self, *_):
        current = self.slides[self.index]["name"] if self.slides and self.index < len(self.slides) else None
        found = []
        for bookmark in self.project.bookmarkManager().bookmarks():
            m = SLIDE_RE.match(bookmark.name())
            if m:
                found.append((int(m.group(1)), bookmark.name(), m.group(2).strip() or bookmark.name(), bookmark))
        found.sort(key=lambda t: (t[0], t[1]))
        self.slides = [{"no": no, "name": name, "title": title, "bookmark": bm} for no, name, title, bm in found]
        names = [s["name"] for s in self.slides]
        self.index = names.index(current) if current in names else min(self.index, max(0, len(names) - 1))
        self.combo.blockSignals(True)
        self.combo.clear()
        self.combo.addItems(names)
        self.combo.setCurrentIndex(self.index if names else -1)
        self.combo.blockSignals(False)

    def next(self):
        self.goto(self.index + 1)

    def previous(self):
        self.goto(self.index - 1)

    def first(self):
        self.goto(0)

    def last(self):
        self.goto(len(self.slides) - 1)

    def refocus(self):
        self.goto(self.index)

    def goto(self, index, animate=True):
        if not self.slides:
            self.iface.messageBar().pushMessage(
                "QGIS Slides", "名前が数字で始まるブックマークがありません（例: 01 表紙）", Qgis.MessageLevel.Warning, 5
            )
            return
        index = max(0, min(int(index), len(self.slides) - 1))
        slide = self.slides[index]
        self.index = index
        self._finish_transition(arrive=False)  # 連打されたら前の演出は打ち切る
        before = self._capture() if animate and self._overlay is not None and self.canvas.isVisible() else None

        with self._quiet():
            themes = self.project.mapThemeCollection()
            if themes.hasMapTheme(slide["name"]):
                themes.applyTheme(
                    slide["name"], self.project.layerTreeRoot(), self.iface.layerTreeView().layerTreeModel()
                )
                self._sync_canvas_layers()
            self._set_variables(slide)
            self._prepare_temporal()
            self.combo.blockSignals(True)
            self.combo.setCurrentIndex(index)
            self.combo.blockSignals(False)

            # キャンバス本体はすぐ目的地へ移し、描画させておく（移動の演出は覆いの上で行う）
            x, y, mupp, rotation = self._target(slide["bookmark"])
            turned = abs(rotation - self.canvas.rotation()) > 0.05
            self._apply_view(x, y, mupp, rotation)
        self.canvas.refresh()
        if before is None:
            QTimer.singleShot(250, self._arrive)
        else:
            self._begin_transition(before, (x, y, mupp), turned)

    @contextmanager
    def _quiet(self):
        """スライドを送っただけでは「未保存の変更」にしない。
        この中で付いた印だけを消すので、送る前からあった未保存の変更や、あとからの保存には触らない"""
        was_dirty = self.project.isDirty()
        try:
            yield
        finally:
            if not was_dirty and self.project.isDirty():
                self.project.setDirty(False)

    def _sync_canvas_layers(self):
        """レイヤの表示切り替えをその場でキャンバスに反映させる。
        QGIS は少し遅れて反映するので、任せておくと送ったあとに「未保存の変更」の印が付く"""
        try:
            self.iface.layerTreeCanvasBridge().setCanvasLayers()
        except Exception:
            pass

    def _set_variables(self, slide):
        variables = dict(self.project.customVariables())
        variables.update({"slide_title": slide["title"], "slide_no": self.index + 1, "slide_total": len(self.slides)})
        self.project.setCustomVariables(variables)

    # ------------------------------------------------------------ 視点移動
    def _target(self, bookmark):
        extent = QgsRectangle(bookmark.extent())
        source = bookmark.extent().crs()
        dest = self.canvas.mapSettings().destinationCrs()
        if source.isValid() and dest.isValid() and source != dest:
            try:
                extent = QgsCoordinateTransform(source, dest, self.project).transformBoundingBox(extent)
            except Exception:
                pass
        width = max(1, self.canvas.width())
        height = max(1, self.canvas.height())
        mupp = max(extent.width() / width, extent.height() / height)  # 枠全体が収まる縮尺
        rotation = bookmark.rotation() if hasattr(bookmark, "rotation") else 0.0
        center = extent.center()
        return center.x(), center.y(), mupp, rotation

    def _apply_view(self, x, y, mupp, rotation):
        half_w = mupp * max(1, self.canvas.width()) / 2.0
        half_h = mupp * max(1, self.canvas.height()) / 2.0
        if abs(self.canvas.rotation() - rotation) > 1e-6:
            self.canvas.setRotation(rotation)
        self.canvas.setExtent(QgsRectangle(x - half_w, y - half_h, x + half_w, y + half_h))

    def _capture(self):
        center = self.canvas.center()
        return {"pix": self.canvas.grab(), "cx": center.x(), "cy": center.y(), "mupp": self.canvas.mapUnitsPerPixel()}

    def _begin_transition(self, before, view, turned):
        x0, y0, m0 = before["cx"], before["cy"], before["mupp"]
        x1, y1, m1 = view
        distance = math.hypot(x1 - x0, y1 - y0)
        zoom = abs(math.log(m1 / m0)) if m0 > 0 and m1 > 0 else 0.0
        # 視点が同じ（または回転が変わる）ときは、その場でふわっと入れ替える
        still = turned or m0 <= 0 or (distance < m1 and zoom < 0.005)
        if still:
            before.update({"cx": x1, "cy": y1, "mupp": m1})
            x0, y0, m0 = x1, y1, m1
        far = min(1.0, distance / (max(m0, m1) * max(1, self.canvas.width())))
        self._transition = {
            "a": before,
            "b": None,
            "b_at": 0.0,
            "still": still,
            "from": (x0, y0, m0),
            "to": (x1, y1, m1),
            "bump": 0.0 if still else 0.3 * max(0.0, far - 0.5) * 2.0,  # 遠くへ飛ぶときは少し引く
            "ms": 450.0 if still else 800.0 + 450.0 * far + 300.0 * min(1.0, zoom / 3.0),
        }
        overlay = self._overlay
        overlay.setGeometry(self.canvas.geometry())
        overlay.background = QColor(self.project.backgroundColor())
        overlay.view = (x0, y0, m0)
        overlay.layers = [(before, 1.0)]
        overlay.show()
        overlay.raise_()
        self._clock.start()
        self._timer.start()

    def _on_canvas_refreshed(self):
        if self._transition is not None and self._transition["b"] is None:
            QTimer.singleShot(40, self._capture_destination)

    def _capture_destination(self):
        tr = self._transition
        if tr is None or tr["b"] is not None or self.canvas.isDrawing():
            return  # 描画中なら、次の描画完了でもう一度呼ばれる
        if self._clock.elapsed() < 60:
            QTimer.singleShot(60, self._capture_destination)
            return
        tr["b"] = self._capture()
        tr["b_at"] = float(self._clock.elapsed())

    def _tick(self):
        tr = self._transition
        if tr is None:
            self._timer.stop()
            return
        now = float(self._clock.elapsed())
        t = min(1.0, now / tr["ms"])
        e = 4 * t * t * t if t < 0.5 else 1 - pow(-2 * t + 2, 3) / 2  # ease in-out
        (x0, y0, m0), (x1, y1, m1) = tr["from"], tr["to"]
        a, b = tr["a"], tr["b"]
        shown = 0.0 if b is None else min(1.0, (now - tr["b_at"]) / (350.0 if tr["still"] else 220.0))
        if tr["still"]:
            view = (x1, y1, m1)
            layers = [(a, 1.0), (b, shown)]
        else:
            base = math.exp(math.log(m0) + (math.log(m1) - math.log(m0)) * e)
            if m1 < m0:  # 寄るとき: 目的地が画面上をまっすぐ中央へ寄ってくる
                g = 1.0 - (1.0 - e) * base / m0
            else:  # 引くとき: 出発地が画面上をまっすぐ遠ざかる
                g = e * base / m1
            view = (x0 + (x1 - x0) * g, y0 + (y1 - y0) * g, base * (1.0 + tr["bump"] * math.sin(math.pi * e)))
            if m1 < m0 * 0.98:  # 寄る: 広い方（移動前）を下に敷き、移動後を上に浮かべる
                layers = [(a, 1.0), (b, min(shown, e * 1.8))]
            elif m1 > m0 * 1.02:  # 引く: 広い方（移動後）を下に敷き、移動前は縮みながら消える
                fade = max(0.0, (e - 0.5) / 0.5)
                layers = [(b, shown), (a, 1.0 - fade * fade * shown)]
            else:  # 横移動
                layers = [(a, 1.0), (b, shown)]
        self._overlay.view = view
        self._overlay.layers = [(image, alpha) for image, alpha in layers if image is not None]
        self._overlay.update()
        if (t >= 1.0 and b is not None and shown >= 1.0) or now > tr["ms"] + 2500.0:
            self._finish_transition()

    def _finish_transition(self, arrive=True):
        if self._transition is None:
            return
        self._transition = None
        self._timer.stop()
        if self._overlay is not None:
            self._overlay.hide()
            self._overlay.layers = []
        if arrive:
            self._arrive()

    def _arrive(self):
        if self._play_on_arrival:
            self._play_on_arrival = False
            nav = self._navigation()
            if nav is not None:
                with self._quiet():
                    nav.playForward()

    # ---------------------------------------------------------- 時系列再生
    def _navigation(self):
        controller = self.canvas.temporalController()
        return controller if isinstance(controller, QgsTemporalNavigationObject) else None

    def _set_navigation_mode(self, mode, button_name):
        nav = self._navigation()
        if nav is None or mode is None or nav.navigationMode() == mode:
            return nav
        # 時系列コントローラパネルのボタン経由で切り替える（パネルの表示と揃えるため）
        button = self.iface.mainWindow().findChild(QAbstractButton, button_name)
        if button is not None and button.isEnabled():
            button.click()
        if nav.navigationMode() != mode:
            nav.setNavigationMode(mode)
        return nav

    def _stop_temporal(self):
        nav = self._navigation()
        if nav is None or MODE_OFF is None or nav.navigationMode() == MODE_OFF:
            return
        nav.pause()
        self._set_navigation_mode(MODE_OFF, "mNavigationOff")

    def _prepare_temporal(self):
        """表示中のレイヤに時系列設定があれば、先頭フレームで待機させる（到着したら再生）"""
        self._play_on_arrival = False
        for layer in self.project.layerTreeRoot().checkedLayers():
            properties = layer.temporalProperties()
            if properties is not None and properties.isActive():
                break
        else:
            self._stop_temporal()
            return
        nav = self._set_navigation_mode(MODE_ANIMATED, "mNavigationAnimated")
        if nav is not None:
            nav.pause()
            nav.rewindToStart()
            self._play_on_arrival = True

    # ------------------------------------------------------------ 発表モード
    def _all_widgets_visible(self):
        """QGIS が覚えている「何も隠していない」状態か（地図のみ表示、パネルの表示切り替えで変わる）"""
        return QgsSettings().value("UI/allWidgetsVisible", True, type=bool)

    def _map_only(self):
        """「地図のみ表示」が効いているか（ステータスバーが隠れるのは、このときだけ）"""
        return not self._all_widgets_visible() and not self.iface.mainWindow().statusBar().isVisible()

    def _visible_docks(self):
        return sum(1 for dock in self.iface.mainWindow().findChildren(QDockWidget) if dock.isVisible())

    def toggle_presentation(self):
        window = self.iface.mainWindow()
        map_only = window.findChild(QAction, "mActionToggleMapOnly")
        panels = window.findChild(QAction, "mActionTogglePanelsVisibility")
        full_screen = window.findChild(QAction, "mActionToggleFullScreen")
        # 「地図のみ表示」は押すたびに隠す／戻すが入れ替わる。いまの状態を見てから押さないと、
        # 発表モードに入るつもりで「戻す」、終わるつもりで「隠す」になってしまう
        if not self._presenting:
            self._was_fullscreen = window.isFullScreen()
            if full_screen is not None and not self._was_fullscreen:
                full_screen.trigger()
            self._widgets_before = "all"
            if self._map_only():
                self._widgets_before = "map_only"  # すでに地図のみ表示。終わるときもそのままにする
            elif map_only is not None:
                if not self._all_widgets_visible():
                    # パネルを隠してある（Ctrl+Tab）か、前回の状態が設定に残っている。いったん戻してから隠す
                    docks = self._visible_docks()
                    map_only.trigger()
                    if self._visible_docks() > docks:
                        self._widgets_before = "panels_hidden"
                map_only.trigger()
        else:
            if self._map_only() and self._widgets_before != "map_only" and map_only is not None:
                map_only.trigger()
                if self._widgets_before == "panels_hidden" and panels is not None:
                    panels.trigger()  # 発表の前と同じく、パネルを隠した状態に戻す
            if full_screen is not None and not self._was_fullscreen and window.isFullScreen():
                full_screen.trigger()
        self._presenting = not self._presenting
        self._update_shortcut_scope()
        self.canvas.setFocus()
        # 画面の大きさが変わるので、落ち着いてから位置を合わせ直す
        QTimer.singleShot(500, lambda: self.goto(self.index, animate=False))

    # ------------------------------------------------------- スライドの編集
    def _save_state(self, name):
        record = QgsMapThemeCollection.createThemeFromCurrentState(
            self.project.layerTreeRoot(), self.iface.layerTreeView().layerTreeModel()
        )
        themes = self.project.mapThemeCollection()
        if themes.hasMapTheme(name):
            themes.update(name, record)
        else:
            themes.insert(name, record)
        extent = QgsReferencedRectangle(self.canvas.extent(), self.canvas.mapSettings().destinationCrs())
        manager = self.project.bookmarkManager()
        existing = [b for b in manager.bookmarks() if b.name() == name]
        bookmark = existing[0] if existing else QgsBookmark()
        bookmark.setName(name)
        bookmark.setGroup(BOOKMARK_GROUP)
        bookmark.setExtent(extent)
        if hasattr(bookmark, "setRotation"):
            bookmark.setRotation(self.canvas.rotation())
        if existing:
            manager.updateBookmark(bookmark)
        else:
            manager.addBookmark(bookmark)
        self.reload()
        names = [s["name"] for s in self.slides]
        if name in names:
            self.index = names.index(name)
            self.combo.setCurrentIndex(self.index)
            self._set_variables(self.slides[self.index])
            self.canvas.refresh()

    # ------------------------------------------- 印刷レイアウト（地図帳）用
    def sync_pages(self):
        """「スライド一覧」レイヤを、いまのスライド（ブックマーク）に合わせて作り直す。

        印刷レイアウトの地図帳は、このレイヤの地物を 1 ページずつ送って PDF にする。
        レイヤがないプロジェクトでは何もしない。変わったときだけ True を返す。
        """
        layers = [
            layer
            for layer in self.project.mapLayersByName(PAGES_LAYER)
            if isinstance(layer, QgsVectorLayer) and layer.fields().lookupField("name") >= 0
        ]
        if not layers:
            return False
        layer = layers[0]
        fields = layer.fields()
        self.reload()
        wanted = []
        for slide in self.slides:
            bookmark = slide["bookmark"]
            rotation = bookmark.rotation() if hasattr(bookmark, "rotation") else 0.0
            # 16:9 の画面に映る範囲（回転しているときは、回した四角形）
            settings = QgsMapSettings()
            settings.setDestinationCrs(bookmark.extent().crs())
            settings.setOutputSize(QSize(1600, 900))
            settings.setExtent(QgsRectangle(bookmark.extent()))
            settings.setRotation(rotation)
            corners = [QgsPointXY(point.x(), point.y()) for point in settings.visiblePolygon()]
            geometry = QgsGeometry.fromPolygonXY([corners + corners[:1]])
            source = bookmark.extent().crs()
            if source.isValid() and layer.crs().isValid() and source != layer.crs():
                geometry.transform(QgsCoordinateTransform(source, layer.crs(), self.project))
            wanted.append((bookmark.name(), bookmark.group(), rotation, geometry))
        current = sorted((f["name"], f.geometry().asWkt(1)) for f in layer.getFeatures())
        if current == sorted((name, geometry.asWkt(1)) for name, _, _, geometry in wanted):
            return False
        features = []
        for name, group, rotation, geometry in wanted:
            feature = QgsFeature(fields)
            feature.setAttribute("name", name)
            if fields.lookupField("group") >= 0:
                feature.setAttribute("group", group)
            if fields.lookupField("rotation") >= 0:
                feature.setAttribute("rotation", rotation)
            feature.setGeometry(geometry)
            features.append(feature)
        provider = layer.dataProvider()
        provider.deleteFeatures([f.id() for f in layer.getFeatures()])
        provider.addFeatures(features)
        layer.updateExtents()
        layer.triggerRepaint()
        return True

    def add_slide(self):
        number = max([s["no"] for s in self.slides] or [0]) + 1
        title, ok = QInputDialog.getText(
            self.iface.mainWindow(),
            "スライドを追加",
            "いまの表示範囲とレイヤの状態を、%02d 番のスライドとして保存します。\nタイトル:" % number,
        )
        if ok and title.strip():
            self._save_state("%02d %s" % (number, title.strip()))

    def update_slide(self):
        if self.slides:
            self._save_state(self.slides[self.index]["name"])
            self.iface.messageBar().pushMessage(
                "QGIS Slides",
                "「%s」をいまの表示状態で上書きしました" % self.slides[self.index]["name"],
                Qgis.MessageLevel.Success,
                3,
            )


# ---------------------------------------------------------------- 書体
def _font_families():
    try:  # Qt6
        names = QFontDatabase.families()
    except TypeError:  # Qt5
        names = QFontDatabase().families()
    # 同じ名前の書体が複数あると「LINE Seed JP [FWKS]」のように提供元が付くので、外して比べる
    return {re.sub(r"\s*\[[^\]]*\]$", "", name) for name in names}


def _with_font(fmt):
    """LINE Seed JP を指定していたのに、代わりの書体になっている文字の書式を LINE Seed JP に戻す。"""
    font = fmt.font()
    if FONT_FAMILY not in fmt.families() or font.family() == FONT_FAMILY:
        return None
    font.setFamily(FONT_FAMILY)
    if hasattr(font, "setFamilies"):  # 代わりの書体を探したときの候補が残っていると、そちらが優先される
        font.setFamilies([FONT_FAMILY])
    fmt.setFont(font)
    return fmt


def _refont_labeling(layer):
    labeling = layer.labeling()
    if labeling is None:
        return False
    if isinstance(labeling, QgsVectorLayerSimpleLabeling):
        settings = QgsPalLayerSettings(labeling.settings())
        fmt = _with_font(settings.format())
        if fmt is None:
            return False
        settings.setFormat(fmt)
        layer.setLabeling(QgsVectorLayerSimpleLabeling(settings))
        return True
    root = getattr(labeling, "rootRule", None)
    if root is None:
        return False
    labeling = labeling.clone()
    changed = False
    rules = list(labeling.rootRule().children())
    while rules:
        rule = rules.pop()
        rules.extend(rule.children())
        if rule.settings() is None:
            continue
        settings = QgsPalLayerSettings(rule.settings())
        fmt = _with_font(settings.format())
        if fmt is not None:
            settings.setFormat(fmt)
            rule.setSettings(settings)
            changed = True
    if changed:
        layer.setLabeling(labeling)
    return changed


def use_bundled_fonts(iface=None, project=None):
    """LINE Seed JP が OS に入っていなければ、fonts フォルダの書体をこの QGIS の起動中だけ読み込み、
    代わりの書体で組まれていた文字（注記、ラベル、地図整飾、印刷レイアウト）を LINE Seed JP に戻す。
    代わりの書体のままだと、太字が文字によって効いたり効かなかったりして、太さが混じって見える"""
    project = project or QgsProject.instance()
    if FONT_FAMILY in _font_families() or not project.homePath():
        return False
    folder = os.path.join(project.homePath(), FONT_FOLDER)
    for path in sorted(glob.glob(os.path.join(folder, "*.ttf")) + glob.glob(os.path.join(folder, "*.otf"))):
        QFontDatabase.addApplicationFont(path)
    if FONT_FAMILY not in _font_families():
        return False
    was_dirty = project.isDirty()
    layers = list(project.mapLayers().values()) + [project.mainAnnotationLayer()]
    for layer in layers:
        if isinstance(layer, QgsAnnotationLayer):
            changed = False
            for item_id, item in list(layer.items().items()):
                if not (hasattr(item, "format") and hasattr(item, "setFormat")):
                    continue
                fmt = _with_font(item.format())
                if fmt is not None:
                    new = item.clone()
                    new.setFormat(fmt)
                    layer.replaceItem(item_id, new)
                    changed = True
            if changed:
                layer.triggerRepaint()
        elif isinstance(layer, QgsVectorLayer) and _refont_labeling(layer):
            layer.triggerRepaint()
    for layout in project.layoutManager().printLayouts():
        for item in layout.items():
            if isinstance(item, QgsLayoutItemLabel):
                fmt = _with_font(item.textFormat())
                if fmt is not None:
                    item.setTextFormat(fmt)
                    item.refresh()
    # 地図整飾（下端のスライド名と出典）は、設定を読み直すと新しい書体で組み直される
    iface = iface or qgis.utils.iface
    if iface is not None:
        for obj in iface.mainWindow().findChildren(QObject):
            if obj.metaObject().className() in ("QgsDecorationTitle", "QgsDecorationCopyright"):
                QMetaObject.invokeMethod(obj, "projectRead")
        iface.mapCanvas().refresh()
    if not was_dirty and project.isDirty():
        project.setDirty(False)
    return True


# ---------------------------------------------------------------- 入口
def install(start=True):
    uninstall()
    try:
        use_bundled_fonts()
    except Exception as e:  # 書体が読み込めなくても、スライド送りは使えるようにする
        qgis.utils.iface.messageBar().pushMessage(
            "QGIS Slides", "書体を読み込めませんでした: %s" % e, Qgis.MessageLevel.Warning, 8
        )
    controller = SlideController(qgis.utils.iface)
    qgis.utils._qgis_slides = controller
    if start and controller.slides:
        controller.goto(0, animate=False)
        qgis.utils.iface.messageBar().pushMessage(
            "QGIS Slides",
            "地図をクリックしてから PageDown / PageUp でスライドを送れます。ツールバーの「発表モード」で全画面表示。",
            Qgis.MessageLevel.Info,
            8,
        )
    return controller


def uninstall():
    controller = getattr(qgis.utils, "_qgis_slides", None)
    qgis.utils._qgis_slides = None
    if controller is not None:
        try:
            controller.unload()
        except Exception:
            pass


# プロジェクトマクロ
def openProject():
    install()


def saveProject():
    # 保存したスライドと、地図帳（印刷レイアウト）のページをそろえる
    controller = getattr(qgis.utils, "_qgis_slides", None)
    if controller is not None:
        try:
            controller.sync_pages()
        except Exception:
            pass


def closeProject():
    uninstall()


if __name__ in ("__main__", "__console__"):  # Python コンソールから実行したとき
    install()
