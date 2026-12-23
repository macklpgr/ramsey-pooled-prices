"""Decrease of the profile from version 3, read from the two Lean files."""

import re
from pathlib import Path

from reportlab.pdfgen.canvas import Canvas

here = Path(__file__).resolve().parent


def ordinates(folder):
    text = (here / folder / "Heat/Profile.lean").read_text()
    body = text.split("def ordinates : List ℕ :=")[1].split("]")[0]
    return dict(zip(range(32, 1601), map(int, re.findall(r"\d+", body))))


old, new = ordinates("../revision3"), ordinates(".")
gain = {i: (old[i] - new[i]) / 8e9 for i in new}
assert gain[32] == 0 and all(gain[i] > 0 for i in gain if i > 32)

W, H = 450, 158
c = Canvas(str(here / "gain.pdf"), pagesize=(W, H), invariant=1)
c.setTitle("Decrease from version 3 · Pooling prices in the diagonal Ramsey descent")
c.setAuthor("Mack Grenfell")


def x(i):
    return 24 + (i - 32) * 0.2655


def y(v):
    return 22 + 11.2 * v


def label(a, b, s, align=0, bold=False):
    c.setFillGray(0.12)
    c.setFont("Helvetica-Bold" if bold else "Helvetica", 9)
    (c.drawString, c.drawCentredString, c.drawRightString)[align](a, b, s)


label(2, H - 11, "DECREASE FROM VERSION 3", bold=True)
for i in (32, 320, 640, 960, 1280, 1600):
    label(x(i), 5, f"{i/3200:g}", 1)
for v in (0, 2, 4, 6, 8):
    c.setStrokeGray(0.8)
    c.setLineWidth(0.45)
    c.line(x(32), y(v), x(1600), y(v))
    label(17, y(v) - 3, f"{v}", 2)
for fill in (True, False):
    p = c.beginPath()
    p.moveTo(x(32), y(0))
    for i, v in gain.items():
        p.lineTo(x(i), y(v))
    if fill:
        p.lineTo(x(1600), y(0))
        p.close()
    c.setStrokeGray(0.1)
    c.setFillGray(0.905)
    c.setLineJoin(1)
    c.setLineWidth(1.1)
    c.drawPath(p, stroke=int(not fill), fill=int(fill))
peak = max(gain, key=gain.get)
second = max(range(1100, 1500), key=gain.get)
for i, dx, dy, side in [(peak, 16, 0, 0), (second, 0, 15, 1), (1600, -10, 25, 2)]:
    a, b = x(i), y(gain[i])
    c.setFillGray(0.08)
    c.circle(a, b, 2, stroke=0, fill=1)
    c.setLineWidth(0.5)
    c.line(a, b, a + dx * 0.8, b + dy * 0.8)
    label(a + dx, b + dy - (3 if not dy else 0), f"{gain[i]:.3f} at {i/3200:.4g}", side, True)
    print(i, i / 3200, gain[i])
c.save()
