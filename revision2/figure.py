"""Improvement over the profile of the first release on the fine grid."""

from pathlib import Path
from reportlab.pdfgen.canvas import Canvas
from reportlab.lib.colors import HexColor

folder = Path(__file__).resolve().parent


def rows(name):
    return dict(
        tuple(map(int, s.split())) for s in (folder / name).read_text().splitlines()
    )


def interpolate(d, i):
    j, r = divmod(i, 8)
    return 8 * d[j] if not r else (8 - r) * d[j] + r * d[j + 1]


old = rows("../v2/profile.txt")
coarse = rows("profile.txt")
fine = {i: 8 * f for i, f in rows("fine8.txt").items()}
fine.update({i: interpolate(coarse, i) for i in range(569, 1599)})
fine[1600] = 8 * 547200000000
fine[1599] = (fine[1598] + fine[1600]) // 2
val = {0: (old[0] - coarse[0]) / 1e9}
val.update({i: (interpolate(old, i) - v) / 8e9 for i, v in sorted(fine.items())})
c = Canvas(str(folder / "gain.pdf"), pagesize=(450, 148), invariant=1)
c.setTitle(
    "Decrease from the first profile · Pooling prices in the diagonal Ramsey descent"
)
c.setAuthor("Mack Grenfell")


def x(i):
    return 26 + i / 4


def y(v):
    return 19 + 92 * v


def label(a, b, s, align=0, bold=False):
    c.setFillGray(0.12)
    c.setFont("Helvetica-Bold" if bold else "Helvetica", 9)
    (c.drawString, c.drawCentredString, c.drawRightString)[align](a, b, s)


label(2, 137, "DECREASE FROM VERSION 1", bold=True)
label(448, 137, "Thousandths of a natural log unit", 2)
for i in (0, 320, 640, 960, 1280, 1600):
    label(x(i), 4, f"{i/3200:.1f}", 1)
for v in (0, 0.25, 0.5, 0.75, 1):
    c.setStrokeGray(0.78)
    c.setLineWidth(0.45)
    c.line(x(0), y(v), x(1600), y(v))
    label(20, y(v) - 3, f"{v:g}", 2)
for fill in (True, False):
    p = c.beginPath()
    p.moveTo(x(0), y(0))
    for i, v in val.items():
        p.lineTo(x(i), y(v))
    if fill:
        p.lineTo(x(1600), y(0))
        p.close()
    c.setStrokeGray(0.1)
    c.setFillGray(0.905)
    c.setLineJoin(1)
    c.setLineWidth(1.15)
    c.drawPath(p, stroke=int(not fill), fill=int(fill))
for i, dx, dy in [(max(val, key=val.get), 15, 14), (1600, -17, 32)]:
    a, b = x(i), y(val[i])
    c.setFillGray(0.08)
    c.circle(a, b, 2, stroke=0, fill=1)
    c.setLineWidth(0.55)
    c.line(a, b, a + dx * 0.8, b + dy)
    label(a + dx, b + dy - 3, f"{val[i]:.3f} at {i/3200:g}", 2 if dx < 0 else 0, True)
    print(i, val[i])
c.save()
