"""Improvement over the profile of the second release on the fine grid."""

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


old = rows("../revision2/profile.txt")
coarse = rows("profile.txt")
fine = {i: 8 * f for i, f in rows("fine8.txt").items()}
fine.update({i: interpolate(coarse, i) for i in range(569, 1596)})
fine[1600] = 8 * 546373000000
for i in range(1596,1600):
    fine[i] = ((1600-i)*fine[1595]+(i-1595)*fine[1600])//5
prev = {i: 8 * f for i, f in rows("../revision2/fine8.txt").items()}
prev.update({i: interpolate(old, i) for i in range(569, 1599)})
prev[1600] = 8*547200000000
prev[1599] = (prev[1598]+prev[1600])//2
val = {0: (old[0] - coarse[0]) / 1e9}
val.update({i: (prev[i] - v) / 8e9 for i, v in sorted(fine.items())})
print(min(val.values()), max(val.values()),max(val,key=val.get))
c = Canvas(str(folder / "gain.pdf"), pagesize=(450, 148), invariant=1)
c.setTitle(
    "Decrease from the second profile · Pooling prices in the diagonal Ramsey descent"
)
c.setAuthor("Mack Grenfell")


def x(i):
    return 27 + (i - 560)*0.383


def y(v):
    return 33 + 105 * v


def label(a, b, s, align=0, bold=False):
    c.setFillGray(0.12)
    c.setFont("Helvetica-Bold" if bold else "Helvetica", 9)
    (c.drawString, c.drawCentredString, c.drawRightString)[align](a, b, s)


label(2, 137, "DECREASE FROM VERSION 2", bold=True)

for i in (640, 800, 960, 1120, 1280, 1440, 1600):
    label(x(i), 4, f"{i/3200:.2f}", 1)
for v in (0, 0.2, 0.4, 0.6, 0.8):
    c.setStrokeGray(0.78)
    c.setLineWidth(0.45)
    c.line(x(560), y(v), x(1600), y(v))
    label(20, y(v) - 3, f"{v:g}", 2)
for fill in (True, False):
    p = c.beginPath()
    p.moveTo(x(560), y(0))
    for i, v in val.items():
        if i<560: continue
        p.lineTo(x(i), y(v))
    if fill:
        p.lineTo(x(1600), y(0))
        p.close()
    c.setStrokeGray(0.1)
    c.setFillGray(0.905)
    c.setLineJoin(1)
    c.setLineWidth(1.15)
    c.drawPath(p, stroke=int(not fill), fill=int(fill))
for i, dx, dy in [(max(range(720,960), key=val.get), 15, 18), (1600, -24, -17)]:
    a, b = x(i), y(val[i])
    c.setFillGray(0.08)
    c.circle(a, b, 2, stroke=0, fill=1)
    c.setLineWidth(0.55)
    c.line(a, b, a + dx * 0.8, b + dy)
    label(a + dx, b + dy - 3, f"{val[i]:.3f} at {i/3200:g}", 2 if dx < 0 else 0, True)
    print(i, val[i])
c.save()
