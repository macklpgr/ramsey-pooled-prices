from pathlib import Path
import re
import sys
from reportlab.pdfgen.canvas import Canvas
from reportlab.lib.colors import HexColor as color

D = Path(__file__).parent
v2 = sys.argv[1:] == ["--v2"]
folder = D / "v2" if v2 else D
old = list(
    map(
        int,
        re.findall(
            r"\d+",
            (D / "upstream/Profile.lean").read_text().split(":= [")[1].split("]")[0],
        ),
    )
)
new = dict(
    tuple(map(int, line.split()))
    for line in (folder / "profile.txt").read_text().splitlines()
)
val = {0: (10100335854 - new[0]) / 10**9}
val.update({j: (v - new[j]) / 10**9 for j, v in enumerate(old, 4)})
c = Canvas(str(folder / "gain.pdf"), pagesize=(450, 144), invariant=1)
ink = color("#242424")
blue = color("#171717")
light = color("#e5e5e5")


def text(x, y, s, sz=9, bold=False, align="left", t=ink):
    c.setFont("Helvetica-Bold" if bold else "Helvetica", sz)
    c.setFillColor(t)
    {"left": c.drawString, "mid": c.drawCentredString, "right": c.drawRightString}[
        align
    ](x, y, s)


def X(j):
    return 25 + 2 * j


def Y(v):
    return 21 + 44 * v


text(2, 132, "DECREASE IN THE PROFILE", 9, True)
text(447, 132, "Thousandths of a natural log unit", 9, align="right")
for v in (0, 1, 2):
    c.setStrokeColor(color("#cccccc"))
    c.setLineWidth(0.45)
    c.line(X(0), Y(v), X(200), Y(v))
    text(16, Y(v) - 3, str(v), align="right")
for j in (0, 40, 80, 120, 160, 200):
    text(X(j), 5, format(j / 400, ".1f"), align="mid")
p = c.beginPath()
p.moveTo(X(0), Y(0))
for j, v in val.items():
    p.lineTo(X(j), Y(v))
c.setStrokeColor(blue)
c.setLineWidth(1.2)
c.setLineJoin(1)
p.lineTo(X(200), Y(0))
p.close()
c.setFillColor(light)
c.drawPath(p, fill=1, stroke=0)
p = c.beginPath()
p.moveTo(X(0), Y(val[0]))
for j, v in val.items():
    p.lineTo(X(j), Y(v))
c.drawPath(p)
peak = max(val, key=val.get)
for j, dx, dy, s in [(peak, 16, 9, f"{val[peak]:.3f} at {peak/400:g}"), (200, -12, 49, f"{val[200]:.3f} at 0.5")]:
    x = X(j)
    y = Y(val[j])
    c.setFillColor(blue)
    c.circle(x, y, 2, stroke=0, fill=1)
    c.setLineWidth(0.5)
    c.line(x, y, x + dx * 0.75, y + dy)
    text(x + dx, y + dy - 3, s, 9, True, "right" if dx < 0 else "left", blue)
c.save()
