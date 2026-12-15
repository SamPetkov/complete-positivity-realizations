"""Run python make_motion.py with Pillow installed. Compare pairs across a time lag."""
from math import cos, exp, pi, sqrt
from functools import lru_cache
from pathlib import Path

from PIL import Image, ImageDraw, ImageFont

SIZE = (840, 420)
S = 2
NAVY, TEXT, MUTED = "#0B192B", "#F8F3E7", "#A9BDCF"
TEAL, GOLD, CORAL = "#48DACA", "#FFC85C", "#FF8176"
GRID, PANEL = "#304760", "#162C44"


@lru_cache(None)
def font(size, bold=False):
    for name in (("segoeuib.ttf", "DejaVuSans-Bold.ttf") if bold else
                 ("segoeui.ttf", "DejaVuSans.ttf")):
        try:
            return ImageFont.truetype(name, S * size)
        except OSError:
            pass
    return ImageFont.load_default(size=S * size)


def point(x, y):
    return round(S * x), round(S * y)


def label(d, xy, text, size=17, color=TEXT, anchor="lm", bold=False):
    d.text(point(*xy), text, font=font(size, bold), fill=color, anchor=anchor)


def line(d, xy, color=GRID, width=1):
    d.line([point(*p) for p in xy], fill=color, width=round(width * S), joint="curve")


def disk(d, xy, radius, color, outline=None, width=1):
    x, y = xy
    d.ellipse([point(x - radius, y - radius), point(x + radius, y + radius)],
              fill=color, outline=outline, width=round(S * width))


def canvas():
    im = Image.new("RGB", point(*SIZE), NAVY)
    d = ImageDraw.Draw(im)
    line(d, [(32, 68), (808, 68)])
    return im, d


# A fixed palette keeps stationary artwork stable across frames.
@lru_cache(None)
def palette():
    colors = []
    for fg in (TEXT, MUTED, TEAL, GOLD, CORAL, GRID, PANEL):
        for bg in (NAVY, PANEL):
            front, back = bytes.fromhex(fg[1:]), bytes.fromhex(bg[1:])
            for k in range(17):
                colors.extend(round((a * k + b * (16 - k)) / 16)
                              for a, b in zip(front, back))
    p = Image.new("P", (1, 1))
    p.putpalette(colors)
    return p


def indexed(im):
    return im.resize(SIZE, Image.Resampling.LANCZOS).quantize(
        palette=palette(), dither=Image.Dither.NONE)


def save(frames, duration):
    frames[0].save(Path(__file__).with_name("motion.gif"), save_all=True,
                   append_images=frames[1:], duration=duration, loop=0,
                   optimize=True, disposal=1)


# Ten-state example from Appendix C of Samuil Petkov's Hexagon 2611.00658v1.
# Core states are 0,...,4. The probe labels b1,...,b5 are shortened to B,...,F.
OMEGA = [w / 28 for w in (5, 8, 5, 5, 5)]
MASS = [w / 2 for w in OMEGA] + [0.1] * 5
N = len(MASS)


def generator():
    xy = [(1, 0), (0, 1), (-1, 0), (-3/5, -4/5), (3/5, -4/5)]
    flows = {(0, 1): 11/126, (0, 3): 5/126, (0, 4): 5/72,
             (1, 3): 25/63, (1, 4): 25/63, (2, 1): 11/126,
             (2, 3): 5/72, (2, 4): 5/126, (3, 1): 13/42,
             (3, 2): 11/56, (4, 0): 11/56, (4, 1): 13/42}
    q = [[0.] * N for _ in range(N)]
    for i, (x, y) in enumerate(xy):
        for j in range(5):
            if i != j:
                q[i][j] = flows.get((i, j), 0) / OMEGA[i] + OMEGA[j] / 10
        probes = [2*(1-x-y), 2*(1+x-y), 2+2*x+y, 8/5+2*y, 2-2*x+y]
        for j, rate in enumerate(probes, 5):
            q[i][j] = rate
            q[j][i] = 5 * rate * OMEGA[i]
    for i in range(N):
        q[i][i] = -sum(q[i])
    assert max(abs(sum(MASS[i]*q[i][j] for i in range(N))) for j in range(N)) < 1e-14
    assert abs(MASS[0]*q[0][1] - MASS[1]*q[1][0] - 11/252) < 1e-14
    return q


Q = generator()
RATE = max(-Q[i][i] for i in range(N))


def powers():
    # Uniformization for exp(tQ) with transition matrix I + Q / RATE.
    step = [[(i == j) + Q[i][j] / RATE for j in range(N)] for i in range(N)]
    cols = list(zip(*step))
    power = [[float(i == j) for j in range(N)] for i in range(N)]
    for _ in range(64):
        yield power
        power = [[sum(a*b for a, b in zip(row, col)) for col in cols] for row in power]


POWERS = list(powers())


def joint(t):
    weights = [exp(-RATE*t)]
    for k in range(1, len(POWERS)):
        weights.append(weights[-1] * RATE*t / k)
    assert abs(sum(weights) - 1) < 1e-14
    raw = [[MASS[i] * sum(w * p[i][j] for w, p in zip(weights, POWERS))
            for j in range(N)] for i in range(N)]
    groups = [range(5)] + [[i] for i in range(5, 10)]
    labels = [[sum(raw[i][j] for i in a for j in b) for b in groups] for a in groups]
    assert disparity(labels) < 1e-14 < disparity(raw)
    return raw, labels


def disparity(matrix):
    return max(abs(value - matrix[j][i]) for i, row in enumerate(matrix)
               for j, value in enumerate(row))


def grid(d, matrix, names, center, core, title):
    step = 240 / len(matrix)
    left = center - 120
    top = 131
    label(d, (center, 91), title, 20, TEXT, "mm", True)
    for i, name in enumerate(names):
        color = GOLD if i < core else MUTED
        label(d, (left + step * (i + .5), top - 15), name, 16, color, "mm", True)
        label(d, (left - 15, top + step * (i + .5)), name, 16, color, "mm", True)
    for i, row in enumerate(matrix):
        for j, p in enumerate(row):
            x = left + j * step
            y = top + i * step
            fill = NAVY if i == j else PANEL
            d.rectangle([point(x+1, y+1), point(x+step-1, y+step-1)], fill=fill)
            if i != j:
                ink = CORAL if p > matrix[j][i] + 1e-12 else TEAL
                radius = 73 * sqrt(p)
                assert radius < step / 2
                disk(d, (x + step/2, y + step/2), radius, ink)
    gap = disparity(matrix)
    label(d, (center, 393), f"Largest gap   {gap:.5f}", 17,
          TEAL if gap < 1e-12 else CORAL, "mm", True)


def draw(frame):
    t = .003 + .16 * (1 - cos(frame * 2 * pi / 84))
    raw, observed = joint(t)
    im, d = canvas()
    label(d, (32, 34), "Pairs seen in reverse", 26, bold=True)
    label(d, (807, 35), f"Time lag   {t:.3f}", 20, GOLD, "rm", True)
    grid(d, raw, "01234BCDEF", 182, 5, "10 states")
    grid(d, observed, "ABCDEF", 670, 1, "6 labels")
    label(d, (420, 116), "Merge 0 to 4", 18, GOLD, "mm", True)
    label(d, (420, 141), "into A", 18, GOLD, "mm", True)
    line(d, [(351, 165), (489, 165)], GOLD, 2)
    line(d, [(478, 156), (489, 165), (478, 174)], GOLD, 2)
    label(d, (420, 208), "Read row first,", 17, TEXT, "mm")
    label(d, (420, 232), "column second", 17, TEXT, "mm")
    label(d, (420, 274), "Area shows", 17, TEAL, "mm", True)
    label(d, (420, 298), "pair probability", 17, TEAL, "mm", True)
    label(d, (420, 338), "Coral is likelier", 17, CORAL, "mm", True)
    label(d, (420, 362), "than its reverse", 17, CORAL, "mm", True)
    return indexed(im)


if __name__ == "__main__":
    save([draw(i) for i in range(84)], 85)
