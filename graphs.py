"""Reproduce the two SVG figures from exact integer sums."""

from html import escape
from experiment import ROOT, check

INK = '#132e42'
MUTED = '#496273'
TEAL = '#006e66'
GOLD = '#b84617'
PALE = '#b4c7cf'
GRID = '#dce4e5'
PAPER = '#fbfcfa'


class Figure:
    def __init__(self, title, caption, height):
        self.items = [
            f'<svg xmlns="http://www.w3.org/2000/svg" width="1120" height="{height}" viewBox="0 0 1120 {height}" role="img" aria-labelledby="title description">',
            f'<title id="title">{escape(title)}</title>',
            f'<desc id="description">{escape(caption)}</desc>',
            f'<rect width="1120" height="{height}" rx="16" fill="{PAPER}"/>',
            '<g font-family="DejaVu Sans, Arial, sans-serif">',
        ]
        self.text(42, 48, title, 26, INK, weight=700)
        self.text(42, 80, caption, 17, MUTED)

    def text(self, x, y, label, size=15, color=MUTED, anchor='start', weight=400):
        self.items.append(f'<text x="{x:.2f}" y="{y:.2f}" font-size="{size}" text-anchor="{anchor}" font-weight="{weight}" fill="{color}">{escape(str(label))}</text>')

    def line(self, x, y, x1, y1, color, width=1):
        self.items.append(f'<path d="M{x:.2f},{y:.2f} L{x1:.2f},{y1:.2f}" fill="none" stroke="{color}" stroke-width="{width}" stroke-linecap="round"/>')

    def mark(self, x, y, color, kind, r):
        if kind == 'circle':
            self.items.append(f'<circle cx="{x:.2f}" cy="{y:.2f}" r="{r}" fill="{color}" stroke="{PAPER}" stroke-width="1"/>')
        else:
            self.items.append(f'<path d="M{x:.2f},{y-r:.2f} l{r},{r} l-{r},{r} l-{r},-{r} Z" fill="{color}" stroke="{PAPER}" stroke-width="1"/>')

    def finish(self, filename):
        (ROOT / 'figures' / filename).write_text(
            '\n'.join(self.items + ['</g>', '</svg>', '']), encoding='utf-8')


def cell(f, x, y, w, h, color):
    f.items.append(f'<rect x="{x}" y="{y}" width="{w}" height="{h}" rx="5" fill="{color}"/>')


def gap_plot(gaps):
    f = Figure('Which exponent gaps survive the inequalities?',
               'Each cell represents one integer gap between c and ab. The earlier upper bound ends each row at b − 2.', 510)
    for x, color, label in [(54, '#d7e5ea', 'Lower half excluded'),
                            (338, TEAL, 'Even exponent excluded'),
                            (685, GOLD, 'Requires further analysis')]:
        cell(f, x, 107, 18, 18, color)
        f.text(x+28, 122, label, 16, INK)
    f.text(57, 162, 'b', 18, INK, 'middle', 700)
    for d in range(1, 31):
        f.text(78+d*33, 162, d, 14, MUTED, 'middle')
    for b in range(4, 33, 4):
        f.text(57, 155+37*b//4, b, 16, INK, 'middle', 600)
    colors = {'lower_half': '#d7e5ea', 'even_exponent': TEAL, 'survives_gap_test': GOLD}
    for b, d, category in gaps:
        x, y = 78+d*33, 149+37*b//4
        cell(f, x-14, y-14, 28, 28, colors[category])
        if b == 8 and d >= 5:
            f.text(x, y+5, d, 14, PAPER, 'middle', 700)
    f.text(215, 191, 'No possible gap', 16, TEAL, weight=600)
    f.text(345, 228, 'Both gaps are excluded by the separate calculation below.', 16, GOLD, weight=600)
    f.text(546, 490, 'Gap  δ = c − ab', 17, INK, 'middle', 600)
    f.finish('exponent-gaps.svg')


def residue_plot(data):
    f = Figure('All 15 candidates fail modulo 41',
               'The two sides of an equality must have the same remainder. Each row below has two distinct markers.', 718)
    f.mark(58, 117, TEAL, 'circle', 7)
    f.text(74, 123, 'Eighth power of the sum', 16, INK)
    f.mark(363, 117, GOLD, 'diamond', 8)
    f.text(379, 123, 'Sum of the c-th powers', 16, INK)
    for x, name in [(64, 'a'), (135, 'c'), (242, 'n')]:
        f.text(x, 164, name, 16, INK, 'end', 700)
    px = lambda z: 304 + z*18.6
    for z in range(0, 41, 5):
        f.text(px(z), 164, z, 15, MUTED, 'middle')
        f.line(px(z), 176, px(z), 658, GRID)
    for i, (a, q, c, n, left, right) in enumerate(data):
        y = 193+i*31+(15 if q == 2 else 0)
        if i == 6:
            f.line(44, y-24, 1063, y-24, PALE)
        for x, value in [(64, a), (135, c), (242, f'{n:,}')]:
            f.text(x, y+5, value, 16, INK, 'end')
        f.line(px(left), y, px(right), y, PALE, 3)
        f.mark(px(left), y, TEAL, 'circle', 7)
        f.mark(px(right), y, GOLD, 'diamond', 8.5)
    f.text(676, 692, 'Remainder on division by 41', 17, INK, 'middle', 600)
    f.finish('remainders.svg')


if __name__ == '__main__':
    gaps, residues = check()
    gap_plot(gaps)
    residue_plot(residues)
