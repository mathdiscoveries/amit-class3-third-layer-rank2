"""Draw the hero banner and the case-tree figure (static PNG files)."""

# Standard Library
from itertools import product
from pathlib import Path

# Third Party
import matplotlib
matplotlib.use('Agg')
import matplotlib.pyplot as plt
from matplotlib.patches import FancyArrowPatch, FancyBboxPatch, Rectangle

OUT = Path(__file__).parent
INK, BLUE, AMBER = '#102d48', '#2a6fb0', '#c77700'
PALE, PALE_AMBER, GRID = '#e4eef6', '#fdf0dc', '#bed2dc'


def canvas(width, height):
    fig = plt.figure(figsize=(width, height))
    ax = fig.add_axes([0, 0, 1, 1], xlim=(0, width), ylim=(0, height))
    ax.axis('off')
    return ax


def label(ax, x, y, text, color=INK, size=10, bold=False, align='center'):
    ax.text(x, y, text, ha=align, va='center', color=color, fontsize=size,
            fontweight='bold' if bold else 'normal')


def arrow(ax, start, end, color=GRID, lw=1.2):
    ax.add_patch(FancyArrowPatch(start, end, arrowstyle='-|>', color=color,
                                 mutation_scale=9, lw=lw, shrinkA=0,
                                 shrinkB=0))


def box(ax, x, y, w, h, lines, fc, ec, size=9):
    ax.add_patch(FancyBboxPatch((x, y), w, h, fc=fc, ec=ec, lw=1.1,
                                boxstyle='round,pad=0,rounding_size=.06'))
    step = h / (len(lines) + .35)
    for i, line in enumerate(lines):
        label(ax, x + w / 2, y + h - step * (i + .68), line, size=size,
              bold=i == 0)


def save(ax, name):
    ax.figure.savefig(OUT / name, dpi=300, facecolor='white')
    plt.close(ax.figure)


def dihedral_mul(a, b):
    return ((a[0] + (-b[0] if a[1] else b[0])) % 8, a[1] ^ b[1])


def hero():
    ax = canvas(10.5, 2.75)
    # Panel 1: the three layers.
    label(ax, 1.7, 2.53, 'Three commutator layers', size=11.5, bold=True)
    layers = [(1.72, 2.5, r'$V=G/[G,G]$', 'white', GRID),
              (1.06, 1.9, r'$W=[G,G]/D$', PALE, BLUE),
              (.40, 1.3, r'$D=[[G,G],G]$', BLUE, BLUE)]
    for y, w, text, fc, ec in layers:
        ax.add_patch(Rectangle((1.7 - w / 2, y), w, .52, fc=fc, ec=ec,
                               lw=1.2))
        label(ax, 1.7, y + .26, text, 'white' if fc == BLUE else INK, 11)
    label(ax, 1.7, .18, r'$D$ cyclic or $C_p\times C_p$', size=10.5)
    # Panel 2: the commutation table of D_16.
    label(ax, 5.2, 2.53, r'Solutions of $[x,y]=1$ in $D_{16}$', size=11.5,
          bold=True)
    group = [(i, 0) for i in range(8)] + [(i, 1) for i in range(8)]
    side, x0, y0 = .125, 4.2, .36
    for (i, a), (j, b) in product(enumerate(group), repeat=2):
        commute = dihedral_mul(a, b) == dihedral_mul(b, a)
        ax.add_patch(Rectangle((x0 + j * side, y0 + (15 - i) * side),
                               side * .86, side * .86, lw=0,
                               fc=BLUE if commute else PALE))
    label(ax, 5.2, .18, 'filled cell: a commuting pair', size=10.5)
    # Panel 3: the bound for that word.
    label(ax, 8.72, 2.53, 'The bound for this word', size=11.5, bold=True)
    scale = 2.1 / 112
    for y, value, name, color in [
            (1.62, 112, r'$N_w(1)$', BLUE),
            (.98, 16, r'$|G|^{k-1}$', INK)]:
        ax.add_patch(Rectangle((7.75, y), value * scale, .3, fc=color,
                               lw=0))
        label(ax, 7.68, y + .15, name, size=11, align='right')
        label(ax, 7.82 + value * scale, y + .15, str(value), size=11,
              bold=True, align='left')
    label(ax, 8.72, .5, r'Proved here: $N_w(1)\geq|G|^{k-1}$', size=10.5)
    label(ax, 8.72, .18, r'for every word $w$ and every $k\geq1$', size=10.5)
    for x in (3.45, 6.75):
        ax.plot([x, x], [.2, 2.55], color=GRID, lw=1)
    save(ax, 'hero.png')


def architecture():
    ax = canvas(10, 4.0)
    box(ax, .1, 1.62, 1.75, .85,
        ['Normal form', 'one power, pairs', 'and triples'], 'white', INK)
    box(ax, 2.25, 2.62, 1.45, .7, [r'$D$ cyclic', 'Table 1'], 'white', INK)
    box(ax, 2.25, .75, 1.45, .7, [r'$D=C_p\times C_p$', 'Table 2'], 'white',
        INK)
    arrow(ax, (1.85, 2.2), (2.25, 2.95), INK)
    arrow(ax, (1.85, 1.9), (2.25, 1.12), INK)
    rows = [
        (3.27, ['Counting zeros of split cubics',
                'absorbable pairs, unit pairs, cyclic action'], BLUE),
        (2.57, ['Row sweeps and powered shears',
                'nine remaining rows of Table 1'], AMBER),
        (1.68, ['Positive characters, compensation',
                'one central step, unit pairs, unit row'], BLUE),
        (.98, ['Uniform cubic count',
               r'large torsion, $m+s\geq10$'], BLUE),
        (.28, ['Small absorbable and small dimensions',
               'weighted averages, exact counts'], AMBER),
    ]
    for y, lines, color in rows:
        fc = PALE if color == BLUE else PALE_AMBER
        box(ax, 4.15, y, 3.0, .58, lines, fc, color, 8.6)
        start = (3.7, 2.97) if y > 2 else (3.7, 1.1)
        arrow(ax, start, (4.15, y + .29), INK, .9)
    # Dimension grid.
    x0, y0, dx, dy = 8.0, .82, .33, .42
    label(ax, 8.72, 3.72, 'Pairs $(t,s)$ with $t\\geq3$', size=10, bold=True)
    label(ax, 8.72, 3.47, 'left after the other rows', size=9)
    left = {(3, 3), (3, 4), (3, 5), (3, 6), (4, 4), (4, 5), (5, 4)}
    for t, s in product(range(3, 7), range(3, 8)):
        ok = (t, s) in left
        ax.add_patch(Rectangle((x0 + (t - 3) * dx * 1.2, y0 + (s - 3) * dy),
                               .34, .34,
                               fc=PALE_AMBER if ok else 'white',
                               ec=AMBER if ok else GRID, lw=1.1))
        if (t, s) == (4, 5):
            label(ax, x0 + dx * 1.2 + .17, y0 + 2 * dy + .16, '2', BLUE, 10,
                  True)
    for t in range(3, 7):
        label(ax, x0 + (t - 3) * dx * 1.2 + .17, y0 - .15, str(t), size=9)
    for s in range(3, 8):
        label(ax, x0 - .15, y0 + (s - 3) * dy + .17, str(s), size=9)
    label(ax, 8.77, y0 - .36, r'$t=\dim p^rW/p^{r+1}W$', size=9)
    ax.text(x0 - .38, y0 + 2 * dy + .17, r'$s=\dim p^rV/p^{r+1}V$',
            rotation=90, ha='center', va='center', color=INK, fontsize=9)
    label(ax, 8.77, y0 - .6, r'"2": average written for $p=2$', size=8.6)
    ax.add_patch(Rectangle((.15, .62), .18, .18, fc=PALE, ec=BLUE, lw=1.1))
    label(ax, .42, .71, 'written in full', size=9, align='left')
    ax.add_patch(Rectangle((.15, .3), .18, .18, fc=PALE_AMBER, ec=AMBER,
                           lw=1.1))
    label(ax, .42, .39, 'roadmap to Lean', size=9, align='left')
    save(ax, 'discovery_architecture.png')


if __name__ == '__main__':
    hero()
    architecture()
