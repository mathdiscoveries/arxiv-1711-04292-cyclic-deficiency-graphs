#!/usr/bin/env python3
"""Wide page-one graphic, drawn at print scale (6.51 in x 1.65 in).

Left: the graph G_2, a complete ternary tree of height two with an apex
joined to its nine leaves.  Middle: the leaf colours on the colour cycle and
an arc K_i holding (D - 1)/2 of them, the cut used in the proof.  Right:
normalized cyclic deficiency def_c(G_h)/(h 3^h) — lower bound, overlapping-
range upper bound U_h (both converging to 1/2), and midpoint-shift upper
bound (approaching 2/3).  Every number is computed from closed forms.
Writes hero.png and hero.out.
"""
# Standard Library
import math
import pathlib

# Third Party
import matplotlib

matplotlib.use('Agg')
import matplotlib.pyplot as plt  # noqa: E402
from matplotlib.patches import Wedge  # noqa: E402

HERE = pathlib.Path(__file__).resolve().parent
W, H = 6.51, 1.65
NAVY, TEAL, GOLD, INK, MUTED = '#1B4F72', '#2A7B88', '#D49B1A', '#1A1A1A', '#4A5568'
TINT = '#EDF3F7'
FS = 8.0


def bound(h):
    return -(-((h - 5) * 3**h + 5) // 2)


def mid_bound(h):
    if h <= 1:
        return 0
    return ((4 * h - 7) * 3**(h - 1) + 5) // 2


def overlap_bound(h):
    if h <= 1:
        return 0
    return ((36 * h - 73) * 3**h + 144 - 63 * ((-1)**h)) // 72


def draw_graph(ax):
    """G_2 with the root on top and the apex at the bottom."""
    h = 2
    a, n = (3**h - 1) // 2, (3**(h + 1) - 1) // 2
    pos = {}
    for lev in range(h + 1):
        first = (3**lev - 1) // 2
        width = 3**lev
        for k in range(width):
            pos[first + k] = ((k + 0.5) / width, 1.0 - 0.33 * lev)
    pos[n] = (0.5, -0.10)
    for v in range(a):
        for j in (1, 2, 3):
            x0, y0 = pos[v]
            x1, y1 = pos[3 * v + j]
            ax.plot([x0, x1], [y0, y1], color=NAVY, lw=0.9, zorder=1)
    for w in range(a, n):
        x0, y0 = pos[w]
        x1, y1 = pos[n]
        ax.plot([x0, x1], [y0, y1], color=GOLD, lw=0.8, zorder=1)
    for v, (x, y) in pos.items():
        fill = GOLD if v == n else (NAVY if v < a else 'white')
        ax.scatter([x], [y], s=22, color=fill, edgecolor=NAVY, lw=0.8,
                   zorder=2)
    ax.text(0.5, 1.13, r'$G_2$: ternary tree + apex', ha='center',
            va='bottom', fontsize=FS, color=INK)
    ax.text(0.62, -0.10, r'apex, degree $3^2$', ha='left', va='center',
            fontsize=FS - 0.4, color=MUTED)
    ax.set_xlim(-0.02, 1.02)
    ax.set_ylim(-0.22, 1.30)
    ax.set_axis_off()


def draw_cycle(ax):
    """Nine leaf colours on Z_t; the arc K_i holds four of them."""
    D = 9
    a = (D - 1) // 2
    ang = [90 - 360 * k / D for k in range(D)]
    lo, hi = ang[a] - 360 / (2 * D), ang[0] - 360 / (2 * D)
    ax.add_patch(Wedge((0, 0), 1.0, lo, hi, width=0.22, color=TINT,
                       ec=NAVY, lw=0.6))
    circ = plt.Circle((0, 0), 0.89, fill=False, color=MUTED, lw=0.6)
    ax.add_patch(circ)
    for k, th in enumerate(ang):
        x, y = 0.89 * math.cos(math.radians(th)), 0.89 * math.sin(
            math.radians(th))
        inside = 1 <= k <= a
        ax.scatter([x], [y], s=20, color=NAVY if inside else 'white',
                   edgecolor=NAVY, lw=0.8, zorder=3)
    for k, lab in ((0, r'$c_i$'), (a, r'$c_{i+a}$')):
        th = math.radians(ang[k])
        ax.text(1.28 * math.cos(th), 1.22 * math.sin(th), lab, ha='center',
                va='center', fontsize=FS, color=INK)
    ax.text(0, 0.05, r'arc $K_i$', ha='center', va='center',
            fontsize=FS, color=NAVY)
    ax.text(0, -0.24, r'holds $a$ of', ha='center', va='center',
            fontsize=FS, color=MUTED)
    ax.text(0, -0.50, r'$D$ colours', ha='center', va='center',
            fontsize=FS, color=MUTED)
    ax.set_xlim(-1.45, 1.45)
    ax.set_ylim(-1.30, 1.30)
    ax.set_aspect('equal')
    ax.set_axis_off()


def draw_limit(ax):
    hs = list(range(5, 31))
    r_lo = [bound(h) / (h * 3**h) for h in hs]
    r_ov = [overlap_bound(h) / (h * 3**h) for h in hs]
    r_mid = [mid_bound(h) / (h * 3**h) for h in hs]
    ax.fill_between(hs, r_lo, r_ov, color=TINT, alpha=0.9, zorder=1)
    ax.plot(hs, r_mid, color=MUTED, lw=0.85, ls=':', zorder=2)
    ax.plot(hs, r_ov, color=TEAL, lw=1.1, ls='-', zorder=3)
    ax.plot(hs, r_lo, color=NAVY, lw=1.1, ls='-', zorder=3)
    ax.axhline(0.5, xmin=0.0, xmax=(30.0 - 4.0) / (35.5 - 4.0), color=GOLD, lw=0.9, ls='--', zorder=2)
    ax.scatter([5], [overlap_bound(5) / (5 * 3**5)], s=20, color=TEAL,
               edgecolor=NAVY, lw=0.5, zorder=4)
    ax.scatter([8], [bound(8) / (8 * 3**8)], s=20, color=GOLD,
               edgecolor=NAVY, lw=0.5, zorder=4)
    ax.text(30.6, r_mid[-1], r'$\to 2/3$', fontsize=FS - 1.4, color=MUTED,
            va='center', ha='left')
    ax.text(30.8, 0.50, r'$1/2$', fontsize=FS - 1.0, color='#9A6B00',
            fontweight='bold', va='center', ha='left')
    ax.text(14.5, 0.625, 'midpoint', fontsize=FS - 1.4, color=MUTED, ha='center')
    ax.text(14.2, 0.464, 'overlap', fontsize=FS - 1.4, color=TEAL, ha='center', va='center')
    ax.text(20.0, 0.255, 'lower', fontsize=FS - 1.4, color=NAVY, ha='center')
    ax.annotate(r'$U_5=364$', xy=(5.0, r_ov[0]), xytext=(8.2, 0.340),
                va='center', fontsize=FS - 1.6, color=TEAL,
                arrowprops=dict(arrowstyle='-', color=TEAL, lw=0.5))
    ax.annotate(r'$h=8$', xy=(8, r_lo[3]), xytext=(10.2, 0.085),
                fontsize=FS - 1.5, color=INK,
                arrowprops=dict(arrowstyle='-', color=MUTED, lw=0.5))
    ax.set_xlim(4.0, 35.5)
    ax.set_ylim(-0.02, 0.70)
    ax.set_xticks([5, 10, 20, 30])
    ax.set_yticks([0.0, 0.25, 0.50])
    ax.set_yticklabels(['0', '0.25', '0.5'])
    ax.tick_params(labelsize=FS - 0.5, length=2, pad=1)
    ax.set_xlabel('height $h$', fontsize=FS - 0.2, labelpad=0)
    ax.set_title(r'$\mathrm{def}_c(G_h)\,/\,(h\,3^h) \to 1/2$',
                 fontsize=FS, pad=3)
    for s in ('top', 'right'):
        ax.spines[s].set_visible(False)
    return hs, r_lo, r_ov, r_mid


def main():
    plt.rcParams['font.family'] = 'DejaVu Sans'
    plt.rcParams['mathtext.fontset'] = 'dejavusans'
    fig = plt.figure(figsize=(W, H), dpi=300)
    draw_graph(fig.add_axes([0.005, 0.04, 0.29, 0.90]))
    draw_cycle(fig.add_axes([0.320, 0.02, 0.26, 0.96]))
    hs, r_lo, r_ov, r_mid = draw_limit(fig.add_axes([0.655, 0.25, 0.325, 0.58]))
    fig.savefig(HERE / 'hero.png', dpi=300)
    plt.close(fig)
    receipt = [
        'hero.png %.3f in x %.3f in at 300 DPI (aspect %.3f)' % (W, H, W / H),
        'minimum label size %.1f pt at print scale' % (FS - 1.6),
        'h=5: lower=%.4f, overlap=%.4f, mid=%.4f' % (r_lo[0], r_ov[0], r_mid[0]),
        'h=8: lower=%.4f, overlap=%.4f, mid=%.4f' % (r_lo[3], r_ov[3], r_mid[3]),
        'h=30: lower=%.4f, overlap=%.4f, mid=%.4f' % (r_lo[-1], r_ov[-1], r_mid[-1]),
    ]
    (HERE / 'hero.out').write_text('\n'.join(receipt) + '\n')
    print('\n'.join(receipt))


if __name__ == '__main__':
    main()
