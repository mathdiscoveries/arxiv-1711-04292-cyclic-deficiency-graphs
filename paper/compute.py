"""Hermetic exact computations for the cyclic deficiency counterexample.

Every computed number in the manuscript is produced here.  The script reads
no manuscript file.  It rebuilds the graphs G_h, recomputes the orders and
the bound of the main theorem, checks the arc form of the deficiency modulo
t, proves the signed ternary claim of Step 4 modulo 3^h for small h, and
replays Steps 1-5 of the proof on explicit proper colourings of small G_h:
the cuts K_i, the sets S_i, the functions g and kappa, the charges delta,
the charge identity and every link of the double count.  Its only input is
the trust ledger, from which it reads the claim counts quoted in the
abstract.

Not replayed here: the theorem for every colouring and every h (that is the
written proof and the Lean library), colourings of G_h with h > H_RAND, and
the Lean results themselves.
"""

# Standard Library
import contextlib
import io
import itertools
import json
import random
from pathlib import Path

# First Party
from ouropen_emit import Emitter

HERE = Path(__file__).resolve().parent
SEED = 1711
H_GRAPH = 8  # input_param: graphs G_h are built and audited for h <= H_GRAPH
H_SCAN = 60  # input_param: the closed-form bound is scanned for h <= H_SCAN
H_RAND = 4  # input_param: random colourings are drawn on G_h for h <= H_RAND
TRIALS = 150  # input_param: random colourings per height
H_TERN = 8  # input_param: Step 4 is solved modulo 3^h for h <= H_TERN
T_ARC = 8  # input_param: the arc form is checked for every A in {1..t}, t <= T_ARC
H_BRUTE = 3  # input_param: M(T) is brute-forced over all paths for h <= H_BRUTE
H_MID = 9  # input_param: midpoint-shift colouring audited for h <= H_MID
H_OVERLAP = 11  # input_param: overlapping-range colouring audited for h <= H_OVERLAP


def overlap_radius(k):
    """Radius r_k of the overlapping-range colouring (k >= 1)."""
    if k <= 2:
        return 1
    r = 1
    for j in range(3, k + 1):
        r = 3**(j - 1) + 1 - r
    return r


def overlap_upper_bound(h):
    """Exact deficiency U_h of the overlapping-range colouring of G_h."""
    if h <= 1:
        return 0
    num = (36 * h - 73) * 3**h + 144 - 63 * ((-1)**h)
    assert num % 72 == 0
    return num // 72


def upper_bound(h):
    """Exact deficiency of the midpoint-shift colouring of G_h."""
    if h <= 1:
        return 0
    return ((4 * h - 7) * 3**(h - 1) + 5) // 2

# --- witness box (printed verbatim in Section 1) begin ---
def G(h):  # ternary tree of height h, apex on leaves
    a, n = (3**h - 1) // 2, (3**(h + 1) - 1) // 2
    E = [(v, 3*v + j) for v in range(a) for j in (1, 2, 3)]
    return n + 1, E + [(w, n) for w in range(a, n)]
def bound(h):  # Theorem 1 lower bound, rounded up
    return -(-((h - 5) * 3**h + 5) // 2)
def witness_box():
    h = next(k for k in range(1, 99) if bound(k) > G(k)[0])
    print(h, G(h)[0], bound(h))
# --- witness box end ---

# ---------------------------------------------------------------------------
# The graphs G_h
# ---------------------------------------------------------------------------


def adjacency(n, edges):
    adj = [[] for _ in range(n)]
    for u, v in edges:
        adj[u].append(v)
        adj[v].append(u)
    return adj


def is_bipartite(n, adj):
    side = [None] * n
    for s in range(n):
        if side[s] is not None:
            continue
        side[s] = 0
        stack = [s]
        while stack:
            u = stack.pop()
            for v in adj[u]:
                if side[v] is None:
                    side[v] = 1 - side[u]
                    stack.append(v)
                elif side[v] == side[u]:
                    return False
    return True


def audit_graphs(e):
    """Orders, sizes, degrees, bipartiteness and the degree identity."""
    for h in range(1, H_GRAPH + 1):
        n, edges = G(h)
        a, D = (3**h - 1) // 2, 3**h
        nt = n - 1
        adj = adjacency(n, edges)
        e.check('order', 2 * n == 3**(h + 1) + 1, f'h={h}')
        e.check('size', 2 * len(edges) == 3**(h + 1) - 3 + 2 * D, f'h={h}')
        e.check('simple', len(set(map(frozenset, edges))) == len(edges),
                f'h={h}')
        e.check('apex_degree', len(adj[nt]) == D, f'h={h}')
        e.check('root_degree', len(adj[0]) == 3, f'h={h}')
        e.check('internal_degree',
                all(len(adj[v]) == 4 for v in range(1, a)), f'h={h}')
        e.check('leaf_degree',
                all(len(adj[v]) == 2 for v in range(a, nt)), f'h={h}')
        e.check('bipartite', is_bipartite(n, adj), f'h={h}')
        tree_sum = sum(len(adj[v]) - 1 for v in range(nt))
        e.check('degree_identity', 2 * tree_sum == 5 * D - 5, f'h={h}')
        e.check('tree_internal_count', a == nt - D, f'h={h}')
    n8, edges8 = G(H_GRAPH)
    e.emit('graph_h_max', H_GRAPH, note='heights of the graph audit')
    e.emit('nv8', n8, note='|V(G_8)|')
    e.emit('leaves8', 3**H_GRAPH, note='leaves of T_{3,8}')
    e.emit('edges8', len(edges8), note='|E(G_8)|')
    e.emit('internal8', (3**H_GRAPH - 1) // 2,
           note='internal vertices of T_{3,8}')


# ---------------------------------------------------------------------------
# The main bound and its consequences
# ---------------------------------------------------------------------------


def nverts(h):
    return (3**(h + 1) + 1) // 2


def audit_bound(e):
    h_star = next(k for k in range(1, H_SCAN) if bound(k) > nverts(k))
    e.check('h_star_from_witness', (h_star, nverts(h_star))
            == (h_star, G(h_star)[0]), str(h_star))
    for h in range(h_star, H_SCAN + 1):
        e.check('beats_order', bound(h) > nverts(h), f'h={h}')
        # Closed form behind the corollary: 2 bound - 2|V| >= (h-8) 3^h + 4
        e.check('gap_formula',
                2 * bound(h) - 2 * nverts(h) >= (h - 8) * 3**h + 4, f'h={h}')
    for h in range(1, H_SCAN + 1):
        # def_c(G_h) > ((h-6)/3) |V(G_h)|, from 3 * 2 bound > 2 (h-6) |V|
        e.check('ratio_corollary',
                3 * 2 * bound(h) > 2 * (h - 6) * nverts(h), f'h={h}')
    h_double = next(k for k in range(1, H_SCAN) if bound(k) >= 2 * nverts(k))
    for h in range(h_double, H_SCAN + 1):
        e.check('doubling', bound(h) >= 2 * nverts(h), f'h={h}')
    e.emit('h_star', h_star, note='least h with bound > |V(G_h)|')
    e.emit('lb8', bound(h_star), note='lower bound on def_c(G_8)')
    e.emit('twice_lb8', (h_star - 5) * 3**h_star + 5,
           note='(h-5)3^h+5 at h=8')
    e.emit('gap8', bound(h_star) - nverts(h_star), note='bound minus order')
    prev = h_star - 1
    e.emit('nv7', nverts(prev), note='|V(G_7)|')
    e.emit('lb7', bound(prev), note='bound at h=7, rounded up')
    e.emit('h_double', h_double, note='least h with bound >= 2|V|')
    e.emit('h_scan', H_SCAN, note='input_param: scan range of the bound')
    rows = []
    for h in range(h_star - 3, h_double + 2):
        lb = bound(h)
        u_ov = overlap_upper_bound(h)
        nv = nverts(h)
        den = h * 3**h
        rows.append(
            f'{h} & {nv:,} & {lb:,} & {u_ov:,} & '
            f'{1000 * lb // den / 1000:.3f} & '
            f'{(1000 * u_ov + den - 1) // den / 1000:.3f} \\\\'
        )
    e.emit_table('bound_rows', '\n'.join(r.replace(',', '{,}')
                                          for r in rows))


def shortest_cyclic_excess(cols, D):
    """Exact shortest cyclic arc excess of a nonempty set of residues mod D."""
    k = len(cols)
    if k <= 1:
        return 0
    s = sorted(cols)
    max_gap = max((s[(i + 1) % k] - s[i]) % D for i in range(k))
    arc_len = D - max_gap + 1
    return arc_len - k


def audit_midpoint_shift(e):
    """Construct and audit the midpoint-shift proper colouring for h <= H_MID."""
    expected_seq = [0, 4, 25, 124, 529, 2068, 7657, 27340, 95137]
    for h in range(1, H_MID + 1):
        D = 3**h
        a = (D - 1) // 2
        nt = a + D
        # Incident colour sets for vertices 0..nt (nt is the apex)
        inc = [[] for _ in range(nt + 1)]
        # Tree edges: each non-root vertex v at depth j (1 <= j <= h)
        for j in range(1, h + 1):
            first = (3**j - 1) // 2
            count = 3**j
            block = 3**(h - j)
            shift = 1 if (j % 2 == 0) else -1
            for idx in range(count):
                v = first + idx
                parent = (v - 1) // 3
                mid = idx * block + (block - 1) // 2
                c = (mid + shift) % D
                inc[parent].append(c)
                inc[v].append(c)
        # Apex edges: leaf a + k gets colour k mod D
        for k in range(D):
            leaf = a + k
            inc[leaf].append(k)
            inc[nt].append(k)

        # Properness at every vertex
        proper = all(len(set(cs)) == len(cs) for cs in inc)
        e.check('mid_proper', proper, f'h={h}')

        # Exact vertex-by-vertex deficiency audit
        e.check('mid_apex_zero', shortest_cyclic_excess(inc[nt], D) == 0,
                f'h={h}')
        e.check(
            'mid_leaves_zero',
            all(shortest_cyclic_excess(inc[w], D) == 0 for w in range(a, nt)),
            f'h={h}',
        )
        root_ex = shortest_cyclic_excess(inc[0], D)
        want_root = 0 if h == 1 else 2 * 3**(h - 1) - 2
        e.check('mid_root_excess', root_ex == want_root, f'h={h}')
        for j in range(1, h):
            first = (3**j - 1) // 2
            count = 3**j
            want_v = 0 if j == h - 1 else 2 * 3**(h - j - 1) - 3
            ok_lvl = all(
                shortest_cyclic_excess(inc[first + idx], D) == want_v
                for idx in range(count)
            )
            e.check('mid_level_excess', ok_lvl, f'h={h},j={j}')

        total = sum(shortest_cyclic_excess(cs, D) for cs in inc)
        ub = upper_bound(h)
        e.check('mid_total_formula', total == ub, f'h={h},total={total}')
        if h >= 2:
            e.check(
                'mid_div_free',
                2 * total == (4 * h - 7) * 3**(h - 1) + 5,
                f'h={h}',
            )
        e.check('mid_expected_seq', total == expected_seq[h - 1], f'h={h}')
        e.check('mid_ge_lower', total >= bound(h), f'h={h}')

    for h in range(1, H_SCAN + 1):
        ub = upper_bound(h)
        if h >= 2:
            e.check('mid_even_num', ((4 * h - 7) * 3**(h - 1) + 5) % 2 == 0,
                    f'h={h}')
        e.check('mid_asymptotic_2_3', 3 * ub <= 2 * h * 3**h, f'h={h}')
        e.check('mid_sandwich', bound(h) <= ub, f'h={h}')

    e.emit('mid_h_max', H_MID, note='heights where midpoint-shift is built')
    e.emit('ub2', upper_bound(2), note='midpoint-shift upper bound at h=2')
    e.emit('ub3', upper_bound(3), note='midpoint-shift upper bound at h=3')
    e.emit('ub8', upper_bound(H_GRAPH),
           note='midpoint-shift upper bound on def_c(G_8)')
    e.emit('ub9', upper_bound(H_MID),
           note='midpoint-shift upper bound on def_c(G_9)')


def audit_overlap_range(e):
    """Construct and audit the overlapping-range colouring for h <= H_OVERLAP."""
    expected_u = [0, 1, 16, 81, 364, 1449, 5440, 19593, 68620, 235377, 794704]
    for k in range(2, H_SCAN + 1):
        rk = overlap_radius(k)
        e.check('ov_radius_closed', 4 * rk == 3**k + 2 - 7 * ((-1)**k), f'k={k}')
        if k >= 3:
            e.check('ov_radius_bounds', 9 <= rk <= 3**(k - 1), f'k={k}')
    for h in range(1, H_OVERLAP + 1):
        D = 3**h
        a = (D - 1) // 2
        nt = a + D
        # For h = 1..11, build and check every edge explicitly.
        # Stream per-vertex incident sets without retaining extra copies.
        inc = [[] for _ in range(nt + 1)]
        for k in range(1, h + 1):  # height down to leaves
            depth = h - k
            first = (3**depth - 1) // 2
            count = 3**depth
            block = 3**k
            if k == 1:
                offs = (-1, 0, 1)
            elif k == 2:
                offs = (-1, 2, 1)
            else:
                rk = overlap_radius(k)
                bk = 0 if (k % 2 == 1) else 1
                offs = (-rk, bk, rk)
            for idx in range(count):
                v = first + idx
                mid = idx * block + (block - 1) // 2
                for j, off in enumerate(offs, start=1):
                    c = mid + off
                    assert 0 <= c < D, f'wrap at h={h},k={k},c={c}'
                    ch = 3 * v + j
                    inc[v].append(c)
                    inc[ch].append(c)
        for i in range(D):
            leaf = a + i
            c = (i + 1) % D
            inc[leaf].append(c)
            inc[nt].append(c)

        proper = all(len(set(cs)) == len(cs) for cs in inc)
        e.check('ov_proper', proper, f'h={h}')
        e.check('ov_apex_zero', shortest_cyclic_excess(inc[nt], D) == 0, f'h={h}')
        e.check('ov_leaves_zero',
                all(shortest_cyclic_excess(inc[w], D) == 0 for w in range(a, nt)),
                f'h={h}')
        total = sum(shortest_cyclic_excess(cs, D) for cs in inc)
        uh = overlap_upper_bound(h)
        e.check('ov_total_exact', total == uh, f'h={h},total={total},uh={uh}')
        e.check('ov_expected_seq', total == expected_u[h - 1], f'h={h}')
        if h >= 2:
            sum_u = 1 + sum(3**(h - k) * (2 * overlap_radius(k) - 3)
                            for k in range(3, h + 1))
            e.check('ov_sum_eq_closed', sum_u == uh, f'h={h}')
            e.check('ov_rec',
                    h == 2 or uh == 3 * overlap_upper_bound(h - 1)
                    + 2 * overlap_radius(h) - 5, f'h={h}')
        if h <= 5:
            e.check('ov_le_order', total <= nverts(h), f'h={h}')
        e.check('ov_le_midpoint', total <= upper_bound(h), f'h={h}')
        e.check('ov_ge_lower', total >= bound(h), f'h={h}')

    for h in range(1, H_SCAN + 1):
        uh = overlap_upper_bound(h)
        if h >= 2:
            num = (36 * h - 73) * 3**h + 144 - 63 * ((-1)**h)
            e.check('ov_div72', num % 72 == 0, f'h={h}')
            c_h = 81 if h % 2 == 0 else 207
            e.check('ov_nat_form', 72 * uh + 73 * 3**h == 36 * h * 3**h + c_h,
                    f'h={h}')
        e.check('ov_asymptotic_half', 2 * uh <= h * 3**h, f'h={h}')
        e.check('ov_sandwich', bound(h) <= uh <= upper_bound(h), f'h={h}')

    e.emit('ov_h_max', H_OVERLAP,
           note='input_param:heights where overlapping-range is built')
    e.emit('ov_u2', overlap_upper_bound(2), note='U_2 overlapping-range cost')
    e.emit('ov_u3', overlap_upper_bound(3), note='U_3 overlapping-range cost')
    e.emit('ov_u4', overlap_upper_bound(4), note='U_4 overlapping-range cost')
    e.emit('ov_u5', overlap_upper_bound(5), note='U_5 overlapping-range cost')
    e.emit('nv5', nverts(5), note='|V(G_5)|')
    e.emit('ov_u6', overlap_upper_bound(6), note='U_6 overlapping-range cost')
    e.emit('nv6', nverts(6), note='|V(G_6)|')
    e.emit('lb6', bound(6), note='lower bound on def_c(G_6), rounded up')
    e.emit('ov_u7', overlap_upper_bound(7), note='U_7 overlapping-range cost')
    e.emit('ov_u8', overlap_upper_bound(8), note='U_8 overlapping-range cost')
    e.emit('ov_u11', overlap_upper_bound(11), note='U_11 overlapping-range cost')


def audit_small_h4_witness(e):
    """Verify G_1..G_3 via midpoint-shift and G_4 via root-adjusted colouring."""
    for h in (1, 2, 3):
        e.check('small_h_below_order', upper_bound(h) < nverts(h), f'h={h}')
    # Build midpoint-shift colouring of G_4 (D = 81), replacing root edges
    # (12, 39, 66) with (22, 39, 60) to reduce root excess from 52 to 36.
    h = 4
    D = 3**h
    a = (D - 1) // 2
    nt = a + D
    inc = [[] for _ in range(nt + 1)]
    root_override = {1: 22, 2: 39, 3: 60}
    for j in range(1, h + 1):
        first = (3**j - 1) // 2
        count = 3**j
        block = 3**(h - j)
        shift = 1 if (j % 2 == 0) else -1
        for idx in range(count):
            v = first + idx
            parent = (v - 1) // 3
            mid = idx * block + (block - 1) // 2
            c = root_override[v] if v in root_override else (mid + shift) % D
            inc[parent].append(c)
            inc[v].append(c)
    for k in range(D):
        leaf = a + k
        inc[leaf].append(k)
        inc[nt].append(k)
    e.check('h4_witness_proper',
            all(len(set(cs)) == len(cs) for cs in inc), 'h=4')
    cost4 = sum(shortest_cyclic_excess(cs, D) for cs in inc)
    nv4 = nverts(4)
    e.check('h4_witness_cost_exact', cost4 == 108, f'cost={cost4}')
    e.check('h4_witness_below_order', cost4 < nv4, f'{cost4}<{nv4}')
    e.emit('nv4', nv4, note='order of G_4')
    e.emit('h4_witness_cost', cost4,
           note='cyclic deficiency of root-adjusted colouring of G_4')
    # Verify exact doubling-threshold inequality 2(B - 2n) = (h - 11)*3^h + 3
    for k in range(1, H_SCAN + 1):
        diff2 = (k - 11) * 3**k + 3
        if k <= 10:
            e.check('double_thresh_below',
                    diff2 <= -27 and bound(k) < 2 * nverts(k), f'h={k}')
        else:
            e.check('double_thresh_ge',
                    diff2 > 0 and bound(k) >= 2 * nverts(k), f'h={k}')


# ---------------------------------------------------------------------------
# Arcs: the deficiency modulo t equals the excess of the shortest arc
# ---------------------------------------------------------------------------


def is_cyclic_interval(A, t):
    """ACP definition: A or its complement in {1..t} is an interval."""

    def interval(X):
        return not X or max(X) - min(X) + 1 == len(X)

    full = set(range(1, t + 1))
    return interval(A) or interval(full - A)


def def_mod_t(A, t):
    """Smallest |B|, B in {1..t}, with A u B a cyclic interval modulo t."""
    rest = sorted(set(range(1, t + 1)) - A)
    for k in range(len(rest) + 1):
        for B in itertools.combinations(rest, k):
            if is_cyclic_interval(A | set(B), t):
                return k
    raise AssertionError('the full set is a cyclic interval')


def arc_excess(A, t):
    """min over arcs K containing A of |K| - |A| (arcs of length 0..t)."""
    if not A:
        return 0
    best = t - len(A)
    for s in range(1, t + 1):
        for ln in range(1, t + 1):
            K = {(s - 1 + j) % t + 1 for j in range(ln)}
            if A <= K:
                best = min(best, ln - len(A))
                break
    return best


def audit_arcs(e):
    count = 0
    for t in range(1, T_ARC + 1):
        for r in range(t + 1):
            for A in itertools.combinations(range(1, t + 1), r):
                A = set(A)
                e.check('arc_form', def_mod_t(A, t) == arc_excess(A, t),
                        f't={t} A={sorted(A)}')
                count += 1
    e.emit('arc_t_max', T_ARC, note='largest t of the arc check')
    e.emit('arc_sets', count, note='sets A checked by the arc form')


# ---------------------------------------------------------------------------
# Signed ternary weight lemma
# ---------------------------------------------------------------------------


def targets(h):
    a = (3**h - 1) // 2
    return {a, -a, a + 1, -(a + 1)}


def fewest_terms(h):
    """Least number of terms d 3^x (|d| <= 2) with each sum modulo 3^h.

    Breadth-first search over the residues modulo D = 3^h.  A term with
    x >= h is 0 modulo D, and a term with d = 0 is 0, so dropping such terms
    never adds terms: the exponents 0..h-1 and |d| in {1, 2} cover every sum.
    """
    D = 3**h
    steps = sorted({d * 3**x % D for d in (-2, -1, 1, 2) for x in range(h)})
    dist = {0: 0}
    frontier = [0]
    while frontier:
        nxt = []
        for r in frontier:
            for s in steps:
                q = (r + s) % D
                if q not in dist:
                    dist[q] = dist[r] + 1
                    nxt.append(q)
        frontier = nxt
    return dist


def audit_ternary(e):
    """The claim of Step 4 with k = h, for every exponent, when h <= H_TERN.

    A sum equal to one of +-R_h, +-(R_h + 1) is congruent modulo 3^h to R_h
    or R_h + 1 (since 3^h = 2 R_h + 1), so it has at least as many terms as
    the fewest-terms distance of that residue.  This is a complete check for
    each h <= H_TERN, not a sample; larger h rest on the written induction.
    """
    for h in range(1, H_TERN + 1):
        D, a = 3**h, (3**h - 1) // 2
        dist = fewest_terms(h)
        e.check('ternary_reach_all', len(dist) == D, f'h={h}')
        tg = sorted({x % D for x in targets(h)})
        e.check('ternary_residues', tg == [a, a + 1], f'h={h}')
        e.check('ternary_weight', all(dist[x] >= h for x in tg),
                f'h={h} dist={[dist[x] for x in tg]}')
        e.check('ternary_tight', all(dist[x] == h for x in tg), f'h={h}')
        e.check('ternary_sum', sum(3**x for x in range(h)) == a, f'h={h}')
    e.emit('tern_h_max', H_TERN, note='heights where Step 4 is solved mod 3^h')


# ---------------------------------------------------------------------------
# Telescoping identity on the tree
# ---------------------------------------------------------------------------


def level(v):
    k = 0
    while v > 0:
        v = (v - 1) // 3
        k += 1
    return k


def audit_telescoping(e, rng):
    for h in range(1, H_RAND + 1):
        a, nt = (3**h - 1) // 2, (3**(h + 1) - 1) // 2
        W = [3**(h - level(v)) for v in range(nt)]
        for v in range(a):
            e.check('weights_add', W[v] == sum(W[3 * v + j]
                                                for j in (1, 2, 3)), f'h={h}')
        for _ in range(TRIALS):
            g = [rng.randint(0, 1) for _ in range(nt)]
            lhs = sum(g[a:nt]) - g[0] * 3**h
            rhs = sum((g[3 * v + j] - g[v]) * W[3 * v + j] for v in range(a)
                      for j in (1, 2, 3))
            e.check('telescoping', lhs == rhs, f'h={h}')


# ---------------------------------------------------------------------------
# The cut count and the double count on explicit colourings
# ---------------------------------------------------------------------------


def shortest_arc(cols, t):
    """(start, length) of a shortest arc of Z_t containing cols."""
    s = sorted(cols)
    gaps = [((s[(i + 1) % len(s)] - s[i]) % t) or t for i in range(len(s))]
    i = max(range(len(s)), key=lambda k: gaps[k])
    return s[(i + 1) % len(s)], t - gaps[i] + 1


def random_proper(h, t, rng):
    n, edges = G(h)
    order = edges[:]
    rng.shuffle(order)
    used = [set() for _ in range(n)]
    col = {}
    for u, v in order:
        free = [c for c in range(t) if c not in used[u] and c not in used[v]]
        if not free:
            return None
        c = rng.choice(free)
        col[(u, v)] = c
        used[u].add(c)
        used[v].add(c)
    return col


def block_colouring(h, shifts):
    """Leaf colours by position; tree edges coloured near their leaf block.

    The edge from v to its parent gets the colour of the leftmost leaf below
    v, shifted by shifts[level(v) - 1]; v is never the root, so h shifts
    suffice.  Some shift vectors give improper colourings, which the caller
    counts and skips.
    """
    n, edges = G(h)
    a, D = (3**h - 1) // 2, 3**h
    col = {}
    for u, v in edges:
        if v == n - 1:
            col[(u, v)] = u - a
        else:
            x = v
            while x < a:
                x = 3 * x + 1
            col[(u, v)] = (x - a + shifts[level(v) - 1]) % D
    return col


def colour_sets(n, col):
    inc = [[] for _ in range(n)]
    for (u, v), c in col.items():
        inc[u].append(c)
        inc[v].append(c)
    return inc


def widen(arcs, t, rng):
    """Random longer arcs containing the given ones (lengths at most t)."""
    out = []
    for st, ln in arcs:
        extra = rng.randint(0, t - ln)
        left = rng.randint(0, extra)
        out.append(((st - left) % t, ln + extra))
    return out


def signed_digit_power(x):
    """True when x = d 3^f with |d| <= 2 and f >= 0."""
    while x and x % 3 == 0:
        x //= 3
    return abs(x) <= 2


class CutReplay:
    """Steps 1-5 of the proof of Theorem 1 on one colouring and arc family.

    Vertices are 0..nt-1 for the tree and nt for the apex u; colours are
    residues modulo t; arcs[v] = (s_v, l_v) is the arc C_v.  Each call
    returns a dict from identity name to True/False for this colouring, so
    the caller records one check per identity and colouring.
    """

    def __init__(self, h, t, col, arcs):
        n, _ = G(h)
        self.h, self.t, self.col, self.arcs = h, t, col, arcs
        self.nt = n - 1
        self.a, self.D = (3**h - 1) // 2, 3**h
        self.inc = colour_sets(n, col)
        self.W = [3**(h - level(v)) for v in range(self.nt)]
        # E_w: the residues x where C_w steps from x to x + 1
        self.E = [{(st + j) % t for j in range(ln - 1)}
                  for st, ln in arcs[:self.nt]]

    def in_arc(self, x, v):
        st, ln = self.arcs[v]
        return (x - st) % self.t < ln

    def excess(self):
        return sum(ln - len(self.inc[v]) for v, (_, ln) in enumerate(self.arcs))

    def cut(self, c, i):
        """K_i, S_i, g, kappa and delta for the cut at index i."""
        a, D, t, nt = self.a, self.D, self.t, self.nt
        lo, hi = c[i], c[(i + a) % D]
        K = [False] * t
        x = (lo + 1) % t
        while True:
            K[x] = True
            if x == hi:
                break
            x = (x + 1) % t
        S = {w for w in range(nt) if lo in self.E[w] or hi in self.E[w]}
        pre = [0]
        for j in range(2 * t):
            pre.append(pre[-1] + K[j % t])

        def k_count(v):  # |C_v cap K_i| by prefix sums on the doubled cycle
            st, ln = self.arcs[v]
            return pre[st + ln] - pre[st]

        side = {}
        for w in range(nt):
            if w not in S:
                side[w] = k_count(w)
        g = [0] * nt
        for w, kc in side.items():
            g[w] = 1 if kc == self.arcs[w][1] else 0
        kappa = {w: int(K[self.col[(w, nt)]]) for w in range(a, nt)}
        return K, S, side, g, kappa

    def delta(self, s, g, kappa):
        p = (s - 1) // 3 if s else None
        gp = g[p] if s else 0
        if s < self.a:
            e = self.h - level(s) - 1
            return (sum(g[3 * s + j] for j in (1, 2, 3)) - 3 * gp) * 3**e
        return kappa[s] - gp

    def __call__(self):
        h, t, a, D, nt = self.h, self.t, self.a, self.D, self.nt
        ok = {}
        inc = self.inc
        ok['proper'] = all(len(set(cs)) == len(cs) for cs in inc)
        ok['arc_contains'] = all(
            ln <= t and all(self.in_arc(x, v) for x in inc[v])
            and len(inc[v]) <= ln for v, (_, ln) in enumerate(self.arcs))
        c = sorted(self.col[(w, nt)] for w in range(a, nt))
        apex = set(c)
        res = dict.fromkeys(
            ('cut_apex_count', 'cut_boundary', 'cut_side', 'fact_i',
             'fact_ii', 'fact_iii', 'telescope_g', 'charge_identity',
             'charge_lhs', 'delta_form', 'cut_size', 'cut_split'), True)
        N = [sum(1 for w in range(nt) if c[i] in self.E[w]) for i in range(D)]
        for i in range(D):
            K, S, side, g, kappa = self.cut(c, i)
            lo, hi = c[i], c[(i + a) % D]
            # Step 1
            res['cut_apex_count'] &= sum(K[x] for x in apex) == a and all(
                K[c[(i + j) % D]] for j in range(1, a + 1))
            res['cut_boundary'] &= all(
                K[x] == K[(x + 1) % t] or x in (lo, hi) for x in range(t))
            # Step 2
            res['cut_side'] &= all(kc in (0, self.arcs[w][1])
                                   for w, kc in side.items())
            res['fact_i'] &= all(
                g[v] == g[3 * v + j] for v in range(a) for j in (1, 2, 3)
                if v not in S and 3 * v + j not in S)
            res['fact_ii'] &= all(g[w] == kappa[w] for w in range(a, nt)
                                  if w not in S)
            res['fact_iii'] &= sum(kappa.values()) == a
            # Step 3: telescoping on this g, then the charge identity
            lhs = sum(g[a:nt]) - D * g[0]
            rhs = sum((g[3 * v + j] - g[v]) * self.W[3 * v + j]
                      for v in range(a) for j in (1, 2, 3))
            res['telescope_g'] &= lhs == rhs
            dl = {s: self.delta(s, g, kappa) for s in S}
            res['charge_identity'] &= a - D * g[0] == sum(dl.values())
            res['charge_lhs'] &= a - D * g[0] in (a, -(a + 1))
            res['delta_form'] &= all(signed_digit_power(x)
                                     for x in dl.values())
            # Step 4 applied: at least h nonzero charges, so |S_i| >= h
            res['cut_size'] &= sum(1 for x in dl.values() if x) >= h
            # Step 5, first link
            res['cut_split'] &= len(S) <= N[i] + N[(i + a) % D]
        ok.update(res)
        # Step 5: hD <= 2 sum N_i = 2 sum_w |{i: c_i in E_w}|
        #           <= 2 sum_w |E_w| <= 2 sum_w (l_w - 1)
        hits = sum(len(self.E[w] & apex) for w in range(nt))
        steps = sum(len(self.E[w]) for w in range(nt))
        tree_len = sum(self.arcs[w][1] - 1 for w in range(nt))
        ok['double_count_left'] = h * D <= 2 * sum(N)
        ok['double_count_swap'] = sum(N) == hits
        ok['double_count_right'] = hits <= steps <= tree_len
        tree_ex = sum(self.arcs[w][1] - len(inc[w]) for w in range(nt))
        total = self.excess()
        ok['degree_split'] = (2 * tree_len == 2 * tree_ex + 5 * D - 5
                              and tree_ex <= total)
        ok['final_bound'] = h * D + 5 <= 2 * total + 5 * D
        return ok, total


class ColouringAudit:
    """Distinct labelled colourings of G_h, h <= H_RAND, and their replays.

    Random proper colourings with t = D..D+3 colours and structured block
    colourings with t = D are generated; repeats of a labelled pair
    (t, colouring) are counted and replayed once.  Each distinct pair is
    replayed with its shortest arcs and with one random widened arc family.
    """

    def __init__(self, e, rng, arc_rng):
        self.e, self.rng, self.arc_rng = e, rng, arc_rng
        self.seen = set()
        self.runs = self.repeats = self.random_failed = 0
        self.block_improper = self.cuts = 0
        self.best = {}

    def replay(self, h, t, col):
        self.runs += 1
        key = (t, tuple(sorted(col.items())))
        if key in self.seen:
            self.repeats += 1
            return
        self.seen.add(key)
        n, _ = G(h)
        arcs = [shortest_arc(cs, t) for cs in colour_sets(n, col)]
        for name, family in (('shortest', arcs),
                             ('widened', widen(arcs, t, self.arc_rng))):
            ok, total = CutReplay(h, t, col, family)()
            for k, v in ok.items():
                self.e.check(f'replay_{k}', v, f'h={h} t={t} arcs={name}')
            self.cuts += 3**h
            if name == 'shortest' and t == 3**h:
                self.best[h] = min(self.best.get(h, total), total)

    def __call__(self):
        for h in range(1, H_RAND + 1):
            D = 3**h
            for _ in range(TRIALS):
                t = D + self.rng.randint(0, 3)
                col = random_proper(h, t, self.rng)
                if col is None:
                    self.random_failed += 1
                    continue
                self.replay(h, t, col)
            for shifts in itertools.product(range(4), repeat=h):
                col = block_colouring(h, shifts)
                if not all(len(set(cs)) == len(cs)
                           for cs in colour_sets(G(h)[0], col)):
                    self.block_improper += 1
                    continue
                self.replay(h, D, col)
            best = self.best.get(h)
            self.e.check('block_found', best is not None, f'h={h}')
            self.e.check('block_bound', 2 * best >= (h - 5) * D + 5, f'h={h}')
        e = self.e
        e.check('pairs_add_up',
                self.runs == len(self.seen) + self.repeats, str(self.runs))
        e.emit('colour_pairs', len(self.seen),
               note='distinct labelled (t, colouring) pairs replayed')
        e.emit('colour_runs', self.runs, note='proper colourings generated')
        e.emit('colour_repeats', self.repeats, note='repeated labelled pairs')
        e.emit('random_failed', self.random_failed,
               note='random greedy colourings that ran out of colours')
        e.emit('block_improper', self.block_improper,
               note='improper block shift vectors skipped')
        e.emit('cuts_replayed', self.cuts,
               note='cuts replayed (pairs x arc families x 3^h)')
        e.emit('rand_h_max', H_RAND, note='heights of the colouring audit')


# ---------------------------------------------------------------------------
# Comparison with Theorem 4.5 of Asratian, Casselgren and Petrosyan
# ---------------------------------------------------------------------------


def m_of_tree_dp(h):
    """M(T) = 1 + max over paths of sum (deg - 1), by a tree DP."""
    n, edges = G(h)
    nt = n - 1
    adj = adjacency(nt, [(u, v) for u, v in edges if v != nt])
    w = [len(adj[v]) - 1 for v in range(nt)]
    down = [0] * nt
    best = 0
    for v in reversed(range(nt)):
        kids = sorted((down[c] for c in adj[v] if c > v), reverse=True)
        down[v] = w[v] + (kids[0] if kids else 0)
        best = max(best, w[v] + sum(kids[:2]))
    return 1 + best


def m_of_tree_brute(h):
    """M(T) = max over vertex pairs of |E(P)| + #edges leaving P."""
    n, edges = G(h)
    nt = n - 1
    adj = adjacency(nt, [(u, v) for u, v in edges if v != nt])
    best = 0
    for s in range(nt):
        par = {s: None}
        stack = [s]
        while stack:
            u = stack.pop()
            for v in adj[u]:
                if v not in par:
                    par[v] = u
                    stack.append(v)
        for x in range(nt):
            if x == s:
                continue
            path = [x]
            while path[-1] != s:
                path.append(par[path[-1]])
            P = set(path)
            leave = sum(1 for u in P for v in adj[u] if v not in P)
            val = len(path) - 1 + leave
            # Verify the path-degree identity M(P) = 1 + sum_{v in P} (deg_T(v) - 1)
            assert val == 1 + sum(len(adj[u]) - 1 for u in P)
            best = max(best, val)
    return best


def audit_acp(e):
    for h in range(1, H_BRUTE + 1):
        e.check('m_brute', m_of_tree_brute(h) == m_of_tree_dp(h), f'h={h}')
    for h in range(1, H_GRAPH + 1):
        e.check('m_formula', m_of_tree_dp(h) == 6 * h - 3, f'h={h}')
    m8 = m_of_tree_dp(H_GRAPH)
    acp8 = 3**H_GRAPH - m8 - 2
    e.check('acp_below_order', acp8 < nverts(H_GRAPH), str(acp8))
    e.emit('acp_m8', m8, note='M(T) for the ternary tree of height 8')
    e.emit('acp8', acp8, note='Theorem 4.5 lower bound for G_8')
    e.emit('h_brute', H_BRUTE, note='heights of the brute-force M(T)')


# ---------------------------------------------------------------------------
# Witness box and claim counts
# ---------------------------------------------------------------------------


def run_witness(e):
    out = io.StringIO()
    with contextlib.redirect_stdout(out):
        witness_box()
    h = next(k for k in range(1, H_SCAN) if bound(k) > nverts(k))
    want = f'{h} {nverts(h)} {bound(h)}\n'
    e.check('witness_box_output', out.getvalue() == want,
            out.getvalue().strip())


def claim_share(e):
    """Claim-share totals read from the trust ledger (an allowed input)."""
    tb = json.loads(HERE.joinpath('trust-boundary.json').read_text())
    claims = tb.get('claims', [])
    lean = [c for c in claims if c.get('tier') == 'lean_kernel']
    main = [c for c in claims if c.get('in_main')]
    e.emit('main_claims', len(main), note='main results')
    e.emit('main_lean', sum(1 for c in main if c.get('tier') == 'lean_kernel'),
           note='main results checked by Lean')
    e.emit('all_claims', sum(1 for c in claims if c.get('tier') != 'open'),
           note='all results')
    e.emit('lean_claims', len(lean), note='results checked by Lean')
    # The compared set is the theorem_signatures ledger (one row per compared
    # declaration); every Lean-tier claim must have its row.
    compared = {s['decl'] for s in tb.get('theorem_signatures', [])}
    e.check('lean_claims_compared',
            all(c.get('lean_decl') in compared for c in lean),
            'every lean_kernel claim is a compared theorem')
    e.emit('compared_claims', len(compared),
           note='compared Lean theorem declarations')
    e.emit('written_claims',
           sum(1 for c in claims if c.get('tier') == 'written'),
           note='results proved by hand only')


def main():
    e = Emitter()
    rng = random.Random(SEED)
    claim_share(e)
    run_witness(e)
    audit_graphs(e)
    audit_bound(e)
    audit_midpoint_shift(e)
    audit_overlap_range(e)
    audit_small_h4_witness(e)
    audit_arcs(e)
    audit_ternary(e)
    audit_telescoping(e, rng)
    ColouringAudit(e, rng, random.Random(SEED + 1))()
    audit_acp(e)
    e.save()
    print(f'compute.py: all {len(e.checks)} checks passed')


if __name__ == '__main__':
    main()
