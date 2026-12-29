"""Fixed m = 3a + 1 and n -> infinity: 2a + 2 types for the quadratic program q_m that extend the six types for m = 7.

For m = 3a + 1 the program writes down 2a + 2 types and solves C w = mu * 1 on them in exact rational arithmetic.
It checks that all weights w are positive. So q_m <= mu / W with W = sum of the weights, and the limit of
nu_3(K_{m,n}) / n^2 is at most mu / (2 W).
Then it computes the least value of (C w)_t over all types t in T_m (exactly, without enumerating the m * 3^m types:
once it is fixed which of the types in the same gap come before t, the costs of the m edges of t are independent).
If this value is mu, the necessary condition for a minimizer holds. This is so for 7 <= m <= 28, but not for m = 31:
there a further type decreases the value.

Usage: python3 feste_m.py [largest a]        (default 6, a = 12 takes a second)
"""
import sys
from fractions import Fraction
from itertools import product
from math import lcm


def types(a):
    """The blocks have the sizes a-1, 1, 1, a-1, 1, a-1, 1 as in the proof of Theorem 5 (gap g is before a_g)."""
    def t(gap_block, *blocks):
        sizes = [a - 1, 1, 1, a - 1, 1, a - 1, 1]
        f = []
        for size, b in zip(sizes, blocks):
            f += list(b) if isinstance(b, (list, tuple)) else [b] * size
        assert len(f) == 3 * a + 1
        return sum(sizes[:gap_block]) % (3 * a + 1), tuple(f)
    small = a - 1                                           # size of the small class (sixth block)
    T = [t(2, 1, 0, 2, 2, 2, 0, 1)]                         # s_0
    if a >= 2:
        T.append(t(2, 1, 0, 2, [1] + [2] * (a - 2), 2, 0, 1))   # s_0 with the first edge to the fourth block on page 1
    T.append(t(5, 2, 2, 0, 0, 1, 1, 2))                     # s_1
    for z in range(max(a - 1, 1)):                          # s_2, then the last z edges to the small class on page 0
        T.append(t(5, 2, 0, 0, 0, 1, [1] * (small - z) + [0] * z, 2))
    for z in reversed(range(max(a - 1, 1))):                # the first z edges to the small class on page 0, then s_3
        T.append(t(6, 0, 0, 0, 1, 1, [0] * z + [2] * (small - z), 2))
    T.append(t(6, 0, 0, 1, 1, 1, 2, 2))                     # s_4
    return T


def edge_costs(m, g, gs, fs, before):
    """cost[q][p]: number of crossings of the edge from a vertex in gap g to a_q on page p with the edges of a vertex of type (gs, fs)."""
    cost = [[0, 0, 0] for _ in range(m)]
    if gs < g or (gs == g and before):
        inner, outer = list(range(gs, g))[::-1], [(g + q) % m for q in range(m - (g - gs))]
    else:
        inner, outer = list(range(g, gs)), [(gs + q) % m for q in range(m - (gs - g))][::-1]
    for part in (inner, outer):
        run = [0, 0, 0]
        for q in part:
            for p in range(3):
                cost[q][p] += run[p]
            run[fs[q]] += 1
    return cost


def cost(m, s, t):
    """C_st, for types in the same gap the smaller value of the two orders."""
    val = []
    for before in ((True, False) if s[0] == t[0] else (True,)):
        c = edge_costs(m, t[0], s[0], s[1], before)
        val.append(sum(c[q][t[1][q]] for q in range(m)))
    return min(val)


def solve(C):
    n = len(C)
    M = [[Fraction(v) for v in row] + [Fraction(1)] for row in C]
    for i in range(n):
        p = next(r for r in range(i, n) if M[r][i] != 0)
        M[i], M[p] = M[p], M[i]
        M[i] = [v / M[i][i] for v in M[i]]
        for r in range(n):
            if r != i and M[r][i] != 0:
                M[r] = [x - M[r][i] * y for x, y in zip(M[r], M[i])]
    return [M[i][n] for i in range(n)]


def check(a):
    m, T = 3 * a + 1, types(a)
    C = [[cost(m, s, t) for t in T] for s in T]
    w = solve(C)
    den = 1
    for v in w:
        den = lcm(den, v.denominator)
    w = [int(v * den) for v in w]                           # C w = den * 1
    assert all(sum(c * v for c, v in zip(row, w)) == den for row in C) and min(w) > 0
    least = None
    for g in range(m):
        base, same = [[0, 0, 0] for _ in range(m)], []
        for v, (gs, fs) in zip(w, T):
            if gs != g:
                e = edge_costs(m, g, gs, fs, True)
                for q in range(m):
                    for p in range(3):
                        base[q][p] += v * e[q][p]
            else:
                same.append([[[v * z for z in row] for row in edge_costs(m, g, gs, fs, b)] for b in (True, False)])
        for choice in product((0, 1), repeat=len(same)):
            total = 0
            for q in range(m):
                total += min(base[q][p] + sum(s[b][q][p] for s, b in zip(same, choice)) for p in range(3))
            if least is None or total < least:
                least = total
    return m, T, w, den, least == den


if __name__ == '__main__':
    for a in range(2, (int(sys.argv[1]) if len(sys.argv) > 1 else 6) + 1):
        m, T, w, mu, ok = check(a)
        W = sum(w)
        D = Fraction(6 * a ** 3 - 5 * a * a + 7 * a - 4, 2)
        five = 3 * D / (3 * D + 2) * Fraction(a * (3 * a - 1), 12)
        val = Fraction(mu, 2 * W)
        print(f'm = {m}: {len(T)} types, W = {W}, mu = {mu}, limit <= {val if len(str(val)) < 40 else "..."} = {float(val):.9f}'
              f' (Theorem 5: {float(five):.9f}, de Klerk, Pasechnik, Salazar: {float(Fraction(a * (3 * a - 1), 12)):.6f}); '
              + ('(Cw)_t >= mu for all types' if ok else 'NOT optimal, (Cw)_t < mu for some type'))
        if a <= 4:
            for (g, f), v in zip(T, w):
                print(f'    {g:2d} | {"".join(map(str, f))}  {v}')
