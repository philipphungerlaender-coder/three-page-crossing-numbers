"""Second check of the drawings in Section 3 of the paper, without Lean (only the Python standard library).

All crossings are counted from the definition: the vertices get positions on a line, every edge gets a page, and two edges on the same page
cross if their endpoints are distinct and alternate. The script checks

 1. for m = 3a + 1 <= 19 and 4 <= n <= 30 the number of crossings of the drawings of K_{m,n} with multiplicities close to n/3,
 2. for the asymptotic bound for m = 3a + 1 the matrix C of the five types and the weights w for a <= 40, and the drawings of K_{4,8} and K_{7,59} with one period,
 3. the drawings of K_{8,n} for 4 <= n <= 30.

Call: python3 pruefe_familie.py (a few seconds)"""
import sys

GOOD = True


def report(what, ok):
    global GOOD
    GOOD &= bool(ok)
    print(("ok    " if ok else "WRONG ") + what, flush=True)


def between(a, b, m):
    """crossings of the edges at two vertices of the second part; a = (position, pages), the vertices of the first part are at 1, 2, ..., m"""
    (x, f), (y, g) = a, b
    c = 0
    for i in range(m):
        lo, hi = min(x, i + 1), max(x, i + 1)
        inside = lo < y < hi
        for j in range(m):
            if i != j and f[i] == g[j] and (lo < j + 1 < hi) != inside:
                c += 1
    return c


def crossings(m, types):
    """types: list of (gap, pages) in the order on the line; gap g is immediately before the a-vertex number g, counted from 0"""
    n, last = len(types), {}
    pos = []
    for g, f in types:
        last[g] = last.get(g, 0) + 1
        pos.append((g + last[g] / (n + 1), f))
    assert len({p for p, _ in pos}) == n
    cost = {}
    total = 0
    for i in range(n):
        for j in range(i):
            # the number depends only on the two types and their order
            key = (types[i], types[j], pos[i][0] < pos[j][0])
            if key not in cost:
                cost[key] = between(pos[i], pos[j], m)
            total += cost[key]
    return total


def U(m, n):
    return (m - 1) * (m - 2) // 6 * ((n - 1) * (n - 2) // 6)


def five(a):
    """the five types for m = 3a + 1"""
    sizes = [a - 1, 1, 1, a - 1, 1, a - 1, 1]
    out = []
    for block, pages in ((2, "1002201"), (5, "2200112"), (5, "2000112"), (6, "0001122"), (6, "0011122")):
        out.append((sum(sizes[:block]), tuple(int(p) for p, k in zip(pages, sizes) for _ in range(k))))
    return out


# 1. finite n
ok, count = True, 0
for a in range(1, 7):
    m, s = 3 * a + 1, five(a)
    for n in range(4, 31):
        b, r = divmod(n, 3)
        if r == 0 and b <= a:
            continue
        x, gain = [((b, b - 1, 1, 1, b - 1), 2 * b - 2 * a - 1), ((b, b, 1, 0, b), b), ((b, b, 1, 1, b), 2 * b - 1)][r]
        assert sum(x) == n
        ok &= crossings(m, [t for t, k in zip(s, x) for _ in range(k)]) == U(m, n) - gain
        count += 1
report("1. numbers of crossings of %d drawings of K_{m,n} for m = 4, 7, ..., 19 and n <= 30" % count, ok)

# 2. large n
ok = True
for a in range(1, 41):
    m, s, c = 3 * a + 1, five(a), a * (3 * a - 1) // 2
    D = (2 * a + 1) * c - a * a - 2 * (a - 1) ** 2
    C = [[c, 0, a - 1, a - 1, 0], [0, c, c - a, 0, 0], [a - 1, c - a, c, 1, 0], [a - 1, 0, 1, c, c - a], [0, 0, 0, c - a, c]]
    w = [D - 2 * a + 2, D - c + a, c, c, D - c + a]
    ok &= 2 * D == 6 * a ** 3 - 5 * a * a + 7 * a - 4 and sum(w) == 3 * D + 2 and min(w) > 0
    ok &= all(sum(x * y for x, y in zip(row, w)) == c * D for row in C)
    if a <= 8:      # costs from the definition, types in the same gap in the listed order
        ok &= all(crossings(m, [s[i], s[j]]) == C[i][j] for i in range(5) for j in range(i, 5))
    if a <= 2:
        T = [t for t, k in zip(s, w) for _ in range(k)]
        ok &= 2 * crossings(m, T) == sum(w) * c * D - c * sum(w)
report("2. costs of the five types (a <= 8) and weights (a <= 40)", ok)

# 3. m = 8
name = {k: (int(t[0]), tuple(map(int, t[2:]))) for k, t in enumerate("0|00001100 0|00011122 0|01111122 3|11102200 6|22222011 6|22200011 6|22000000".split())}
ok = True
for n in range(4, 31):
    q, r = divmod(n - 4, 3)
    x = [1, q + (r >= 1), 1, q, 1, q + (r == 2), 1]
    assert sum(x) == n
    ok &= crossings(8, [name[k] for k in range(7) for _ in range(x[k])]) == U(8, n) - (1, 3, 2)[n % 3]
report("3. numbers of crossings of the drawings of K_{8,n} for 4 <= n <= 30", ok)
print("All checks passed:", GOOD)
sys.exit(0 if GOOD else 1)
