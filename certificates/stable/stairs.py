"""Drawings of K_{m,n} for m = 3a + 1 with fewer than U(m,n) - g(m,n) crossings (last statement in Theorem 2(b) and first open question in the paper; only Python, about 20 seconds).

If the classes B_0, B_1, B_2 of the larger part have very different sizes, then it is better to change further edges between A_1 and its neighbours: the p-th vertex of B_0 from the
border to A_1 (p = 0, 1, ...) has edges on page 0 to the last H0[p] vertices of A_1, and the p-th vertex of B_1 from the border to the first H1[p] vertices ("stairs", H0 and H1 do not increase).
The other edges are as in the proof of Theorem 2(a). One class has floor(n/3) - i vertices, now also with i = 3. The drawings in the proof of Theorem 2(b) are the case H0 = [a - 1, v], H1 = [a - 1, u].

  1. a formula for the number of crossings, compared with a direct count for random drawings, and the formula with u and v in the proof of Theorem 2(b)
  2. for m = 10, 13, 16, 19, 22 the least n >= m of each remainder for which i = 3 is better than i <= 2, and a direct count of the crossings for the smallest of the three
  3. the same for m = 121, compared with 26/27 m^2, 17/18 m^2 and 40/33 m^2 (the limits for large m)"""
import itertools, random


def binom2(w): return w * (w - 1) // 2
def T(n): return (n - 1) * (n - 2) // 6
def U(m, n): return T(m) * T(n)
def kappa(j, k): return binom2(k) if j == 0 else max(k - j, 0) ** 2 // 4


# ------------------------------------------------------------------ drawings
def drawing(a, B2, B0, B1, k, l, H0, H1):
    """list of (position, pages of the edges to a_0, ..., a_{m-1}); a_i has the position 10^6 i. The classes of the smaller part are A_2 = {last a}, A_0, A_1 as in Section 3"""
    if kappa(B0 - B2, l) > kappa(B1 - B2, k): return mirror(drawing(a, B2, B1, B0, l, k, H1, H0))
    size = [a - 1, 1, 1, a - 1, 1, a - 1, 1]; st = [sum(size[:i]) for i in range(8)]; pages = lambda pg: [p for s, p in zip(size, pg) for _ in range(s)]
    z = max(k - B1 + B2, 0) // 2; v = pages((1, 0, 2, 2, 2, 0, 1)); w = list(v); w[st[2] + 1] = 1
    b2 = [list(v) for _ in range(B2 - z)] + [list(w) for _ in range(z)]
    b0 = [pages((2, 2, 0, 0, 1, 1, 2)) for _ in range(B0 - l)] + [pages((2, 0, 0, 0, 1, 1, 2)) for _ in range(l)]
    b1 = [pages((0, 0, 0, 1, 1, 2, 2)) for _ in range(k)] + [pages((0, 0, 1, 1, 1, 2, 2)) for _ in range(B1 - k)]
    for p, h in enumerate(H0):
        for x in range(st[6] - h, st[6]): b0[-1 - p][x] = 0
    for p, h in enumerate(H1):
        for x in range(st[5], st[5] + h): b1[p][x] = 0
    return [(10 ** 6 * st[g] - 5 * 10 ** 5 + q, tuple(f)) for g, block in ((2, b2), (5, b0), (6, b1)) for q, f in enumerate(block)]
def mirror(D): m = len(D[0][1]); return sorted((10 ** 6 * (m - 1) - x, f[::-1]) for x, f in D)
def count(D):
    """number of crossings from the definition: for every page and every pair of vertices of the larger part the pairs of edges whose endpoints alternate"""
    m = len(D[0][1]); c = 0; memo = {}
    D = sorted(D); gap = [-(-x // 10 ** 6) for x, _ in D]                                         # the crossings of two vertices depend only on their gaps, their order and their pages
    for (g, (_, f)), (h, (_, e)) in itertools.combinations(list(zip(gap, D)), 2):
        key = (g, f, h, e)
        if key not in memo:
            x, y = 2 * g - 1.2, 2 * h - 1.1; q = 0
            for i in range(m):
                for j in range(m):
                    if i != j and f[i] == e[j]: u, v = sorted((2 * i, x)); q += (u < 2 * j < v) != (u < y < v)
            memo[key] = q
        c += memo[key]
    return c


# ------------------------------------------------------------------ formulas
def stairs(a, B2, B0, B1, H0, H1):
    """pairs in A_1 (their words) and the cost of the stairs"""
    N = a - 1; n = B0 + B1 + B2; r = [sum(h >= s for h in H1) for s in range(1, N + 1)]; q = [sum(h >= N + 1 - t for h in H0) for t in range(1, N + 1)]
    return sum(binom2(B2 + r[s] + q[t]) + binom2(B0 - q[t]) + binom2(B1 - r[s]) - T(n) for s in range(N) for t in range(s + 1, N)) + sum(p * h * (h + 1) for H in (H0, H1) for p, h in enumerate(H))
def corners(a, B2, B0, B1, k, l): return (k + l) * B2 - a * (k * (k - B1 + B2) + l * (l - B0 + B2)) - k * l + max(kappa(B1 - B2, k), kappa(B0 - B2, l))
def saving(a, B2, B0, B1, k, l, H0, H1): return corners(a, B2, B0, B1, k, l) - (a * a + a - 1) * (binom2(B0) + binom2(B1) + binom2(B2) - T(B0 + B1 + B2)) - stairs(a, B2, B0, B1, H0, H1)
def sizes(n, i): B2 = n // 3 - i; B0 = (n - B2) // 2; return B2, B0, n - B2 - B0
def edges(a, S, limit=None):
    k0 = S[0] // (2 * a); R = range(max(k0 - 3, 0), k0 + 8) if limit is None else range(limit + 1); return max((corners(a, *S, k, l), k, l) for k in R for l in R)
def g(m, n):
    """g(m,n) of Theorem 2"""
    a = m // 3; return max(edges(a, S, a if i == 0 else None)[0] - (a * a + a - 1) * (sum(map(binom2, S)) - T(n)) for i in range(3) for S in [sizes(n, i)])
def best3(m, n):
    """a good drawing with i = 3: at most two steps on each side"""
    a = m // 3; N = a - 1; S = sizes(n, 3); e, k, l = edges(a, S); H = [[N], [N, 0]]
    def cost(): return stairs(a, *S, *H)
    H = [[N, N // 5], [N, N // 3]]; c = cost(); go = True
    while go:
        go = False
        for X in H:
            for d in (-1, 1):
                X[1] += d
                if 0 <= X[1] <= N and cost() < c: c = cost(); go = True
                else: X[1] -= d
    return saving(a, *S, k, l, *H), S, k, l, H
def first(m, r, start):
    n = max(int(start * m * m), m, 12); n += (r - n) % 3
    while best3(m, n)[0] <= g(m, n): n += 3
    return n


if __name__ == "__main__":
    rnd = random.Random(1)
    for _ in range(200):
        a = rnd.randint(2, 4); B2 = rnd.randint(3, 8); B1, B0 = B2 + rnd.randint(1, 7), B2 + rnd.randint(1, 7); q0, q1 = rnd.randint(0, 3), rnd.randint(0, 3); k, l = rnd.randint(q1 if q1 > 1 else 0, B1), rnd.randint(q0 if q0 > 1 else 0, B0)
        H0, H1 = (sorted((rnd.randint(0, a - 1) for _ in range(q)), reverse=True) for q in (q0, q1)); assert count(drawing(a, B2, B0, B1, k, l, H0, H1)) == U(3 * a + 1, B0 + B1 + B2) - saving(a, B2, B0, B1, k, l, H0, H1)
    for _ in range(200):
        a = rnd.randint(2, 5); B2 = rnd.randint(3, 8); j, j2 = rnd.randint(1, 7), rnd.randint(1, 7); B1, B0 = B2 + j, B2 + j2; k, l = rnd.randint(2, B1), rnd.randint(2, B0); u = rnd.randint(0, a - 2); v = rnd.randint(0, a - 2 - u)
        t = binom2(B0) + binom2(B1) + binom2(B2) - T(B0 + B1 + B2); p = lambda u: binom2(a - 1) - binom2(a - 1 - u)
        new = a * (3 * a - 1) // 2 * t - (j + j2 - 3) * binom2(a - 1) + u * (u + 1) + v * (v + 1) + u * v - (j - 4) * p(u) - (j2 - 4) * p(v)
        assert count(drawing(a, B2, B0, B1, k, l, [a - 1, v], [a - 1, u])) == U(3 * a + 1, B0 + B1 + B2) + new - (k + l) * B2 + a * (k * (k - j) + l * (l - j2)) + k * l - max(kappa(j, k), kappa(j2, l))
    print("1. formulas confirmed for 200 random drawings with m = 7, 10 and 13 and for 200 random drawings with u and v and m = 7, 10, 13 and 16")
    for m in (10, 13, 16, 19, 22):
        N3 = [first(m, r, 0) for r in range(3)]; print(f"2. m = {m}: i = 3 is better than i <= 2 for the first time for n =", ", ".join(f"{n} ({n / m / m:.3f} m^2)" for n in N3))
        n = min(N3); s, S, k, l, H = best3(m, n); c = count(drawing(m // 3, *S, k, l, *H)); assert c == U(m, n) - s
        print(f"   K_{{{m},{n}}}: a drawing with {c} crossings, U - g = {U(m, n) - g(m, n)}, classes {S}, k = {k}, l = {l}, stairs {H}")
    m = 121; print(f"3. m = {m}:", ", ".join(f"n = {n} ({n / m / m:.3f} m^2, limit {w})" for n, w in ((first(m, r, x - 0.01), w) for r, x, w in ((0, 26 / 27, "26/27 = 0.963"), (1, 17 / 18, "17/18 = 0.944"), (2, 40 / 33, "40/33 = 1.212")))))
