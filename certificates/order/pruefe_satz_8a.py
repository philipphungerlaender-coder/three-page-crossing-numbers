"""Exact checks for the second part of Theorem 8(a), without Lean. Usage: python3 pruefe_satz_8a.py
Orders of the vertices are words with p letters a and q letters b, repeated k times around the circle. All numbers are counted from the definitions, with exact arithmetic."""
from itertools import combinations
from fractions import Fraction as F
import time
t0 = time.time()

def words(p, q):
    "all words up to rotation"
    seen = set()
    for c in combinations(range(p + q), p):
        w = ''.join('a' if i in c else 'b' for i in range(p + q))
        r = min(w[i:] + w[:i] for i in range(p + q))
        if r not in seen: seen.add(r); yield r
def mirror(w): return min(w[::-1][i:] + w[::-1][:i] for i in range(len(w))) == min(w[i:] + w[:i] for i in range(len(w)))
def alternate(x, y, u, v):
    l, r = min(x, y), max(x, y); return (l < u < r) != (l < v < r)
def alternations(A, B): return sum(alternate(a, c, b, d) for a, c in combinations(A, 2) for b, d in combinations(B, 2))
def kps(k, p, q): return k * k * (p * (p - 1) // 2) * (q * (q - 1) // 2)
def Phi(A, B, p, q):
    "the number in Section 12, from the definition"
    s = 0
    for a in A:
        for b in B:
            l, r = min(a, b), max(a, b)
            i, j = sum(l < x < r for x in A), sum(l < x < r for x in B)
            s += max(0, p - i) * max(0, q - j) + max(0, p - (len(A) - 1 - i)) * max(0, q - (len(B) - 1 - j))
    return s
def crossings(A, B, page):
    c = 0
    for (i, a), (j, e) in combinations(list(enumerate(A)), 2):
        for u, b in enumerate(B):
            for v, d in enumerate(B):
                if u != v and page[i][u] == page[j][v] and alternate(a, b, e, d): c += 1
    return c

# 1. the number T, the number Phi and the lower bound
n1 = 0
for k in (2, 3, 4, 5):
    for p in range(1, 6):
        for q in range(1, 6):
            if k * (p + q) > 32: continue
            m, n, T0 = k * p, k * q, F((k * k - 1) * (k * p * k * q) ** 2, 12 * k * k)
            for w in words(p, q):
                W = w * k; A = [i for i, x in enumerate(W) if x == 'a']; B = [i for i, x in enumerate(W) if x == 'b']
                T, P = alternations(A, B), Phi(A, B, p, q)
                same = min((('a' * p + 'b' * q) * 2)[i:i + p + q] for i in range(p + q)) == w
                assert T >= T0 and (T == T0) == same
                assert P - F(k * p * q * (p + 1) * (q + 1), 2) == F(2, k) * (T - T0)
                lam = (q + 1) * m + (p + 1) * n - (p + 1) * (q + 1)
                assert p * q * (m * n - F(k * lam, 2)) + F(k - 2, 2) * P == kps(k, p, q) + (1 - F(2, k)) * (T - T0)
                n1 += 1
print(f'1. T, Phi and the lower bound: {n1} orders ok')

# 2. the drawing for orders with a reflection
n2 = 0
for k in (2, 3, 4, 5):
    for p in range(1, 7):
        for q in range(1, 7):
            if k * (p + q) > 30: continue
            m, n, T0 = k * p, k * q, F((k * k - 1) * (k * p * k * q) ** 2, 12 * k * k)
            for w in words(p, q):
                if not mirror(w): continue
                W = w * k; A = [i for i, x in enumerate(W) if x == 'a']; B = [i for i, x in enumerate(W) if x == 'b']
                g = [sum(b < a for b in B) for a in A]
                bound = kps(k, p, q) + (1 - F(2, k)) * (alternations(A, B) - T0); found = 0
                for kappa in range(q):
                    # kappa belongs to a reflection if the numbers -g - kappa are the numbers g modulo q in another order
                    if sorted(x % q for x in g[:p]) != sorted((-x - kappa) % q for x in g[:p]): continue
                    assert crossings(A, B, [[((g[i] + b + kappa) % n) // q for b in range(n)] for i in range(m)]) == bound; found += 1
                assert found; n2 += 1
print(f'2. the drawing for orders with a reflection: {n2} orders ok')

# 3. the sum over s in the proof
n3 = 0
for k in (1, 2, 3, 4):
    for q in range(1, 7):
        n = k * q
        for G in range(q + 1):
            for w in range(n):
                blk = lambda z: (z % n) // q
                pairs = [(x, y) for x in range(n) for y in range(x + 1, n) if blk(w + x) == blk(w + y)]
                z = sum(x + s * q + G < y for x, y in pairs for s in range(k)); r = w % q
                assert z == k * ((q - G) * (q - G - 1) // 2) + (k - 1) * r * (q - r); n3 += 1
print(f'3. the sum over s in the proof: {n3} cases ok')

# 4. h classes of the same size, and the order with alternating vertices
for h in range(1, 7):
    for x in (1, 2, 3):
        for y in (1, 2):
            W = ('a' * x + 'b' * y) * h
            assert alternations([i for i, c in enumerate(W) if c == 'a'], [i for i, c in enumerate(W) if c == 'b']) == F((h * h - 1) * (h * x * h * y) ** 2, 12 * h * h)
for k in range(2, 12):
    for s in range(1, 12):
        n = k * s; b = F(s * s * n * n - k * s * s * (s + 1) * n) + F(k * s * s * (s + 1) ** 2, 2) + F((k - 2) * n * s * (s + 1) * (2 * s + 1), 6)
        assert b == F(n * n * (n - k) ** 2, 4 * k * k) + (1 - F(2, k)) * (F(n * n - 1, 12) * n * n - F((k * k - 1) * n ** 4, 12 * k * k))
print('4. classes of the same size and Theorem 8(b) for multiples of k: ok')
print(f'all checks passed ({time.time() - t0:.0f} seconds)')
