"""Recounts the drawings of K_{m,n} on k pages in drawings.txt from the definition and computes an upper bound for the limit of nu_k(K_{m,n'}) / n'^2
for n' -> infinity: replace every b-vertex by L copies next to each other with the same pages. The copies of two different b-vertices have L^2 times
as many crossings as before, and the copies of one b-vertex have (L choose 2) * r crossings, where r is the number of pairs of edges at this vertex on the
same page. So the limit is at most (crossings + (sum of r) / 2) / n^2. The value for the drawing of de Klerk, Pasechnik and Salazar is s / (2 k),
where s is the number of pairs of a-vertices in the same class.

Usage: python3 constants.py drawings.txt      (standard library only)"""
import sys
from fractions import Fraction
from math import comb


def read(path):
    for line in open(path):
        if line.startswith("#") or not line.strip():
            continue
        head, tail = line.split("|")
        m, n, k, c = map(int, head.split())
        yield m, n, k, c, tail.split()


def check(m, n, k, tokens):
    a = [i for i, t in enumerate(tokens) if t == "a"]
    b = [(i, [int(x) for x in t[1:]]) for i, t in enumerate(tokens) if t[0] == "b"]
    assert len(a) == m and len(b) == n and all(len(f) == m and max(f) < k for _, f in b)
    crossings = 0
    for i, (y, f) in enumerate(b):
        for z, g in b[:i]:
            for s in range(m):
                lo, hi = min(a[s], y), max(a[s], y)
                crossings += sum(1 for t in range(m) if t != s and f[s] == g[t] and (lo < a[t] < hi) != (lo < z < hi))
    pairs = sum(comb(f.count(p), 2) for _, f in b for p in range(k))
    return crossings, Fraction(2 * crossings + pairs, 2 * n * n)


for m, n, k, c, tokens in read(sys.argv[1]):
    crossings, bound = check(m, n, k, tokens)
    assert crossings == c
    kps = Fraction(sum(comb(m // k + (i < m % k), 2) for i in range(k)), 2 * k)
    word = "smaller than" if bound < kps else "not smaller than"
    print(f"k = {k}, m = {m}, n = {n}: {c} crossings, limit at most {bound} = {float(bound):.5f}, {word} {kps} = {float(kps):.5f} ({float(bound / kps):.4f})")
