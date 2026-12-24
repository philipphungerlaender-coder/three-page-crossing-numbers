"""Komponenten der Optimaltripel (je drei Klassen zu zwei Typen) und Kosten zwischen ihnen; Vergleich mit der numerischen Loesung."""
import os, sys
HIER = os.path.dirname(os.path.abspath(__file__)); CODE = os.path.join(HIER, ".."); sys.path[:0] = [HIER, CODE]
import itertools, numpy as np
from einseite import Red
R = Red(6); nS = 64; F = np.array(list(itertools.product(range(3), repeat=6))); M = np.stack([((F == p) << np.arange(6)).sum(1) for p in range(3)], 1); tri = np.load(os.path.join(HIER, "opt6.npz"))["tri"]
def C(s, t):
    g, i = divmod(s, 729); h, j = divmod(t, 729)
    if g != h: return int(R.c[g * nS + M[i], h * nS + M[j]].sum())
    return int(min(R.cl[g][M[i], M[j]].sum(), R.cl[g][M[j], M[i]].sum()))
r = np.load("gemeinsam_6.npz")["r"]
def P(s, t):
    g, i = divmod(s, 729); h, j = divmod(t, 729); return float(r[R.orb[g * nS + M[i], h * nS + M[j]]].sum()) - 1
par = {}
def find(x):
    while par.setdefault(x, x) != x: x = par[x]
    return x
for t in tri:
    for v in t[1:]: par[find(int(v))] = find(int(t[0]))
komp = {}
for x in list(par): komp.setdefault(find(x), []).append(x)
komp = [sorted(v) for v in komp.values()]; nm = lambda x: f"{x//729}|" + "".join(map(str, F[x % 729]))
print(len(komp), "Komponenten; erste:", [nm(x) for x in komp[0]])
opt = [x for k in komp for x in k]; kn = {x: i for i, k in enumerate(komp) for x in k}
A = np.array([[C(x, y) for y in opt] for x in opt]); PP = np.array([[P(x, y) for y in opt] for x in opt]); ko = np.array([kn[x] for x in opt]); v = ko[:, None] != ko[None, :]
print("kleinste Kosten zwischen Komponenten", A[v].min(), "Verteilung", np.unique(A[v], return_counts=True)); print("innerhalb", np.unique(A[~v], return_counts=True))
import collections
d = collections.defaultdict(list)
for a, b, w in zip(A.ravel(), PP.ravel(), v.ravel()): d[(bool(w), int(a))].append(b)
for k in sorted(d): print("verschiedene Komponente" if k[0] else "gleiche Komponente", "C =", k[1], "P zwischen", round(min(d[k]), 4), "und", round(max(d[k]), 4))
np.savez("opt6b.npz", tri=tri, opt=np.array(opt), ko=ko)
