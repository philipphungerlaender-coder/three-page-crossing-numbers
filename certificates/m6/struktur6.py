"""Optimaltripel fuer K_{6,n} und die Einseiten-Typen, die darin vorkommen."""
import os, sys
HIER = os.path.dirname(os.path.abspath(__file__)); CODE = os.path.join(HIER, ".."); sys.path[:0] = [HIER, CODE]
import itertools, numpy as np
from einseite import Red
R = Red(6); m, nS = 6, 64; F = np.array(list(itertools.product(range(3), repeat=6))); M = np.stack([((F == p) << np.arange(6)).sum(1) for p in range(3)], 1)
gut = [i for i in range(729) if sorted(np.bincount(F[i], minlength=3)) == [2, 2, 2]]
def C(g, i, h, j): 
    if g != h: return int(R.c[g * nS + M[i], h * nS + M[j]].sum())
    return int(min(R.cl[g][M[i], M[j]].sum(), R.cl[g][M[j], M[i]].sum()))
T = [(g, i) for g in range(6) for i in gut]; ix = {t: n for n, t in enumerate(T)}; n = len(T); Z = np.zeros((n, n), bool)
for a, (g, i) in enumerate(T):
    for b, (h, j) in enumerate(T): Z[a, b] = C(g, i, h, j) == 0
tri = [(a, b, c) for a in range(n) for b in np.flatnonzero(Z[a]) if b > a for c in np.flatnonzero(Z[a] & Z[b]) if c > b]; print(len(T), "Typen 2-2-2,", len(tri), "Tripel")
opt = sorted({x for t in tri for x in t}); nm = lambda x: f"{T[x][0]}|" + "".join(map(str, F[T[x][1]])); print("Typen in Tripeln", len(opt))
# bis auf Seitentausch und Drehung
def norm(t):
    best = None
    for r in range(6):
        for s in (1, -1):
            for p in itertools.permutations(range(3)):
                w = []
                for x in t:
                    g, i = T[x]; f = F[i]; f2 = [0] * 6
                    for a in range(6): f2[(s * a + r) % 6] = p[f[a]]
                    w.append((((g + r) if s == 1 else (r + 1 - g)) % 6, tuple(f2)))
                w = tuple(sorted(w)); best = w if best is None or w < best else best
    return best
from collections import Counter
for k, v in Counter(norm(t) for t in tri).items(): print(v, [f"{g}|" + "".join(map(str, f)) for g, f in k])
U = sorted({(T[x][0], int(M[T[x][1], p])) for x in opt for p in range(3)}); print("Einseiten-Typen darin", len(U)); 
print("Luecke 0:", ["".join(str(a) for a in range(6) if s >> a & 1) for g, s in U if g == 0])
print("Typen Luecke 0:", [nm(x) for x in opt if T[x][0] == 0])
np.savez("opt6.npz", tri=np.array([[T[x][0] * 729 + T[x][1] for x in t] for t in tri]))
