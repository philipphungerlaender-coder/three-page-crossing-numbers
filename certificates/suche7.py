"""Lokale Suche nach guten Loesungen des Typenprogramms fuer K_{m,n}, drei Seiten (m = 7, 8); Vergleich mit der Konstruktion aus der Literatur."""
import sys, time, itertools, pickle
import numpy as np
m, sek, seed = int(sys.argv[1]), float(sys.argv[2]), int(sys.argv[3]); k = 3
F = np.array(list(itertools.product(range(k), repeat=m)), np.int8); nf = len(F); N = m * nf; rng = np.random.default_rng(seed)
def zeile(t):                                              # Kosten eines Typs gegen alle: ohne Matrix im Speicher
    g, f = divmod(t, nf); f = F[f]; out = np.empty(N, np.int16)
    for h in range(m):
        def zahl(pb, pc):
            s = np.zeros(nf, np.int16)
            for i in range(m):
                p, q = sorted((pb, 10 * i))
                for j in range(m):
                    if i != j:
                        r, u = sorted((pc, 10 * j))
                        if (p < r < q) != (p < u < q): s += F[:, j] == f[i]
            return s
        out[h * nf:(h + 1) * nf] = zahl(10 * g - 5, 10 * h - 5) if h != g else np.minimum(zahl(10 * g - 6, 10 * g - 4), zahl(10 * g - 4, 10 * g - 6))
    return out
cache = {}
def Z(t):
    if t not in cache:
        if len(cache) * N * 2 > 1.2e9: cache.clear()
        cache[t] = zeile(t)
    return cache[t]
D = np.array([sum(int(c) * (int(c) - 1) // 2 for c in np.bincount(f, minlength=k)) for f in F]); D = np.tile(D, m)
r = m % k; lit = (m - r) * (m - k + r) / (2 * k * k); print("m", m, "Typen", N, "Wert der Literatur q =", lit, flush=True); t0 = time.time(); best = 9e9; W = []
gut = np.flatnonzero(D <= np.unique(D)[1])
while time.time() - t0 < sek:
    s = rng.choice(gut if rng.random() < 0.7 else N, int(rng.integers(4, 25)), replace=False); x = np.zeros(N); x[s] = rng.random(len(s)); x /= x.sum(); g = np.zeros(N)
    for t in s: g += x[t] * Z(int(t))
    for it in range(4000):
        i = int(g.argmin()); a = np.flatnonzero(x > 0); j = int(a[g[a].argmax()]); d = g[j] - g[i]
        if d < 1e-7: break
        kr = float(D[i] + D[j] - 2 * Z(i)[j]); st = x[j] if kr <= 0 else min(x[j], d / kr); x[i] += st; x[j] = 0 if st == x[j] else x[j] - st; g += st * (Z(i).astype(float) - Z(j))
    f = float(x @ g); W.append(round(f, 5))
    if f < best - 1e-7: best = f; a = np.flatnonzero(x > 1e-6); print(f"{time.time()-t0:.0f}s q = {f:.8f}", [(f"L{t//nf}:" + "".join(map(str, F[t % nf])), round(float(x[t]), 4)) for t in a], flush=True); pickle.dump((f, a, x[a]), open(f"best_{m}.pkl", "wb"))
from collections import Counter
print(len(W), "Starts, haeufigste", Counter(W).most_common(6), "kleinste", sorted(set(W))[:6])
