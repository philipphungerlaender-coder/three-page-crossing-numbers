"""Optimale Loesungen aus drei Typen mit gleichem Gewicht: paarweise Kosten 0, Selbstkosten m-abhaengig minimal. Zaehlt Bahnen."""
from rel import *
m = int(sys.argv[1]); s = Rel(m, 0, 1, laut=False); nf = s.n3; sz = np.stack([(s.dig == p).sum(1) for p in range(3)], 1); selbst = (sz * (sz - 1) // 2).sum(1); print("Selbstkosten min", selbst.min(), "Anzahl Folgen", (selbst == selbst.min()).sum())
gut = np.flatnonzero(selbst == selbst.min())
# Kosten zwischen (0,f) und (d,h): alle d
B = s.B; n2 = s.n2
def tab(d):
    X = np.zeros((m, m), np.int64)
    for i in range(m):
        for jj in range(m):
            j = (d + jj) % m
            if i != j and ((i >= d) != (j < i)): X[i, jj] = 1
    return B @ X @ B.T
T = [tab(d) for d in range(m)]
def kosten(f, d, h):
    a = sum(T[d][s.msk[f, p]][:, s.msk[h, p]] if False else T[d][np.ix_(s.msk[f, p], s.msk[h, p])] for p in range(3))
    if d == 0: a = np.minimum(a, sum(T[0][np.ix_(s.msk[h, p], s.msk[f, p])].T for p in range(3)))
    return a
fr = [f for f in gut if s.kl[f] == f]; print("Vertreter Folgen", len(fr))
nach = {}
for f in fr:
    L = []
    for d in range(m):
        k = kosten(np.array([f]), d, gut)[0]; L += [(d, h) for h in gut[k == 0]]
    nach[f] = L
print("Nachbarn mit Kosten 0:", sorted(len(v) for v in nach.values())[::-1][:20])
drei = set(); zt = 0
def kanon3(t):
    """t: Liste von (g,f) mit f relativ; Bild unter Drehung, Spiegelung, Seitentausch"""
    best = None
    for sp in (0, 1):
        u = [((1 - g) % m, int(s.revf[f])) if sp else (g, int(f)) for g, f in t]
        for pi in itertools.permutations(range(3)):
            pi = np.array(pi); w = [(g, int(pi[s.dig[f]] @ (3 ** np.arange(m)))) for g, f in u]
            for r in range(m):
                k = tuple(sorted(((g + r) % m, f) for g, f in w)); best = k if best is None or k < best else best
    return best
for f in fr:
    L = nach[f]
    for a in range(len(L)):
        d1, h1 = L[a]
        for b in range(a + 1, len(L)):
            d2, h2 = L[b]; dd = (d2 - d1) % m
            k = kosten(np.array([h1]), dd, np.array([h2]))[0, 0]
            if k == 0: zt += 1; drei.add(kanon3([(0, f), (d1, h1), (d2, h2)]))
print("Dreiecke (mit Vielfachheit)", zt, "Bahnen", len(drei), "Wert", selbst.min() / 3)
for t in sorted(drei): print("  ", " ".join(f"{g}|" + "".join(map(str, np.roll(s.dig[f], g))) for g, f in t), " relativ", " ".join(f"{g}:" + "".join(map(str, s.dig[f])) for g, f in t))
np.save(f"drei{m}.npy", np.array(sorted(drei)))
