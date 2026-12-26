"""Geometrie der optimalen Loesungen fuer m = 8 (exakt, ganzzahlig). Typ = (g, f), f als Folge von 8 Ziffern relativ zur Luecke g."""
import itertools, numpy as np, os, sys
M_ = 8; N2 = 256; N3 = 3 ** 8; POT = 3 ** np.arange(8)
B = (np.arange(N2)[:, None] >> np.arange(8)) & 1
DIG = (np.arange(N3)[:, None] // POT) % 3
MSK = np.stack([((DIG == p) << np.arange(8)).sum(1) for p in range(3)], 1)
REVF = DIG[:, ::-1] @ POT
REV = (B[:, ::-1] << np.arange(8)).sum(1)
def Xd(d):
    X = np.zeros((8, 8), np.int64)
    for i in range(8):
        for jj in range(8):
            j = (d + jj) % 8
            if i != j and ((i >= d) != (j < i)): X[i, jj] = 1
    return X
CD = np.stack([B @ Xd(d) @ B.T for d in range(8)])          # Kreuzungen zweier Einseitentypen, Abstand d = 0..7
def cw(d, f, h): return sum(CD[d][MSK[f, p], MSK[h, p]] for p in range(3))
def co(s, t):
    """kleinste Zahl der Kreuzungen zweier Knoten"""
    d = (t[0] - s[0]) % 8
    return min(cw(0, s[1], t[1]), cw(0, t[1], s[1])) if d == 0 else cw(d, s[1], t[1])
PERM = [np.array(p) for p in itertools.permutations(range(3))]
def perm(p, f): return p[DIG[f]] @ POT
fo = lambda f: "".join(map(str, DIG[f]))
fn = lambda s: int(np.array([int(c) for c in s]) @ POT)
def tripel():
    """alle optimalen Tripel (alle Bilder), als sortierte Tupel von Typen"""
    T = set()
    for t in np.load("drei8.npy").tolist():
        for sp in (0, 1):
            u = [((1 - g) % 8, int(REVF[f])) if sp else (g, int(f)) for g, f in t]
            for pi in PERM:
                w = [(g, int(perm(pi, f))) for g, f in u]
                for r in range(8): T.add(tuple(sorted(((g + r) % 8, f) for g, f in w)))
    return sorted(T)
