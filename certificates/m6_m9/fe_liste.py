"""Kostenmatrix der Listen eines Zertifikats (ZertB mit listen) als FE-Datei fuer c2s.py. Aufruf: zert.pkl endung   -> FE{m}_{I,II}{endung}.npz"""
import sys, pickle, numpy as np, __main__
import rundeb; __main__.ZertB = rundeb.ZertB
from bordad import *
z = pickle.load(open(sys.argv[1], "rb")); end = sys.argv[2]; m = z.m; s = BA(m, laut=False); r = s.r; k = m // 3
def paar(g, f, h, e):
    d = (h - g) % m; n = len(e); F = np.full(n, f, np.int32); e = np.asarray(e, np.int32)
    if d == 0: return np.minimum(r.cwert(np.zeros(n, np.int32), F, e), r.cwert(np.zeros(n, np.int32), e, F))
    return r.cwert(np.full(n, d, np.int32), F, e) if d <= m // 2 else r.cwert(np.full(n, m - d, np.int32), e, F)
st = lambda g, f: f"{g}|" + "".join(str(int(r.dig[f][(i - g) % m])) for i in range(m))
for name in ("I", "II"):
    L = [(d, f) for d, f, _ in z.listen[name]]; g = np.array([x[0] for x in L]); f = np.array([x[1] for x in L]); N = len(L); M = np.zeros((N, N), int)
    for i in range(N):
        for h in np.unique(g): w = np.flatnonzero(g == h); M[i, w] = paar(L[i][0], L[i][1], int(h), f[w])
    assert (M == M.T).all(); np.savez(f"FE{m}_{name}{end}.npz", M=M, L=np.array([st(*x) for x in L]), g=g, f=f); alt = np.load(f"FE{m}_{name}.npz"); a = set(zip(alt["g"].tolist(), alt["f"].tolist())); print(name, N, "neu:", [(st(*x), int(paar(0, x[1], 0, [x[1]])[0])) for x in L if x not in a], "Luecken", {int(h): int((g == h).sum()) for h in np.unique(g)})
