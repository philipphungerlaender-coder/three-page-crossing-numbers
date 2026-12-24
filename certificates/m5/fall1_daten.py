"""Fall 1: Merkmale aus f1a.npz gewinnen, ganzzahlig runden, exakt pruefen (C0 in beiden Reihenfolgen), Lean-Daten als pickle."""
import os, sys
HIER = os.path.dirname(os.path.abspath(__file__)); CODE = os.path.join(HIER, ".."); sys.path[:0] = [HIER, CODE]
import sys, pickle
import numpy as np

from dnn_sym import Sym
from typen import kostenmatrix
from merkmale_sym import *
m = 5; sy = Sym(5, 3); N = sy.N; nf = 243; F = sy.F[np.arange(N) % nf].astype(int); g = np.arange(N) // nf; klein = np.array(list(sy.G.values())).min(0); t = int("00112", 3); O = klein == klein[t]
z = np.load("f1a.npz"); X = z["P"]; gew = sy.gewicht[:, None]; ze = Zerleger(F, g, m); D1 = [1, 1, 2, 2]; feat = []
irD = [0, 1, 2, 3]; Phi = np.zeros((N, 480))
for p, s in enumerate(ze.sp): Phi[np.arange(N), 160 * p + s] = 1
for nr, (d, B, Br) in enumerate(sy.basen):
    s3 = nr % 3; dd = d // (2 if s3 == 2 else 1)                          # Reihenfolge: je D-Darstellung trivial, sgn, std
    M = sum((br * gew).T @ (X @ b) for b, br in zip(B, Br)) / d; M = (M + M.T) / 2; e, Q = np.linalg.eigh(M)
    for k in np.flatnonzero(e > 1e-6)[::-1]:
        assert s3 != 1
        for a in range(dd):
            if s3 == 0: v, r = ze.T(B[a] @ Q[:, k]); feat.append(("T", e[k], v))
            else:
                fl = [B[i] @ Q[:, k] for i in range(d)]                     # Partnerfunktionen: welche ist die (phi0-phi1)-Komponente?
                V0 = fl[2 * a]; v, r = ze.S(V0)
                feat.append(("S", e[k], v))
            assert r < 1e-8, (nr, s3, k, a, r)
print("Merkmale", len(feat), [f[0] for f in feat].count("T"), "T,", [f[0] for f in feat].count("S"), "S")
# Kontrolle: P aus den Merkmalen
E = ze.E; P = np.zeros((N, N))
for art, e, v in feat:
    x = [np.asarray(Ep @ v) for Ep in E]
    if art == "T": s = x[0] + x[1] + x[2]; P += e * np.outer(s, s)
    else: a, b = x[0] - x[1], x[0] + x[1] - 2 * x[2]; P += e * (np.outer(a, a) + np.outer(b, b) / 3)
print("Abweichung von P", np.abs(P[sy.reps] - X).max()); pickle.dump((feat, O, F, g), open("fall1_merkmale.pkl", "wb"))
