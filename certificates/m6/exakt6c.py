"""Schritt 3: psi exakt (Vielfache von 2^-(b+1)), netter Teil P_nett = Summe G^+ psi_x psi_y als Einseiten-Formen T, S (exakt), Rest numerisch faktorisieren, runden, auf den Einseiten-Typen der Optimalloesungen zu 0 eichen."""
import os, sys
HIER = os.path.dirname(os.path.abspath(__file__)); CODE = os.path.join(HIER, ".."); sys.path[:0] = [HIER, CODE]
from gramtest import *
from fractions import Fraction as Fr
import pickle as pk, flint
b = int(sys.argv[1]) if len(sys.argv) > 1 else 8
zeil, pv, fr = pk.load(open("exakt6b.pkl", "rb")); d, U, X0, x1 = pk.load(open("exakt6a.pkl", "rb")); z = np.load("g4.npz"); P = z["P"]
i0 = pos[X0]; psi = P[i0]                                    # numerische Zeile
Um = np.zeros((N, 1152)); 
for p in range(3): Um[np.arange(N), U[:, p]] = 1
w0 = np.linalg.lstsq(Um, psi, rcond=None)[0]; print("Anpassung", np.abs(Um @ w0 - psi).max())
# freie Unbekannte runden, Pivots exakt
Bn = 2 ** b; w = [None] * 1153; w[1152] = Fr(-1)
for j in fr: w[j] = Fr(int(round(w0[j] * Bn)), Bn)
for (zl, p) in zip(zeil, pv):
    s = Fr(0)
    for j, c in zl:
        s += (c if j == 1152 else -c * w[j])
    w[p] = s
w = w[:1152]; print("Nenner", {x.denominator for x in w}, "Abweichung von der numerischen Loesung", max(abs(float(x) - y) for x, y in zip(w, w0)))
w2 = np.array([int(x * 2 * Bn) for x in w], dtype=object); psix = np.array([sum(w2[U[t, p]] for p in range(3)) for t in range(N)], dtype=object)
print("psi exakt gegen numerisch", max(abs(float(v) / (2 * Bn) - y) for v, y in zip(psix, psi)))
# Gleichungen exakt pruefen
assert all(sum(c * w[s] for s, c in r) == v for r, v in d.items()); print("alle", len(d), "Gleichungen exakt erfuellt")
pk.dump((w, b), open("exakt6c_w.pkl", "wb"))
