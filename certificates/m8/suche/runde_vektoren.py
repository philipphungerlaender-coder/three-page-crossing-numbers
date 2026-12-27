"""Rundet die Vektoren aus vektoren_p_10.npz (p = 0, 1, 2) und prueft exakt; schreibt K8/Vectors.lean.  Aufruf: runde_vektoren.py 12 [Zieldatei]"""
import numpy as np, sys
from typ8 import *
sb = int(sys.argv[1]); s = 2 ** sb; K = s * s; o = 4 * s; CXA = {}; erg = []; r = 10
for p in range(3):
    G = [t for t in F if t not in TEILE[p]]; x = np.load("vektoren_%d_10.npz" % p)["x"]; ns, nx = len(G), len(F1); V = x[:ns * r].reshape(ns, r); U = x[ns * r + ns:ns * r + ns + nx * r].reshape(nx, r)
    ew, Q = np.linalg.eigh(V.T @ V + U.T @ U); Q = Q[:, ::-1]; V, U = V @ Q, U @ Q; Vi, Ui = np.rint(V * s).astype(np.int64), np.rint(U * s).astype(np.int64); C = cmat(G, G); CT = cmat(G, G).T; C = np.minimum(C, CT); CX = cmat(F1, G)
    # beide Reihenfolgen in derselben Luecke sind in cmat schon beruecksichtigt (kleinere Zahl)
    D = int((Vi @ Vi.T + 7 * K - 3 * K * C).max()); nv = (Vi * Vi).sum(1); B = int((nv[None] + 2 * Ui @ Vi.T - 6 * K * CX).max()); Qm = int((Ui * Ui).sum(1).max()); erg.append((G, Vi, Ui, D, B, Qm)); print("Teil", p, "D/K %.5f B/K %.5f Q/K %.4f" % (D / K, B / K, Qm / K), "groesste Werte", abs(Vi).max(), abs(Ui).max(), "Rang", r, "Eigenwerte", np.round(ew[::-1], 1))
D, B, Qm = max(0, *[e[3] for e in erg]), max(0, *[e[4] for e in erg]), max(e[5] for e in erg); print("D, B, Q", D, B, Qm)
for a in (7, 20, 30, 36, 37, 38, 45, 60): print(a, "6E >= %.3f" % ((14 * K - Qm - D * (a * a - a) - B * a) / K))
if len(sys.argv) > 2:
    assert o > max(max(abs(e[1]).max(), abs(e[2]).max()) for e in erg); T = ['''import BookCrossing.Cyclic.One
import BookCrossing.K8.Short
/-!
Vectors for lists of types in which all types except for one belong to the short list `F`.

* `near`: for every distance the types with 7 or 8 crossings with a triple of the base cluster (and the other types of the short list), given by the index of the page function; the number of crossings plus the second number is at least 9.
* `VA p`: for every distance the types of the short list outside the part `p` of the base cluster, with their vectors.
* `XA p`: for every distance the types with 8 crossings, with their vectors.
-/
namespace BookCrossing.K8
set_option maxRecDepth 20000
open BookCrossing.Cyclic
/-- scale, shift and dimension of the vectors, and the error terms -/
def NK : NC := ⟨%d, %d, %d, %d, %d, %d, 0, 0, 0⟩''' % (K, o, r, D, Qm, B)]
    nah = {d: [] for d in range(8)}
    for d, c in F: nah[d].append((c, 2))
    for d, c in F1: nah[d].append((c, 1))
    T.append("def near : List (List (Nat × Nat)) := [" + ",\n  ".join("[" + ", ".join("(%d, %d)" % z for z in sorted(nah[d])) + "]" for d in range(8)) + "]")
    def liste(name, typen, W):
        z = {d: [] for d in range(8)}
        for (d, c), w in sorted(zip(typen, W.tolist()), key=lambda q: q[0]): y = [a + o for a in w]; z[d].append("⟨%d, %d, %d, [%s]⟩" % (c, sum(y), sum(a * a for a in w), ", ".join(map(str, y))))
        T.append("def %s : List (List NX) := [" % name + ",\n  ".join("[" + ",\n    ".join(z[d]) + "]" for d in range(8)) + "]")
    for p, (G, Vi, Ui, _, _, _) in enumerate(erg): liste("V%d" % p, G, Vi); liste("U%d" % p, F1, Ui)
    T.append("def VA (p : Nat) : List (List NX) := [V0, V1, V2].getD p []\ndef XA (p : Nat) : List (List NX) := [U0, U1, U2].getD p []\nend BookCrossing.K8"); open(sys.argv[2], "w").write("\n".join(T) + "\n"); import os; print("Datei", os.path.getsize(sys.argv[2]))
