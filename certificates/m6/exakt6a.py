"""Schritt 1: exakte Merkmalsfunktion psi = P(x0,.) mit x0 = 0|001122 als Seitentabellen w_p(h,T). Lineares System ueber Q; sammelt alle Gleichungen."""
import os, sys
HIER = os.path.dirname(os.path.abspath(__file__)); CODE = os.path.join(HIER, ".."); sys.path[:0] = [HIER, CODE]
from gramtest import *
from fractions import Fraction as Fr
import flint
z = np.load("gnett.npz"); Gm, kk = z["G"], [tuple(k) for k in z["kl"]]
g = np.arange(N) // 729; Fm = F[np.arange(N) % 729].astype(int); U = np.stack([p * 384 + g * 64 + ((Fm == p) << np.arange(6)).sum(1) for p in range(3)], 1)   # Spalten der Unbekannten w
C = sy.Cvoll.astype(int); C0 = np.minimum(C[X0], C[[y for y in kl[X0] if y != X0][0]]); x1 = [y for y in kl[X0] if y != X0][0]
rows, rhs = [], []
def dazu(spalten, werte, b):
    d = {}
    for s, w in zip(spalten, werte): d[s] = d.get(s, 0) + w
    rows.append(tuple(sorted((s, w) for s, w in d.items() if w != 0))); rhs.append(b)
i0 = kk.index(kl[X0])
for y in A.opt: dazu(U[y], [1] * 3, Fr(Gm[i0, kk.index(kl[y])]))
tri = np.load(os.path.join(HIER, "opt6.npz"))["tri"]; Zp = set()
for t in tri:
    if X0 in t or x1 in t:
        x = X0 if X0 in t else x1; su = C[t].sum(0); 
        for t0 in np.flatnonzero(su == 3): Zp.add((x, int(t0)))
for x, t0 in Zp: dazu(U[t0], [1] * 3, Fr(int(C[x, t0]) - 1))
# Invarianz unter dem Stabilisator der Klasse und Summen ueber Kernvektoren der Gram-Matrix
stab = [q for q in Gr if q[X0] in kl[X0]]; print("Stabilisator", len(stab), "Pflichtpaare", len(Zp))
for q in stab:
    if (q == np.arange(N)).all(): continue
    for t in range(N):
        if q[t] > t: dazu(list(U[t]) + list(U[q[t]]), [1] * 3 + [-1] * 3, Fr(0))
rep = {}
for q in Gr: rep.setdefault(kk.index(kl[q[X0]]), q)          # Gruppenelement: x0-Klasse -> Klasse k
inv = {k: np.argsort(q) for k, q in rep.items()}
K = flint.fmpq_mat(36, 36, [flint.fmpq(int(round(4 * v)), 4) for v in Gm.ravel()]); R, rk = K.rref(); print("Rang Gram", rk); piv = []
for i in range(rk): piv.append(next(j for j in range(36) if R[i, j] != 0))
fr = [j for j in range(36) if j not in piv]; kern = []
for f in fr:
    v = [Fr(0)] * 36; v[f] = Fr(1)
    for i, p in enumerate(piv): v[p] = -Fr(int(R[i, f].p), int(R[i, f].q))
    m = np.lcm.reduce([x.denominator for x in v]); kern.append([int(x * int(m)) for x in v])
print("Kernvektoren", len(kern), "Eintraege", sorted({x for v in kern for x in v}))
for v in kern:
    for t in range(N):
        sp_, we = [], []
        for k, c in enumerate(v):
            if c: sp_ += list(U[inv[k][t]]); we += [c] * 3
        dazu(sp_, we, Fr(0))
d = {}
for r, b in zip(rows, rhs):
    if not r: assert b == 0; continue
    assert d.get(r, b) == b, "Widerspruch"; d[r] = b
print("Gleichungen", len(rows), "verschieden", len(d)); import pickle as pk; pk.dump((d, U, X0, x1), open("exakt6a.pkl", "wb"))
