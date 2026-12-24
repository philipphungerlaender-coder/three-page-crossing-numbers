"""Schritt 6: alles ganzzahlig. M * (C - 1) >= Summe c_k Psi_k Psi_k + Summe e_l Summe_{a<b} (phi_a - phi_b)(phi_a - phi_b). Exakte Pruefung ueber alle Paare, auch mit linearer Lage (7 Luecken, b_p < b_q)."""
import os, sys
HIER = os.path.dirname(os.path.abspath(__file__)); CODE = os.path.join(HIER, ".."); sys.path[:0] = [HIER, CODE]
import sys, pickle as pk, itertools, numpy as np
from math import lcm, gcd
from fractions import Fraction as Fr
b, bg = int(sys.argv[1]), int(sys.argv[2]); sys.argv = sys.argv[:1]
src = open("exakt6e.py").read().replace('bg = int(sys.argv[1]) if len(sys.argv) > 1 else 10; ', '').replace('exec(open("exakt6d.py").read().split("# T-Teil:")[0])', 'exec(open("exakt6d.py").read().split("# T-Teil:")[0].replace("bg = int(sys.argv[1]) if len(sys.argv) > 1 else 10", ""))')
exec(src.split("C = sy.Cvoll.astype(float)")[0])
L_, Gq_, ind_ = pk.load(open("exakt6d.pkl", "rb"))
omi = Wi.sum(0); T_, S_ = [], []                            # (Gewicht als Bruch, ganzzahlige Tabelle)
for x, y in ((0, 2), (1, 3)):
    T_.append((Fr(1, 18 * s2 ** 2), omi[zurueck[x]] - omi[zurueck[y]])); T_.append((Fr(3, 18 * s2 ** 2), omi[zurueck[x]] + omi[zurueck[y]]))
basei = np.stack([Wi[i][zurueck[r]] for r in range(6) for i in range(3)])
for c, v in L_:
    q = lcm(*[x.denominator for x in v]); vi = np.array([int(x * q) for x in v], np.int64); S_.append((c / Fr(q * q) / 3 / s2 ** 2, vi @ basei))
for f in FTi: T_.append((Fr(1, 4 ** bg), f))
for f in FSi: S_.append((Fr(1, 3 * 4 ** bg), f))
def kuerz(l):
    o = []
    for c, v in l:
        t = int(np.gcd.reduce(np.abs(v))); o.append((c * t * t, v // t))
    return o
T_, S_ = kuerz(T_), kuerz(S_)
# Eichung: T-Tabellen: Wert bei S = leer je Luecke bleibt; S-Tabellen: Wert bei leer auf 0 schieben ist erlaubt (Konstante je Luecke)
S_ = [(c, v - v[(np.arange(384) // 64) * 64]) for c, v in S_]
M = lcm(*[c.denominator for c, _ in T_ + S_]); cT = [int(c * M) for c, _ in T_]; cS = [int(c * M) for c, _ in S_]; g0 = np.gcd.reduce(np.array([M] + cT + cS, dtype=object)); M //= g0; cT = [c // g0 for c in cT]; cS = [c // g0 for c in cS]
vT = np.stack([v for _, v in T_]); vS = np.stack([v for _, v in S_]); print("M", M, "Bits", M.bit_length(), "Merkmale T", len(cT), "S", len(cS), "groesste Eintraege", np.abs(vT).max(), np.abs(vS).max(), "Gewichte", max(cT), max(cS))
X = np.stack([sum(v[Us[:, q]] for q in range(3)) for v in vT]).astype(float); Y = np.stack([v[Us[:, a]] - v[Us[:, c]] for v in vS for a, c in ((0, 1), (0, 2), (1, 2))]).astype(float); cY = np.repeat(np.array(cS, float), 3)
PP = (X.T * np.array(cT, float)) @ X + (Y.T * cY) @ Y; assert np.abs(PP).max() < 2 ** 52 and (np.abs(X).max() ** 2 * max(cT) * len(cT)) < 2 ** 53 and (np.abs(Y).max() ** 2 * max(cS) * len(cY)) < 2 ** 53, "Genauigkeit"
Nn = M * (sy.Cvoll.astype(float) - 1) - PP; print("kleinstes N (ganzzahlig)", Nn.min(), "Nullen", int((Nn == 0).sum()), "naechster Wert / M", np.unique(Nn)[1] / M, "| groesstes P(t,t)/M", np.diag(PP).max() / M)
pk.dump(dict(M=M, cT=cT, cS=cS, vT=vT, vS=vS), open("zert6_ganz.pkl", "wb"))
# lineare Lage: b_p in Luecke g, b_q in Luecke h, g <= h <= 6, b_p < b_q
def K(gg, hh, i, j):
    if i == j: return False
    if i < gg: return i < j and j < gg
    return (hh <= i) != (gg <= j and j < i)
bits = np.array([[(s >> i) & 1 for i in range(6)] for s in range(64)]); FF = Fm[:729]; masken = np.stack([((FF == p) << np.arange(6)).sum(1) for p in range(3)], 1); schl = 0; mn = 9e99
for gg in range(7):
    for hh in range(gg, 7):
        Km = np.array([[K(gg, hh, i, j) for j in range(6)] for i in range(6)], float); c1 = bits @ Km @ bits.T; Cl = sum(c1[np.ix_(masken[:, p], masken[:, p])] for p in range(3)); a, c = gg % 6, hh % 6; Q = M * (Cl - 1) - PP[a * 729:(a + 1) * 729, c * 729:(c + 1) * 729]; mn = min(mn, Q.min()); schl += int((Q < 0).sum())
print("lineare Lage: 28 Lueckenpaare, kleinster Wert", mn, "verletzt", schl)
