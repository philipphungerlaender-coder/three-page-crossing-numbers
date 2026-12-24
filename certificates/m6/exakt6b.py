"""Schritt 2: unabhaengige Gleichungen modulo p waehlen, exakte Zeilenstufenform ueber Q, freie Unbekannte aus der numerischen Loesung runden."""
import os, sys
HIER = os.path.dirname(os.path.abspath(__file__)); CODE = os.path.join(HIER, ".."); sys.path[:0] = [HIER, CODE]
import pickle, numpy as np, time, flint
from fractions import Fraction as Fr
d, U, X0, x1 = pickle.load(open("exakt6a.pkl", "rb")); p = 2**31 - 1; zeilen = list(d.items()); m = len(zeilen); A = np.zeros((m, 1153), np.int64)
for i, (r, b) in enumerate(zeilen):
    for s, w in r: A[i, s] = w % p
    A[i, 1152] = b.numerator * pow(b.denominator, -1, p) % p
t0 = time.time(); B = A.copy(); zi = np.arange(m); piv = []; r = 0
for c in range(1153):
    nz = np.flatnonzero(B[r:, c]); 
    if len(nz) == 0: continue
    j = r + nz[0]; B[[r, j]] = B[[j, r]]; zi[[r, j]] = zi[[j, r]]; inv = pow(int(B[r, c]), -1, p); B[r] = B[r] * inv % p; nz = r + 1 + np.flatnonzero(B[r + 1:, c])
    if len(nz): B[nz] = (B[nz] - B[nz, c][:, None] * B[r][None, :]) % p
    piv.append(c); r += 1
    if r == m: break
print("Rang", r, "letzte Spalte Pivot (dann unloesbar):", 1152 in piv, round(time.time() - t0, 1), "s", flush=True)
ind = zi[:r]; pickle.dump((ind, piv), open("exakt6b_ind.pkl", "wb"))
M = flint.fmpq_mat(r, 1153)
for a, i in enumerate(ind):
    row, b = zeilen[i]
    for s, w in row: M[a, s] = flint.fmpq(int(w))
    M[a, 1152] = flint.fmpq(b.numerator, b.denominator)
t0 = time.time(); R, rk = M.rref(); print("exakt", rk, round(time.time() - t0, 1), "s"); pv = []; 
for i in range(rk): pv.append(next(j for j in range(1153) if R[i, j] != 0))
fr = [j for j in range(1152) if j not in set(pv)]; nen = sorted({int(R[i, j].q) for i in range(rk) for j in fr + [1152]}); print("Pivots", len(pv), "frei", len(fr), "Nenner", nen[:20], "groesste Zaehler", max(abs(int(R[i, j].p)) for i in range(rk) for j in fr + [1152]))
pickle.dump(([[ (j, Fr(int(R[i, j].p), int(R[i, j].q))) for j in fr + [1152] if R[i, j] != 0] for i in range(rk)], pv, fr), open("exakt6b.pkl", "wb"))
