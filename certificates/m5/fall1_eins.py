"""K_{5,n}, Fall 1: Typen ausserhalb der Bahn O von 0|00112. C - lam >= P (eintragsweise auf Paaren ausserhalb O), P im Einseitenraum, symmetrisch reduziert.
Aufruf: lam sek mu rand datei"""
import os, sys
HIER = os.path.dirname(os.path.abspath(__file__)); CODE = os.path.join(HIER, ".."); sys.path[:0] = [HIER, CODE]
import sys, time, os
import numpy as np

from dnn_sym import Sym
lam, sek, mu, rand = map(float, sys.argv[1:5]); datei = sys.argv[5]; m = 5
sy = Sym(5, 3); N = sy.N; nf = 243; F = sy.F[np.arange(N) % nf].astype(int); g = np.arange(N) // nf; klein = np.array(list(sy.G.values())).min(0)
t = 0 * nf + int("00112", 3); raus = klein == klein[t]; frei = raus[sy.reps][:, None] | raus[None, :]
Phi = []
for p in range(3): S = ((F == p) << np.arange(5)).sum(1); A = np.zeros((N, 160)); A[np.arange(N), g * 32 + S] = 1; Phi.append(A)
Phi = np.hstack(Phi); BU = []
for d, B, Br in sy.basen:
    A = B[0].T @ Phi; u, s, _ = np.linalg.svd(A, full_matrices=False); U = u[:, s > 1e-8 * max(1, s.max())]
    if U.shape[1]: BU.append((d, [b @ U for b in B], [b[sy.reps] @ U for b in B]))
gew = sy.gewicht[:, None]; print("Bahnen", len(sy.reps), "O", int(raus.sum()), "Bloecke", [(d, B[0].shape[1]) for d, B, _ in BU], flush=True)
def bl(X):
    out = []
    for d, B, Br in BU: M = sum((br * gew).T @ (X @ b) for b, br in zip(B, Br)) / d; out.append((M + M.T) / 2)
    return out
def zur(Y):
    X = np.zeros((len(sy.reps), N))
    for (d, B, Br), M in zip(BU, Y):
        for b, br in zip(B, Br): X += (br @ M) @ b.T
    return X
W0 = sy.C - lam; P = np.zeros_like(W0); L = P.copy(); tau = 1.6; t0 = time.time(); it = 0
if os.path.exists(datei): z = np.load(datei); P, L = z["P"], z["L"]
while True:
    it += 1; V = W0 - P - L; NN = np.where(frei, V, np.maximum(V, rand)); Y = []; ra = []; sp = 0
    for (d, _, _), M in zip(BU, bl(W0 - NN - L)): e, Q = np.linalg.eigh(M); e = np.maximum(e - mu, 0); ra.append(int((e > 1e-7).sum())); sp += d * e.sum(); Y.append((Q * e) @ Q.T)
    P = zur(Y); D = P + NN - W0; L += tau * D; res = np.abs(D).max()
    if it % 500 == 0 or time.time() - t0 > sek or res < 1e-10:
        print(f"  it {it} {time.time()-t0:.0f}s |D| {res:.1e} kl. N {(W0 - P)[~frei].min():.5f} Spur {sp:.2f} Rang {sum(d * r for (d, _, _), r in zip(BU, ra))} {ra}", flush=True)
        if res < 1e-10 or time.time() - t0 > sek: break
np.savez(datei, P=P, L=L, reps=sy.reps, lam=lam)
