"""K_{7,n}: Zertifikat C - lam J = P + N mit P im Raum der Einseitenfunktionen h_p(g, S_p), symmetrisch reduziert. Aufruf: lam1,lam2,.. sek mindest-EW datei"""
import os, sys
HIER = os.path.dirname(os.path.abspath(__file__)); CODE = os.path.join(HIER, ".."); sys.path[:0] = [HIER, CODE, os.path.join(HIER, "..", "m5")]
import sys, time, pickle, os
import numpy as np
lams = [float(v) for v in sys.argv[1].split(",")]; sek_ges = float(sys.argv[2]); boden = float(sys.argv[3]); datei = sys.argv[4]; m = 7; alt = sys.argv; sys.argv = ["x", str(m), "0", "1"]
exec(open(os.path.join(CODE, "suche7.py")).read().split("cache = {}")[0]); sys.argv = alt; t0 = time.time()
import dnn_sym
class Leicht:
    shape = (N, N)
    def __getitem__(self, i):
        if isinstance(i, tuple): return np.ones(1)
        return np.array([zeile(int(t)) for t in i])
    def __eq__(self, o): return np.ones(1, bool)
dnn_sym.kostenmatrix = lambda a, b: (F, Leicht(), None)
class Sym32(dnn_sym.Sym): pass
if os.path.exists("basis7.pkl"): reps, gewicht, C, BU, dims = pickle.load(open("basis7.pkl", "rb"))
else:
    sy = Sym32(m, k); reps, gewicht = sy.reps, sy.gewicht; C = sy.C.astype(np.float32); FF = np.asarray(F)[np.arange(N) % nf].astype(int); g = np.arange(N) // nf; BU = []; dims = []
    sp = [g * 128 + ((FF == p) << np.arange(7)).sum(1) for p in range(3)]
    for d, B, Br in sy.basen:
        A = np.zeros((B[0].shape[1], 3 * 896))
        for p in range(3): np.add.at(A.T, 896 * p + sp[p], np.asarray(B[0], float))
        u, s, _ = np.linalg.svd(A, full_matrices=False); U = u[:, s > 1e-8 * max(1, s.max())]; dims.append((d, B[0].shape[1], U.shape[1]))
        if U.shape[1]: BU.append((d, [(b @ U).astype(np.float32) for b in B], [(b[reps] @ U).astype(np.float32) for b in B]))
    pickle.dump((reps, gewicht, C, BU, dims), open("basis7.pkl", "wb"), protocol=4)
print("Bahnen", len(reps), "Bloecke (Grad, voll, einseitig)", dims, round(time.time() - t0), "s", flush=True)
w = gewicht.astype(np.float32)[:, None]
def bl(X):
    out = []
    for d, B, Br in BU:
        M = sum((br * w).T @ (X @ b) for b, br in zip(B, Br)) / d; out.append((M + M.T) / 2)
    return out
def zur(Y):
    X = np.zeros_like(C)
    for (d, B, Br), M in zip(BU, Y):
        for b, br in zip(B, Br): X += (br @ M) @ b.T
    return X
rand = float(sys.argv[5]); P = np.zeros_like(C); L = P.copy(); tau = np.float32(1.6)
if os.path.exists(datei): z = np.load(datei); P, L = z["P"], z["L"]
for lam in lams:
    W0 = C - np.float32(lam); it = 0; t1 = time.time()
    while True:
        it += 1; NN = np.maximum(rand, W0 - P - L); Y = []; rg = 0; sp = 0
        for (d, _, _), M in zip(BU, bl(W0 - NN - L)): e, Q = np.linalg.eigh(M.astype(float)); e = np.maximum(e - boden, 0); rg += d * int((e > 0).sum()); sp += d * e.sum(); Y.append(((Q * e) @ Q.T).astype(np.float32))
        P = zur(Y); D = P + NN - W0; L += tau * D
        if it % 20 == 0 or time.time() - t1 > sek_ges:
            print(f"lam {lam} it {it} {time.time()-t1:.0f}s |D| {np.abs(D).max():.1e} kleinstes N {(W0 - P).min():.2e} Rang {rg} Spur {sp:.1f} |L| {np.abs(L).max():.2e}", flush=True)
            if np.abs(D).max() < 2e-5 or time.time() - t1 > sek_ges: break
    np.savez(datei, N=NN, lam=lam, reps=reps, P=P, L=L)
