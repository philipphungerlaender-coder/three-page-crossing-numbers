"""K_{7,n}: symmetrieangepasste Basis des Einseitenraums (Blockdiagonalisierung), schreibt basis7.pkl (rund 175 MB) ins Arbeitsverzeichnis. Aufruf ohne Angaben."""
import os, sys
HIER = os.path.dirname(os.path.abspath(__file__)); CODE = os.path.join(HIER, ".."); sys.path[:0] = [HIER, CODE, os.path.join(HIER, "..", "m5")]
import sys, time, pickle, os
import numpy as np
sys.argv = ["x", "7", "0", "1"]; exec(open(os.path.join(CODE, "suche7.py")).read().split("cache = {}")[0]); m = 7; t0 = time.time()
import dnn_sym
class Leicht:
    shape = (N, N)
    def __getitem__(self, i):
        if isinstance(i, tuple): return np.ones(1)
        return np.array([zeile(int(t)) for t in i])
    def __eq__(self, o): return np.ones(1, bool)
dnn_sym.kostenmatrix = lambda a, b: (F, Leicht(), None)
class Sym32(dnn_sym.Sym): pass
sy = Sym32(m, k); reps, gewicht = sy.reps, sy.gewicht; C = sy.C.astype(np.float32); FF = np.asarray(F)[np.arange(N) % nf].astype(int); g = np.arange(N) // nf; BU = []; dims = []
print("Sym", round(time.time() - t0), "s", flush=True)
sp = [g * 128 + ((FF == p) << np.arange(7)).sum(1) for p in range(3)]
for d, B, Br in sy.basen:
    A = np.zeros((B[0].shape[1], 3 * 896))
    for p in range(3): np.add.at(A.T, 896 * p + sp[p], np.asarray(B[0], float))
    u, s, _ = np.linalg.svd(A, full_matrices=False); U = u[:, s > 1e-8 * max(1, s.max())]; dims.append((d, B[0].shape[1], U.shape[1]))
    if U.shape[1]: BU.append((d, [(b @ U).astype(np.float32) for b in B], [(b[reps] @ U).astype(np.float32) for b in B]))
pickle.dump((reps, gewicht, C, BU, dims), open("basis7.pkl", "wb"), protocol=4); print(len(reps), dims, round(time.time() - t0), "s")
