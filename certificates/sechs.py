"""Exaktes Zertifikat fuer K_{6,n}, drei Seiten: gesucht N >= 0 (symmetrisch, invariant) mit P = C - J - N, P x = 0 fuer alle Optimalloesungen x, P >= delta sonst."""
import sys, time, itertools
import numpy as np
from dnn_sym import Sym
from typen import name
class Eng:
    def __init__(self, m=6, k=3):
        self.sy = sy = Sym(m, k); self.C = C = sy.Cvoll.astype(np.int64); N = sy.N; d = np.diag(C)
        S = np.flatnonzero(d == d.min()); Z = C[np.ix_(S, S)] == 0; tri = []
        for a in range(len(S)):
            nb = np.flatnonzero(Z[a, a + 1:]) + a + 1
            for i, b in enumerate(nb):
                for c in nb[i + 1:]:
                    if Z[b, c]: tri.append((S[a], S[b], S[c]))
        self.tri = np.array(tri); print("Typen mit kleinsten Selbstkosten", len(S), "| Dreiecke mit Kosten 0 (Wert 1):", len(tri), flush=True)
        V = np.zeros((N, len(tri)), np.float32)
        for j, t in enumerate(tri): V[list(t), j] = 1
        R = C.astype(np.float32) @ V - 3                          # 3 (C x)_k - 3 >= 0, ganzzahlig
        assert R.min() == 0; self.V = V
        null = np.zeros((len(sy.reps), N), bool)                 # erzwungene Nullen in den Vertreterzeilen
        pos = {r: i for i, r in enumerate(sy.reps)}
        for j, t in enumerate(tri):
            z = R[:, j] == 0
            for i in t:
                if i in pos: null[pos[i]] |= z                   # i im Traeger, k mit reduzierten Kosten 0
            for r in sy.reps:
                if z[r]: null[pos[r], list(t)] = True
        self.null = null; print("erzwungene Nullen in Vertreterzeilen", int(null.sum()), "von", null.size, flush=True)
        self.U = []; rk = 0
        for deg, B, Br in sy.basen:
            Kb = B[0].T @ V; u, s, _ = np.linalg.svd(Kb, full_matrices=True); r = int((s > 1e-5 * max(1, s.max())).sum()) if len(s) else 0; self.U.append(u[:, r:]); rk += deg * r
        print("Dimension des Kerns K", rk, flush=True)
    def psd(self, X, delta):
        Y = []
        for U, M in zip(self.U, self.sy.bloecke(X)):
            W = U.T @ M @ U; w, Q = np.linalg.eigh((W + W.T) / 2); H = U @ Q; Y.append((H * np.maximum(w, delta)) @ H.T)
        return self.sy.aus_bloecken(Y)
    def mineig(self, X): return min((np.linalg.eigvalsh(U.T @ M @ U)[0] for U, M in zip(self.U, self.sy.bloecke(X)) if U.shape[1]), default=0)
    def kern(self, X): return float(np.abs(X @ self.V).max())
def loese(E, lam, delta, sek, tau=1.6, start=None, pruefe=100):
    sy = E.sy; W0 = sy.C - lam; P = np.zeros_like(W0); L = P.copy()
    if start: P, L = [a.copy() for a in start]
    t0 = time.time(); it = 0
    while True:
        it += 1; NN = np.where(E.null, 0, np.maximum(0, W0 - P - L)); P = E.psd(W0 - NN - L, delta); D = P + NN - W0; L += tau * D
        if it % pruefe == 0 or time.time() - t0 > sek:
            print(f"  it {it} {time.time()-t0:.0f}s |D| {np.abs(D).max():.1e} kleinster EW {E.mineig(W0 - NN):.2e} |Px| {E.kern(W0 - NN):.1e}", flush=True)
            if np.abs(D).max() < 1e-9 or time.time() - t0 > sek: break
    return NN, P, L, np.abs(D).max()
if __name__ == "__main__":
    E = Eng(); NN, P, L, D = loese(E, 1.0, float(sys.argv[1]), float(sys.argv[2])); np.savez("sechs_stand.npz", N=NN, P=P, L=L, D=D)
