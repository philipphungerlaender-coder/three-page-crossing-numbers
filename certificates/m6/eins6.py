"""Zertifikat fuer K_{6,n} im Raum der Seitenfunktionen h_p(g,S_p): Zusatzbedingungen (Komponenten orthogonal), kleine Spur, Abstand von N zu 0."""
import os, sys
HIER = os.path.dirname(os.path.abspath(__file__)); CODE = os.path.join(HIER, ".."); sys.path[:0] = [HIER, CODE]
import sys, time, pickle
import numpy as np

from sechs import Eng
class Eins:
    def __init__(self):
        self.E = E = Eng(); self.sy = sy = E.sy; N = sy.N; self.F = F = sy.F[np.arange(N) % 729].astype(int); self.g = g = np.arange(N) // 729; Phi = []
        for p in range(3):
            S = ((F == p) << np.arange(6)).sum(1); A = np.zeros((N, 384)); A[np.arange(N), g * 64 + S] = 1; Phi.append(A)
        Phi = np.hstack(Phi); self.U = []
        for (deg, B, Br), U in zip(sy.basen, E.U):
            A = B[0].T @ Phi; u, s, _ = np.linalg.svd(A, full_matrices=False); A = u[:, s > 1e-8 * max(1, s.max())]; K = B[0].T @ E.V; W = A.T @ K; uu, ss, _ = np.linalg.svd(W, full_matrices=True); r = int((ss > 1e-5 * max(1, ss.max())).sum()) if len(ss) else 0; self.U.append(A @ uu[:, r:])
        z = np.load(os.path.join(HIER, "opt6b.npz")); self.opt, self.ko = z["opt"], z["ko"]; self.fest = np.zeros((len(sy.reps), N), bool); pos = {r: i for i, r in enumerate(sy.reps)}
        for a, x in enumerate(self.opt):
            if x in pos: self.fest[pos[x], self.opt[self.ko != self.ko[a]]] = True
        # Spalten: Vertreter unter den Optimaltypen sind nur Zeilen; zusaetzlich Zeilen anderer Vertreter unveraendert
        # Kernbasis mit reduzierter Groesse: Bloecke direkt im kleinen Raum
        self.BU = [([b @ U for b in B] if False else [B[0] @ U] + [b @ U for b in B[1:]], [b[sy.reps] @ U for b in B]) for (d, B, _), U in zip(sy.basen, self.U)]
        self.gew = sy.gewicht[:, None]
    def bl(self, X): 
        out = []
        for (d, _, _), (B, Br) in zip(self.sy.basen, self.BU):
            M = sum((br * self.gew).T @ (X @ b) for b, br in zip(B, Br)) / d; out.append((M + M.T) / 2)
        return out
    def zur(self, Y):
        X = np.zeros((len(self.sy.reps), self.sy.N))
        for (d, _, _), (B, Br), M in zip(self.sy.basen, self.BU, Y):
            if M.shape[0] == 0: continue
            for b, br in zip(B, Br): X += (br @ M) @ b.T
        return X
    def loese(self, ortho=False, rand=0.0, delta=0.0, mu=0.0, sek=120, tau=1.6, start=None, tol=1e-9, takt=100):
        sy = self.sy; W0 = sy.C - 1.0; P = np.zeros_like(W0); L = P.copy()
        if start: P, L = [a.copy() for a in start]
        t0 = time.time(); it = 0; f = self.fest if ortho else np.zeros_like(self.fest); null = self.E.null & ~f; un = np.where(null, 0.0, rand)
        while True:
            it += 1; NN = np.maximum(un, W0 - P - L); NN[null] = 0; NN[f] = W0[f]; Y = []; ra = []; sp = 0
            for (d, _, _), M in zip(sy.basen, self.bl(W0 - NN - L)):
                if M.shape[0] == 0: Y.append(M); ra.append(0); continue
                w, Q = np.linalg.eigh(M); w = np.maximum(w - mu, delta); ra.append(int((w > max(1.01 * delta, 1e-7)).sum())); sp += d * w.sum(); Y.append((Q * w) @ Q.T)
            P = self.zur(Y); D = P + NN - W0; L += tau * D; res = np.abs(D).max()
            if it % takt == 0 or time.time() - t0 > sek or res < tol:
                Nn = W0 - P; print(f"  it {it} {time.time()-t0:.0f}s |D| {res:.1e} kleinstes freies N {Nn[~null & ~f].min():.5f} Spur {sp:.2f} Rang {sum(d*r for (d,_,_),r in zip(sy.basen, ra))} {ra}", flush=True)
                if res < tol or time.time() - t0 > sek: break
        self.Y = Y; self.st = (P, L); return P, NN, res
if __name__ == "__main__":
    A = Eins(); print("Dimension", [u.shape[1] for u in A.U], "feste Eintraege", int(A.fest.sum()), "kollidiert mit Pflichtnullen", int((A.fest & A.E.null & (A.sy.C != 1)).sum()), flush=True); pickle.dump(A, open("eins6.pkl", "wb"), protocol=4)
    A.loese(ortho=True, delta=1e-5, sek=float(sys.argv[1])); np.savez("eins6_o.npz", P=A.st[0], L=A.st[1])
