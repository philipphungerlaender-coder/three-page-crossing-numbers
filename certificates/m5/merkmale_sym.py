"""Symmetrische Zertifikate (Fall 1 fuer m=5, m=7): aus den Bloecken T- und S-Merkmale auf Einseitentypen gewinnen, runden, Lean-Merkmale bilden.
T: pages (v,v,v).  S: (phi,-phi,0) mit Gewicht 3 und (phi,phi,-2phi) mit Gewicht 1 (gemeinsamer Faktor)."""
import os, sys
HIER = os.path.dirname(os.path.abspath(__file__)); CODE = os.path.join(HIER, ".."); sys.path[:0] = [HIER, CODE]
import numpy as np
def einseiten_index(F, g, m): return [g * 2 ** m + ((F == p) << np.arange(m)).sum(1) for p in range(3)]
class Zerleger:
    """Kleinste Quadrate: N-Vektor V -> Einseitenfunktion (v bzw. phi)."""
    def __init__(self, F, g, m):
        self.m = m; self.sp = einseiten_index(F, g, m); self.n1 = m * 2 ** m; N = len(F); import scipy.sparse as sp
        E = [sp.csr_matrix((np.ones(N), (np.arange(N), s)), (N, self.n1)) for s in self.sp]; self.E = E
        A = (E[0] + E[1] + E[2]).toarray() if N < 2e4 else None; self.At = E[0] + E[1] + E[2]; self.A0 = E[0] - E[1]; self.A1 = E[0] + E[1] - 2 * E[2]
        self.Gt = np.linalg.pinv((self.At.T @ self.At).toarray(), rcond=1e-10, hermitian=True); S = np.vstack; self.Gs = np.linalg.pinv((self.A0.T @ self.A0).toarray(), rcond=1e-10, hermitian=True)
    def T(self, V): v = self.Gt @ (self.At.T @ V); return v, np.abs(self.At @ v - V).max()
    def S(self, V0): v = self.Gs @ (self.A0.T @ V0); return v, np.abs(self.A0 @ v - V0).max()
def pack(tab, w): return sum(int(x) << (w * i) for i, x in enumerate(tab))
