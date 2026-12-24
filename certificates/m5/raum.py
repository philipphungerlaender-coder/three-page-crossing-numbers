"""K_{5,n}, Fall 2: Typen, Kosten C, Bilder der bekannten Loesung, die t = 0|00112 enthalten, und der Raum der Funktionen auf Einseitentypen (p, g, S_p)."""
import os, sys, time
import numpy as np, scipy.linalg as sl
HIER = os.path.dirname(os.path.abspath(__file__)); CODE = os.path.join(HIER, ".."); sys.path[:0] = [HIER, CODE]
from dnn_sym import Sym
from typen import name
sy = Sym(5, 3); C = sy.Cvoll.astype(int); N = sy.N; _nr = {name(i, sy.F): i for i in range(N)}
_w = np.zeros(N, int)
for _s, _v in {"L1:02211": 33, "L1:02111": 4, "L1:02110": 26, "L1:02100": 15, "L3:22012": 1, "L3:20012": 35}.items(): _w[_nr[_s]] = _v
t = _nr["L0:00112"]; bilder = {}
for _g in sy.G.values():
    _y = np.zeros(N, int); _y[_g] = _w
    if _y[t]: bilder[tuple(_y)] = 1
bilder = np.array(list(bilder))
nf = 243; Fq = sy.F[np.arange(N) % nf].astype(int); gq = np.arange(N) // nf; LAM = 71 / 114
def einseiten(idx, m=5):
    Phi = []
    for p in range(3):
        S = ((Fq[idx] == p) << np.arange(m)).sum(1); A = np.zeros((len(idx), m * 2 ** m)); A[np.arange(len(idx)), gq[idx] * 2 ** m + S] = 1; Phi.append(A)
    return np.hstack(Phi)
def orth(A, tol=1e-9):
    u, s, _ = np.linalg.svd(A, full_matrices=False); return u[:, s > tol * s.max()]
def ohne(B, X):                                               # Teilraum von span(B) senkrecht zu den Spalten von X
    W = B.T @ X; uu, ss, _ = np.linalg.svd(W, full_matrices=True); r = int((ss > 1e-9 * max(1, ss.max())).sum()); return B @ uu[:, r:]
