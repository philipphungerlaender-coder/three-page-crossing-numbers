"""Numerical solution of low rank.

For every drawing of K_{3,4} we need  c - 1/9 - kappa * s - (quadratic forms) >= 0, where c is the density of crossings and s the square term from common.py. The sharp drawings need equality,
and the other ones get the margin DELTA. The quadratic form of the type b is R_b R_b^T with R_b orthogonal to the average flag vectors, plus a fixed multiple of some squares
(the `centres` from equations.py), which makes the exact correction in rounding.py possible. Gauss-Newton method with damping; the linear systems are solved with conjugate gradients.

    python3 solve.py OUT [--start FILE] [--steps 100] [--kappa 0.15] [--margin 5e-4] [--ranks 16,40,100] [--damping 10] [--weight 10] [--cg 100] [--seed 0]
"""
import argparse, os, time, pickle, ctypes, numpy as np, scipy.sparse as sps
from common import Data
from equations import Equations
SQUARES = 1/400                                               # coefficient of the fixed squares, relative to A (common denominator in rounding.py)
lib = ctypes.CDLL(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'lowrank.so')); ptr = lambda a: a.ctypes.data_as(ctypes.c_void_p); i64 = ctypes.c_int64

class Forms:
    """quadratic forms R_b R_b^T; all R_b are stored in one vector"""
    def __init__(s, D, bases, ranks):
        s.D = D; s.n = D.n.astype(np.int64); s.r = np.array([ranks[{(3, 2): 0, (1, 4): 1, (1, 2): 2}[b['t'][:2]]] for b in D.blocks], np.int64); s.oR = np.concatenate([[0], np.cumsum(s.n*s.r)]).astype(np.int64); s.size = int(s.oR[-1]); s.oq = D.off[:-1].astype(np.int64)
        s.normal = []                                         # orthonormal bases of the complements of the spaces spanned by the lattice bases
        for B in bases: U, S, _ = np.linalg.svd(B.astype(float), full_matrices=True); s.normal.append(U[:, B.shape[1]:])
    def project(s, R):
        R = R.copy()
        for b, U in enumerate(s.normal):
            if U.shape[1]: X = R[s.oR[b]:s.oR[b + 1]].reshape(s.n[b], s.r[b]); X -= U@(U.T@X)
        return R
    def product(s, A, B): q = np.empty(s.D.nq); lib.product(len(s.n), ptr(s.n), ptr(s.r), ptr(s.oR), ptr(s.oq), ptr(A), ptr(B), ptr(q)); return q
    def apply(s, g, R): Y = np.empty(s.size); lib.apply(len(s.n), ptr(s.n), ptr(s.r), ptr(s.oR), ptr(s.oq), ptr(g), ptr(R), ptr(Y)); return Y

def times(M, x): y = np.empty(len(M[0]) - 1); lib.spmv(i64(len(y)), *map(ptr, M), ptr(x), ptr(y)); return y

if __name__ == "__main__":
    ap = argparse.ArgumentParser(); ap.add_argument('out'); ap.add_argument('--start')
    for k, v in dict(steps=100, kappa=0.15, margin=5e-4, ranks='16,40,100', damping=10.0, weight=10.0, cg=100, seed=0).items(): ap.add_argument('--' + k, type=type(v), default=v)
    o = ap.parse_args(); t0 = time.time(); D = Data(); bases = pickle.load(open('basis.pkl', 'rb')); E = Equations(); F = Forms(D, bases, [int(x) for x in o.ranks.split(',')]); rng = np.random.default_rng(o.seed); EPS = 1e-6
    fixed = [B[:, [p for t, p in E.centres if t == b]] for b, B in enumerate(bases)]; c = D.c - o.kappa*D.square/324 - D.sums([X@X.T for X in fixed])*SQUARES/72
    M = (D.ip, D.ix, D.v); S = sps.csr_matrix((D.v, D.ix, D.ip), shape=(D.N, D.nq), copy=False); T = E.T; sharp = np.zeros(D.N, bool); sharp[T] = True; goal = np.where(sharp, 1/9, 1/9 + o.margin); w2 = np.where(sharp, o.weight, 1.0)**2
    if o.start: z = np.load(o.start); R = z['R'].astype(float); assert (z['ranks'] == F.r).all()
    else: R = rng.standard_normal(F.size); R *= np.sqrt(0.05/np.abs(times(M, F.product(R, R))).mean())
    R = F.project(R); damping = o.damping; value = lambda R: times(M, F.product(R, R)) + goal - c
    def cost(v, rr): u = np.where(sharp, v, np.maximum(v, 0)); return 0.5*(u*u)@w2 + 0.5*EPS*rr
    v = value(R); f = cost(v, R@R); print('unknowns', F.size, f'start {f:.3e}', flush=True)
    for it in range(o.steps):
        A = np.where((v > 0) | sharp)[0]; X = S[A]; Y = X.T.tocsr(); X = (X.indptr.astype(np.int64), X.indices.astype(np.int32), X.data); Y = (Y.indptr.astype(np.int64), Y.indices.astype(np.int32), Y.data)     # active drawings
        H = lambda d: F.project(F.apply(times(Y, w2[A]*times(X, 2*F.product(R, d))), R)) + (EPS + damping)*d
        r = -(F.project(F.apply(times(Y, v[A]*w2[A]), R)) + EPS*R); x = np.zeros(F.size); p = r.copy(); rs = r0 = r@r; k = 0
        while k < o.cg and rs > 1e-5*r0: Hp = H(p); a = rs/(p@Hp); x += a*p; r -= a*Hp; rn = r@r; p = r + rn/rs*p; rs = rn; k += 1
        u1 = times(M, 2*F.product(R, x)); u2 = times(M, F.product(x, x)); rr, rx, xx = R@R, R@x, x@x
        best = min((cost(v + a*u1 + a*a*u2, rr + 2*a*rx + a*a*xx), a) for a in (3.0, 2.0, 1.4, 1.0, 0.7, 0.5, 0.35, 0.25, 0.18, 0.12, 0.08, 0.05, 0.03, 0.015))
        if best[0] < f: f, a = best; R = R + a*x; v = v + a*u1 + a*a*u2; damping = max(damping/(2.5 if a >= 1.4 else 1.5 if a >= 1 else 1 if a >= 0.5 else 0.5), 1e-7)
        else: a = 0; damping *= 10
        rest = np.where(sharp, -9, v - o.margin); e = np.abs(v[T]).max(); print(f'step {it} {time.time() - t0:.0f}s length {a} cost {f:.3e} largest violation {rest.max():.2e} number {(rest > 0).sum()} equations {e:.1e} active {len(A)} damping {damping:.0e}', flush=True)
        if it % 5 == 4: R = F.project(R); np.savez(o.out, R=R, ranks=F.r); v = value(R); f = cost(v, R@R)
        if rest.max() < -o.margin/2: break
    np.savez(o.out, R=F.project(R), ranks=F.r)
