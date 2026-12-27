"""Data used by the other programs: drawings of K_{3,4} and matrices from drawings.py, exact values of the inequality."""
import itertools, pickle, numpy as np, scipy.sparse as sps

def square_term(parts):
    """324 times the average of ([page(a,p) = page(a,q)] - 1/3) ([page(a',r) = page(a',s)] - 1/3) over a, a' different and p, q, r, s different, for every drawing"""
    out = []
    for w, pa, pb, D in parts:
        D = D.astype(np.int64); s = np.zeros(D.shape[2], np.int64)
        for a, a2 in itertools.permutations(range(3), 2):
            for p, q in itertools.combinations(range(4), 2): r, t = [x for x in range(4) if x not in (p, q)]; s += (3*(D[a, p] == D[a, q]) - 1)*(3*(D[a2, r] == D[a2, t]) - 1)
        out.append(s)
    return np.concatenate(out)

class Data:
    """N drawings, nb types with n[b] flags. The entries (i, j), i <= j, of all matrices are numbered from 0 to nq - 1 (row I, column J, type blk, first number off[b]).
    The matrix v (rows ip, ix) maps the entries to the drawings; the entries are scaled as in drawings.py"""
    def __init__(s, transposed=False):
        z = np.load('matrices.npz'); B = pickle.load(open('blocks.pkl', 'rb')); s.blocks = B['blocks']; s.N = B['N']; s.c = z['c']; s.c18 = np.rint(18*s.c).astype(np.int64); s.ip, s.ix, s.v = [z[k] for k in ('ip', 'ix', 'v')]
        if transposed: s.tp, s.tx, s.tv = [z[k] for k in ('tp', 'tx', 'tv')]
        s.nb = len(s.blocks); s.n = np.array([b['n'] for b in s.blocks]); s.scale = np.array([b['scale'] for b in s.blocks]); s.off = np.concatenate([[0], np.cumsum(s.n*(s.n + 1)//2)]); s.nq = int(s.off[-1])
        s.blk = np.repeat(np.arange(s.nb), np.diff(s.off)); s.I = np.concatenate([np.triu_indices(m)[0] for m in s.n]).astype(np.int32); s.J = np.concatenate([np.triu_indices(m)[1] for m in s.n]).astype(np.int32); s.square = square_term(B['parts'])
    def counts(s, x, v):
        """integers: number of occurrences of the entries x"""
        w = v.astype(np.float64)/s.scale[s.blk[x]]*np.where(s.I[x] == s.J[x], 1.0, np.sqrt(2)); c = np.rint(w).astype(np.int64); assert np.abs(w - c).max() < 1e-3; return c
    def some_counts(s, rows):
        S = sps.csr_matrix((s.v, s.ix, s.ip), shape=(s.N, s.nq), copy=False)[rows]; return S, s.counts(S.indices, S.data)
    def sums(s, gram):
        """for every drawing the sum of all products of two flags; gram: for every type an integer matrix"""
        G = np.concatenate([X[np.triu_indices(m)] for X, m in zip(gram, s.n)]); return np.add.reduceat(s.counts(s.ix, s.v)*G[s.ix], s.ip[:-1])
