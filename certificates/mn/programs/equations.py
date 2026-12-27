"""Integer solutions of the equations for the sharp drawings.

Let B_b be the basis of the type b from sharp.py. The quadratic form of the type b is given by B_b X_b B_b^T, and every sharp drawing gives one linear equation for the entries of the matrices X_b.
There is one column for every pair p <= q of basis vectors of a type. Preparation: elimination with pivots 1 and -1 until an entry exceeds a limit, and then an LLL reduced basis of the lattice of the
remaining columns together with its representation by some of them. After that, `Equations.solve` finds small integer solutions quickly.

    python3 equations.py       reads blocks.pkl, matrices.npz, sharp.npy and basis.pkl, writes equations.pkl (about 1 minute)
"""
import pickle, time, collections, numpy as np, scipy.sparse as sps, flint
from common import Data

def functionals(D, T, bases):
    """for every type arrays (equation, p, q, coefficient of X_pq) with p <= q"""
    S, count = D.some_counts(T); row = np.repeat(np.arange(len(T)), np.diff(S.indptr)); b = D.blk[S.indices]; I = D.I[S.indices]; J = D.J[S.indices]; out = []
    for t in range(D.nb):
        m = b == t; B = sps.csr_matrix(bases[t]); L = []
        for k, i, j, c in zip(row[m], I[m], J[m], count[m]):
            a, x = B.indices[B.indptr[i]:B.indptr[i + 1]], B.data[B.indptr[i]:B.indptr[i + 1]]; e, y = B.indices[B.indptr[j]:B.indptr[j + 1]], B.data[B.indptr[j]:B.indptr[j + 1]]
            for p, u in zip(a, x):
                for q, w in zip(e, y): L.append((k, min(p, q), max(p, q), c*u*w))
        L = np.array(L, np.int64).reshape(-1, 4); key, inv = np.unique(L[:, 0]*10**8 + L[:, 1]*10**4 + L[:, 2], return_inverse=True); s = np.zeros(len(key), np.int64); np.add.at(s, inv, L[:, 3]); key = key[s != 0]; s = s[s != 0]
        out.append((key//10**8, (key//10**4) % 10**4, key % 10**4, s))
    return out

def columns(D, F, nT):
    """common divisor g of the coefficients of every equation, and the columns (kind of the type, type, p, q, equations, coefficients divided by g)"""
    g = np.zeros(nT, np.int64); S = []; kind = {(3, 2): 0, (1, 4): 1, (1, 2): 2}
    for z, p, q, s in F: np.gcd.at(g, z, s)
    for t, (z, p, q, s) in enumerate(F):
        H = collections.defaultdict(list)
        for a, b, c, d in zip(z.tolist(), p.tolist(), q.tolist(), s.tolist()): H[(b, c)].append((a, d//int(g[a])))
        for (b, c), v in H.items(): S.append((kind[D.blocks[t]['t'][:2]], t, b, c, [a for a, _ in v], [d for _, d in v]))
    return S, g

def eliminate(S, nT, penalty=(0.0, 0.3, 5.0), length=0.01, limit=160, seed=1):
    """pivots 1 and -1 in columns with small entries and in short rows; every row is divided by its common divisor. Result: row operations, number of pivots, remaining rows (numbers and matrix)"""
    rng = np.random.default_rng(seed); extra = np.array(penalty)[np.array([x[0] for x in S])]; M = np.zeros((nT, len(S)), np.int32); rows = np.arange(nT); pivots = 0; ops = []
    for j, x in enumerate(S): M[x[4], j] = x[5]
    while len(M):
        A = np.abs(M); r_, c_ = np.where(A == 1)
        if not len(r_): break
        w = ((M != 0).sum(1)[r_] - 1)*length + (A.sum(0, dtype=np.int64)[c_] - 1)*1.0 + extra[c_] + 0.2*rng.random(len(r_)); order = np.argsort(w, kind='stable')[:3000]; pr = []; pc = []
        for x in order:                                      # up to 30 pivots that do not affect each other
            r, c = int(r_[x]), int(c_[x])
            if w[x] > w[order[0]]*1.3 + 2.0 or len(pr) >= 30: break
            if r in pr or c in pc or (pr and (np.any(M[pr, c]) or np.any(M[r, pc]))): continue
            pr.append(r); pc.append(c)
        done = np.zeros(len(M), bool); changed = np.zeros(len(M), bool)
        for r, c in zip(pr, pc):
            v = int(M[r, c]); z = np.nonzero(M[:, c])[0]; z = z[(z != r) & ~done[z]]; nz = np.nonzero(M[r])[0]; f = M[z, c]*v
            if len(z): M[np.ix_(z, nz)] -= f[:, None]*M[r, nz][None, :]; changed[z] = True
            ops.append(('pivot', int(rows[r]), int(c), v, [int(x) for x in rows[z]], [int(x) for x in f], nz.astype(np.int32), M[r, nz].astype(np.int32).copy())); pivots += 1; done[r] = True
        for i in np.where(changed & ~done)[0]:
            q = int(np.gcd.reduce(np.abs(M[i])))
            if q > 1: M[i] //= q; ops.append(('divide', int(rows[i]), q))
        M = M[~done]; rows = rows[~done]; nz = M.any(1); M = M[nz]; rows = rows[nz]
        if len(M) and int(np.abs(M).max()) > limit: break
    return ops, pivots, rows, M

def lattice(M, rows, kind, rank, weight=4096):
    """LLL for the remaining columns: L = basis of their lattice, U = its representation by the chosen columns, K = relations between these columns"""
    M = M.astype(np.int64); p = 2**31 - 1; nz = np.where(M.any(0))[0]; rng = np.random.default_rng(0); A = np.asarray(M[:, nz]@rng.integers(0, 2**15, (len(nz), rank + 30))) % p; sel = []; E = []
    for i in np.argsort((M.astype(float)**2).sum(1)):        # independent rows with small entries
        v = A[i].astype(object).copy()
        for c, w in E:
            if v[c]: v = (v - v[c]*w) % p
        n = np.nonzero(v)[0]
        if len(n): c = int(n[0]); E.append((c, (v*pow(int(v[c]), -1, p)) % p)); sel.append(int(i))
        if len(sel) == rank: break
    Z = M[np.ix_(sel, nz)]; norm = np.abs(Z).sum(0) + np.array([0, 0, 3])[kind[nz]]; key = {}
    for j in np.argsort(norm, kind='stable'):                # different columns up to the sign, small ones first
        v = Z[:, j]
        if v.any(): key.setdefault(v.tobytes() if v[np.nonzero(v)[0][0]] > 0 else (-v).tobytes(), j)
    jz = np.array(list(key.values())); Y = Z[:, jz] % p; used = np.zeros(len(jz), bool); chosen = []
    for _ in range(rank):                                    # columns that increase the rank
        c = int(np.where(Y.any(0) & ~used)[0][0]); used[c] = True; chosen.append(c); zi = int(np.nonzero(Y[:, c])[0][0]); zr = (Y[zi].astype(object)*pow(int(Y[zi, c]), -1, p)) % p; f = Y[:, c].copy(); f[zi] = 0
        for i in np.nonzero(f)[0]: Y[i] = np.asarray((Y[i].astype(object) - int(f[i])*zr) % p, dtype=np.int64)
        Y[zi] = 0
    inside = set(chosen); more = []
    for i in range(rank):
        for c in np.nonzero(Z[i, jz])[0]:
            if int(c) not in inside: inside.add(int(c)); more.append(int(c)); break
    def hnf(jj): H = flint.fmpz_mat(len(jj), rank, [int(x) for x in Z[:, jj].T.ravel()]).hnf(); return flint.fmpz_mat(rank, rank, [H[i, j] for i in range(rank) for j in range(rank)])
    def det(H):
        d = 1
        for i in range(rank): d *= int(H[i, i])
        return d
    H = hnf(jz[chosen + more]); full = det(hnf(jz)); others = [i for i in range(len(jz)) if i not in inside]
    while det(H) != full:                                    # add columns outside of the sublattice until the lattice is complete
        X, den = H.inv().numer_denom(); den = int(den); X = np.array([[int(X[i, j]) % den for j in range(rank)] for i in range(rank)], dtype=object); Q = (Z[:, jz[others]].T.astype(object)@X) % den; new = [others[i] for i in np.where((Q != 0).any(1))[0][:20]]; assert new
        more += new; inside |= set(new); others = [i for i in others if i not in inside]; H = hnf(jz[chosen + more])
    js = jz[chosen + more]; n = len(js); A = flint.fmpz_mat(n, rank + n)
    for i in range(n):
        for j in range(rank): A[i, j] = weight*int(Z[j, js[i]])
        A[i, rank + i] = 1
    L = A.lll(); Y = np.array([[int(L[i, j]) for j in range(rank + n)] for i in range(n)], dtype=object); null = [i for i in range(n) if not Y[i, :rank].any()]; nn = [i for i in range(n) if Y[i, :rank].any()]
    assert len(nn) == rank and ((Z[:, js].astype(object)@Y[nn][:, rank:].T).T*weight == Y[nn][:, :rank]).all()
    print('lattice: rank', rank, 'columns', n, 'largest entries of the relations', abs(Y[null][:, rank:]).max() if null else 0, 'and of the representation', abs(Y[nn][:, rank:]).max())
    return dict(rows=[int(rows[i]) for i in sel], columns=[int(nz[j]) for j in js], L=[[int(x)//weight for x in Y[i, :rank]] for i in nn], U=[[int(x) for x in Y[i, rank:]] for i in nn], K=[[int(x) for x in Y[i, rank:]] for i in null])

class Equations:
    """T: sharp drawings, F: functionals, S: columns, g: divisors. `centres`: the pairs (type, p) such that a selected column contains p and X_pp occurs in some equation"""
    def __init__(s, file='equations.pkl'):
        d = pickle.load(open(file, 'rb')); s.T, s.F, s.S, s.g, s.ops, s.e = [d[k] for k in ('T', 'F', 'S', 'g', 'ops', 'rest')]; s.nT = len(s.g); s.LT = flint.fmpz_mat([[int(x) for x in z] for z in s.e['L']]).transpose(); s.U = np.array(s.e['U'], dtype=object); s.K = np.array(s.e['K'], dtype=object); s.KG = np.linalg.pinv(s.K.astype(float))
        s.J = sorted({o[2] for o in s.ops if o[0] == 'pivot'} | set(s.e['columns'])); s.diagonal = {(x[1], x[2]) for x in s.S if x[2] == x[3]}; s.centres = {(s.S[j][1], c) for j in s.J for c in s.S[j][2:4] if (s.S[j][1], c) in s.diagonal}
    def image(s, x):
        r = [0]*s.nT
        for j, v in x.items():
            for a, d in zip(s.S[j][4], s.S[j][5]): r[a] += d*v
        return r
    def exact(s, r):
        """an integer solution from the elimination and the lattice basis; r is divided by g"""
        r = [int(a) for a in r]
        for o in s.ops:
            if o[0] == 'pivot':
                k = r[o[1]]
                if k:
                    for z, f in zip(o[4], o[5]): r[z] -= f*k
            else: assert r[o[1]] % o[2] == 0, 'the right-hand side is not divisible'; r[o[1]] //= o[2]
        y = s.LT.solve(flint.fmpz_mat(len(s.e['rows']), 1, [r[a] for a in s.e['rows']])); y = [y[i, 0] for i in range(len(s.e['rows']))]; assert all(int(a.q) == 1 for a in y), 'the right-hand side is not in the lattice'; xe = np.array([int(a.p) for a in y], dtype=object)@s.U
        for _ in range(3): xe = xe - np.rint(xe.astype(float)@s.KG).astype(np.int64).astype(object)@s.K
        X = np.zeros(len(s.S), dtype=object)
        for j, v in zip(s.e['columns'], xe): X[j] = int(v)
        for o in reversed(s.ops):
            if o[0] == 'pivot':
                t = r[o[1]]; w = X[o[6]]
                for i in np.nonzero(w)[0]:
                    if o[6][i] != o[2]: t -= int(o[7][i])*int(w[i])
                X[o[2]] = t*o[3]
        return {int(j): int(X[j]) for j in np.nonzero(X)[0]}
    def solve(s, r):
        """integers x (column -> value) with sum of x_j times column j = r / g: round the real solution of least norm, then solve the small rest exactly"""
        assert all(int(a) % int(g) == 0 for a, g in zip(r, s.g)); r = [int(a)//int(g) for a, g in zip(r, s.g)]; M = np.zeros((s.nT, len(s.J)))
        for i, j in enumerate(s.J): M[s.S[j][4], i] = s.S[j][5]
        ew, W = np.linalg.eigh(M@M.T); k = ew > 1e-9*ew[-1]; x0 = M.T@(W[:, k]@((W[:, k].T@np.array([float(a) for a in r]))/ew[k])); x = {j: int(v) for j, v in zip(s.J, np.rint(x0)) if v}
        for j, v in s.exact([a - c for a, c in zip(r, s.image(x))]).items(): x[j] = x.get(j, 0) + v
        x = {j: v for j, v in x.items() if v}; assert r == s.image(x); return x

if __name__ == "__main__":
    t0 = time.time(); D = Data(); T = np.load('sharp.npy'); F = functionals(D, T, pickle.load(open('basis.pkl', 'rb'))); S, g = columns(D, F, len(T)); print('equations', len(T), 'columns', len(S), f'{time.time() - t0:.0f}s', flush=True)
    M = np.zeros((len(T), len(S)), np.float32)
    for j, x in enumerate(S): M[x[4], j] = x[5]
    e = np.linalg.eigvalsh((M@M.T).astype(float)); rank = int((e > 1e-6*e[-1]).sum()); print(f'rank {rank}, relative eigenvalues around the gap {e[-rank - 1]/e[-1]:.1e} {e[-rank]/e[-1]:.1e}', flush=True); del M
    ops, pivots, rows, M = eliminate(S, len(T)); print('pivots', pivots, 'remaining rows', len(M), 'largest entry', np.abs(M).max(), f'{time.time() - t0:.0f}s', flush=True)
    pickle.dump(dict(T=T, F=F, S=S, g=g, ops=ops, rest=lattice(M, rows, np.array([x[0] for x in S]), rank - pivots)), open('equations.pkl', 'wb')); print(f'{time.time() - t0:.0f}s')
