"""Drawings of K_{3,4} on three pages up to symmetry, and the matrices of the semidefinite program.

The vertices lie on a circle, so a drawing consists of a cyclic word in a and b and a page for every edge. Symmetries are rotations, reflections and permutations of the pages.
A type consists of some vertices with names (roots) and the pages of the edges between them, and a flag consists of a type, further vertices and the pages of their edges.
For every type there is a positive semidefinite matrix whose rows and columns belong to the flags. For a drawing of K_{3,4}, the entry of two flags counts how often they occur with common roots.

    python3 drawings.py        writes blocks.pkl and matrices.npz (about 2 minutes, 400 MB)
"""
import itertools, pickle, time, numpy as np, scipy.sparse as sps
K, P, R = 3, 3, 4                                         # pages, vertices of the first part (a) and of the second part (b)
TYPES = [(3, 2, 0, 1), (1, 4, 1, 0), (1, 2, 1, 1)]        # roots in a, roots in b, further vertices in a, further vertices in b

def normal_code(D):
    """codes of the page assignments D[a, b, i] after renaming the pages in the order of their first occurrence"""
    p, r, n = D.shape; name = np.full((K, n), -1, np.int64); used = np.zeros(n, np.int64); code = np.zeros(n, np.int64); I = np.arange(n)
    for a in range(p):
        for b in range(r):
            d = D[a, b].astype(np.int64); new = name[d, I] < 0; name[d[new], I[new]] = used[new]; used += new; code = code*K + name[d, I]
    return code

class Drawings:
    """`parts`: for every cyclic word (word, positions of a, positions of b, pages D[a, b, i]); `off`: first number of every part; `c`: crossings divided by 18"""
    def __init__(s):
        n = P + R; ix = np.arange(K**(P*R)); D = np.empty((P, R, len(ix)), np.int8); ok = np.ones(len(ix), bool); top = np.full(len(ix), -1, np.int8)
        for a in range(P):
            for b in range(R): D[a, b] = (ix//K**(P*R - 1 - (a*R + b))) % K; ok &= D[a, b] <= top + 1; top = np.maximum(top, D[a, b])
        D = D[:, :, ok]; s.parts = []
        def images(w):
            """all rotations and reflections: the new word and the old position of every new position"""
            for mirror in (0, 1):
                for shift in range(n): q = [(shift - i) % n if mirror else (shift + i) % n for i in range(n)]; yield tuple(w[x] for x in q), q
        words = {min(w2 for w2, _ in images(tuple(0 if i in S else 1 for i in range(n)))) for S in itertools.combinations(range(n), P)}
        for w in sorted(words):
            pa = [i for i, x in enumerate(w) if x == 0]; pb = [i for i, x in enumerate(w) if x == 1]; keep = np.ones(D.shape[2], bool); code = normal_code(D)
            for w2, q in images(w):
                if w2 == w: keep &= code <= normal_code(np.array([[D[pa.index(q[i]), pb.index(q[j])] for j in pb] for i in pa]))
            s.parts.append((w, pa, pb, D[:, :, keep]))
        s.off = np.cumsum([0] + [x[3].shape[2] for x in s.parts]); s.N = int(s.off[-1]); s.c = np.zeros(s.N)
        cross = lambda e, f: (min(e) < f[0] < max(e)) != (min(e) < f[1] < max(e))
        for q, (w, pa, pb, D) in enumerate(s.parts):
            v = np.zeros(D.shape[2])
            for a, a2 in itertools.combinations(range(P), 2):
                for b, b2 in itertools.combinations(range(R), 2):
                    if cross((pa[a], pb[b]), (pa[a2], pb[b2])): v += D[a, b] == D[a2, b2]
                    if cross((pa[a], pb[b2]), (pa[a2], pb[b])): v += D[a, b2] == D[a2, b]
            s.c[s.off[q]:s.off[q + 1]] = v/18
    def blocks(s, p0, r0, p1, r1):
        """all types with p0 + r0 roots and their flags with p1 + r1 further vertices; K, I, J, v: drawing, row, column (I <= J) and number of occurrences.
        A flag is a pair: the gaps (between two roots) and parts of its further vertices, and a number with the pages as digits"""
        n = P + R; raw = {}
        for q, (w, pa, pb, D0) in enumerate(s.parts):
            N = D0.shape[2]
            for mirror in (0, 1):
                PA = [(-x) % n for x in pa] if mirror else pa; PB = [(-x) % n for x in pb] if mirror else pb
                for A in itertools.permutations(range(P)):
                    ra, xa, ya = A[:p0], A[p0:p0 + p1], A[p0 + p1:p0 + 2*p1]
                    for B in itertools.permutations(range(R)):
                        rb, xb, yb = B[:r0], B[r0:r0 + r1], B[r0 + r1:r0 + 2*r1]; roots = [(PA[a], 0, i) for i, a in enumerate(ra)] + [(PB[b], 1, i) for i, b in enumerate(rb)]
                        first = roots[0][0]; pos = lambda t: (t - first) % n; o = sorted(roots, key=lambda t: pos(t[0])); word = tuple(t[1] for t in o)
                        if [t[2] for t in o if t[1] == 0] != list(range(p0)) or [t[2] for t in o if t[1] == 1] != list(range(r0)): continue
                        border = [pos(t[0]) for t in o]
                        def flag(xa, xb, D):
                            new = sorted([(PA[a], 0, a) for a in xa] + [(PB[b], 1, b) for b in xb], key=lambda t: pos(t[0])); code = np.zeros(N, np.int64)
                            for _, part, x in new:
                                for y in (rb if part == 0 else ra): code = code*K + (D[x, y] if part == 0 else D[y, x])
                            for t in new:
                                for u in new:
                                    if t[1] == 0 and u[1] == 1: code = code*K + D[t[2], u[2]]
                            return tuple((sum(1 for g in border if g < pos(t[0])), t[1]) for t in new), code
                        for pi in itertools.permutations(range(K)):
                            D = np.array(pi, np.int64)[D0]; tc = np.zeros(N, np.int64); ok = np.ones(N, bool); top = np.full(N, -1)
                            for a in ra:
                                for b in rb: d = D[a, b]; ok &= d <= top + 1; top = np.maximum(top, d); tc = tc*K + d
                            if not ok.any(): continue
                            l1, c1 = flag(xa, xb, D); l2, c2 = flag(ya, yb, D)
                            for t in np.unique(tc[ok]): sel = np.where(ok & (tc == t))[0]; raw.setdefault((word, int(t)), []).append((l1, l2, c1[sel], c2[sel], s.off[q] + sel))
        codes = K**(p1*r0 + r1*p0 + p1*r1); out = []
        for key, L in sorted(raw.items()):
            place = {}; I = []; J = []; Q = []
            for l1, l2, c1, c2, k in L: I.append(place.setdefault(l1, len(place))*codes + c1); J.append(place.setdefault(l2, len(place))*codes + c2); Q.append(k)
            I = np.concatenate(I); J = np.concatenate(J); m = len(place)*codes; z, count = np.unique(np.concatenate(Q).astype(np.int64)*m*m + np.minimum(I, J)*m + np.maximum(I, J), return_counts=True)
            name = {v: k for k, v in place.items()}; out.append(dict(typ=key, flags=[(name[x//codes], x % codes) for x in range(m)], n=m, K=z//(m*m), I=(z//m) % m, J=z % m, v=count.astype(float)))
        return out

def is_first(word, code):
    """is this type the least one among its images under rotations, reflections and permutations of the pages (with the same part first)?"""
    n = len(word); ia = [i for i, x in enumerate(word) if x == 0]; ib = [i for i, x in enumerate(word) if x == 1]; e = len(ia)*len(ib); D = {(a, b): (code//K**(e - 1 - i)) % K for i, (a, b) in enumerate(itertools.product(ia, ib))}
    for mirror in (0, 1):
        for j in range(n):
            o = [(j - i) % n if mirror else (j + i) % n for i in range(n)]; w = tuple(word[x] for x in o); name = {}; c = 0
            if w[0] != word[0]: continue
            for a in [x for x in o if word[x] == 0]:
                for b in [x for x in o if word[x] == 1]: c = c*K + name.setdefault(D[(a, b)], len(name))
            if (w, c) < (word, code): return False
    return True

if __name__ == "__main__":
    t0 = time.time(); S = Drawings(); rows = []; cols = []; vals = []; blocks = []; off = 0
    for t in TYPES:
        for b in S.blocks(*t):
            if not is_first(*b['typ']): continue
            n = b['n']; iu = np.full((n, n), -1, np.int64); iu[np.triu_indices(n)] = np.arange(n*(n + 1)//2)
            v = np.where(b['I'] == b['J'], b['v'], b['v']/np.sqrt(2)); scale = 1/np.sqrt((v**2).sum()/S.N)     # symmetric matrices as vectors, all blocks of similar size
            rows.append(b['K']); cols.append(off + iu[b['I'], b['J']]); vals.append((v*scale).astype(np.float32)); blocks.append(dict(typ=b['typ'], t=t, n=n, off=off, scale=scale, flags=b['flags'])); off += n*(n + 1)//2
        print(t, 'blocks', len(blocks), f'{time.time() - t0:.0f}s', flush=True)
    M = sps.csr_matrix((np.concatenate(vals), (np.concatenate(rows), np.concatenate(cols))), shape=(S.N, off)); T = M.T.tocsr()
    np.savez('matrices.npz', ip=M.indptr.astype(np.int64), ix=M.indices.astype(np.int32), v=M.data, tp=T.indptr.astype(np.int64), tx=T.indices.astype(np.int32), tv=T.data, c=S.c)
    pickle.dump(dict(blocks=blocks, parts=S.parts, off=S.off, N=S.N), open('blocks.pkl', 'wb')); print('drawings', S.N, 'entries', M.nnz, f'{time.time() - t0:.0f}s')
