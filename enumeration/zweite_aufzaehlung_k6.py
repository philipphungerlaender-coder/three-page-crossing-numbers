"""Second, independent enumeration for K_{6,n} (Proposition "enum" of the paper). Only needs numpy. Call: python3 zweite_aufzaehlung_k6.py [nmax]

Differences to enum2.cpp / enum3.cpp: the costs are counted from the definition of a crossing with explicit positions on the spine, a multiset is only extended by
an element that has the largest share of the cost afterwards, and multisets that are equal up to symmetry are recognized by a 64-bit fingerprint instead of a sorted list.

The averaging argument: if a multiset of n+1 types has cost at most n(n-1)/2, then without an element with the largest share of the cost it has cost at most (n-1)(n-2)/2.
Good triple: three types with pairwise cost 0 such that every type has cost at least 3 with them."""
import sys, time, itertools
import numpy as np

m = 6
nmax = int(sys.argv[1]) if len(sys.argv) > 1 else 24
t0 = time.time()

# types (gap g, pages f(0), ..., f(5)); gap g is the arc immediately before a_g
F = np.array(list(itertools.product(range(3), repeat=m)))
nf = len(F); N = m * nf
gap = np.repeat(np.arange(m), nf); pages = np.tile(F, (m, 1))

def alternate(x, y, u, v):
    lo, hi = min(x, y), max(x, y)
    return (lo < u < hi) != (lo < v < hi)

def cost_block(g, h, first):
    """number of crossings for all pairs of page functions; b in gap g, b' in gap h; if g = h then b lies before b' iff first"""
    a = [10 * i for i in range(m)]
    b = 10 * g - (6 if first else 4); bb = 10 * h - 5
    X = np.zeros((m, 3, m, 3), dtype=np.int64)
    for i in range(m):
        for j in range(m):
            if i != j and alternate(a[i], b, a[j], bb):
                for p in range(3): X[i, p, j, p] = 1
    E = np.zeros((nf, m, 3), dtype=np.int64); E[np.arange(nf)[:, None], np.arange(m)[None], F] = 1; E = E.reshape(nf, 3 * m)
    return E @ X.reshape(3 * m, 3 * m) @ E.T

C = np.empty((N, N), dtype=np.int16)
for g in range(m):
    for h in range(m):
        B = cost_block(g, h, True)
        if g == h: B = np.minimum(B, cost_block(g, h, False))
        C[g * nf:(g + 1) * nf, h * nf:(h + 1) * nf] = B
assert (C == C.T).all()

# symmetries: rotations and reflections of a_0, ..., a_5 and permutations of the pages
def number(g, f): return g * nf + int("".join(map(str, f)), 3)
G = []
for r in range(m):
    for mirror in (False, True):
        for perm in itertools.permutations(range(3)):
            q = np.empty(N, dtype=np.int64)
            for t in range(N):
                g, f = int(gap[t]), pages[t]
                if not mirror: gg = (g + r) % m; ff = [perm[f[(i - r) % m]] for i in range(m)]
                else: gg = (r - g + 1) % m; ff = [perm[f[(r - i) % m]] for i in range(m)]          # a_i -> a_{r-i}; the gap between a_{g-1} and a_g becomes the gap between a_{r-g} and a_{r-g+1}
                q[t] = number(gg, ff)
            assert (np.sort(q) == np.arange(N)).all() and (C[np.ix_(q, q)] == C).all()
            G.append(q)
G = np.array(G); assert len({tuple(q) for q in G}) == 72
rng = np.random.default_rng(20261226)
W = rng.integers(0, 2 ** 63, size=N, dtype=np.uint64)[G]                                    # weight of the image of a type under every symmetry
print(f"types {N}, orbits {len(np.unique(G.min(0)))}, symmetries {len(G)}, {time.time() - t0:.0f} s", flush=True)

def V(n): return 3 * ((n - 1) * (n - 2) // 6)
memo = {}
def good(x, y, z):
    k = tuple(sorted((x, y, z)))
    if k not in memo: memo[k] = C[x, y] == C[x, z] == C[y, z] == 0 and int((C[x] + C[y] + C[z]).min()) >= 3
    return memo[k]
def has_good_triple(T):
    d = sorted(set(T.tolist()))
    for i, x in enumerate(d):
        Z = [y for y in d[i + 1:] if C[x, y] == 0]
        for j, y in enumerate(Z):
            for z in Z[j + 1:]:
                if C[y, z] == 0 and good(x, y, z): return True
    return False

T = np.unique(G.min(0))[:, None]                                                            # one type
for n in range(2, nmax + 1):
    bound = (n - 1) * (n - 2) // 2; new = []; seen = np.empty(0, dtype=np.uint64); cand = 0
    for a in range(0, len(T), 1000):
        A = T[a:a + 1000]; k = A.shape[1]
        R = np.zeros((len(A), N), dtype=np.int16)                                           # cost of every type with the multiset
        for j in range(k): R += C[A[:, j]]
        own = np.take_along_axis(R, A, 1) - C[A, A]                                         # cost of every element with the others
        c = own.sum(1, dtype=np.int64) // 2
        i, t = np.nonzero(c[:, None] + R <= bound); r = R[i, t]
        keep = (own[i] + C[A[i], t[:, None]] <= r[:, None]).all(1); i, t = i[keep], t[keep]; cand += len(i)
        for b in range(0, len(i), 200000):
            B = np.concatenate([A[i[b:b + 200000]], t[b:b + 200000, None]], 1)
            H = np.full(len(B), 2 ** 64 - 1, dtype=np.uint64)
            for w in W: H = np.minimum(H, w[B].sum(1, dtype=np.uint64))
            _, u = np.unique(H, return_index=True); u = u[~np.isin(H[u], seen)]; seen = np.concatenate([seen, H[u]]); new.append(B[u])
    T = np.concatenate(new)
    cost = np.array([(C[np.ix_(x, x)].sum() - C[x, x].sum()) // 2 for x in T]); val, num = np.unique(cost, return_counts=True)
    out = sum(not has_good_triple(x) for x in T)
    print(f"n={n} least cost {val[0]} V(n)={V(n)} difference {V(n) - val[0]} | multisets with cost <= {bound}: {len(T)}, without good triple: {out} | by cost " + " ".join(f"{a}:{b}" for a, b in zip(val, num)) + f" | {cand} candidates, {time.time() - t0:.0f} s", flush=True)
