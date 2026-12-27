"""Drawings of K_{3,4} for which the inequality must hold with equality, and functions on which the quadratic forms have to vanish.

In the limit, the drawing of de Klerk, Pasechnik and Salazar attains 1/36. It has six groups A0 B0 A1 B1 A2 B2 of consecutive vertices (numbers 0 to 5), and the edges between A_i and B_j are on page
(i + j) mod 3. Every drawing of K_{3,4} contained in it is sharp. The same holds for the following variants, because the changed vertex does not add crossings in first order: A vertex x at the end of its
group g in direction s = 1 or -1 has arbitrary pages for the edges to the group g + s. In addition, one edge from x to the outermost vertex (in direction s) of another group may be changed, namely
of the opposite group g + 3 (then it is on the page between g and g - s) or of the group g - s (arbitrary page).

    python3 sharp.py       reads blocks.pkl, writes sharp.npy (numbers of the 1461 sharp drawings) and basis.pkl (for every type a basis of the integer vectors orthogonal to the average flag
                           vectors of the drawing and its variants, reduced with LLL; all entries are 0, 1 or -1). About 1 minute.
"""
import itertools, pickle, time, collections, numpy as np, flint
K, P, R = 3, 3, 4

def page(u, w):
    """page of the edges between the groups u and w (one even, one odd)"""
    if u % 2: u, w = w, u
    return (u % 6//2 + w % 6//2) % 3

class Index:
    """number of a drawing"""
    def __init__(s, B):
        s.off = B['off']; s.table = {}
        for q, (w, pa, pb, D) in enumerate(B['parts']):
            code = np.zeros(D.shape[2], np.int64)
            for a in range(P):
                for b in range(R): code = code*K + D[a, b]
            s.table[w] = (q, {int(c): i for i, c in enumerate(code)})
    def __call__(s, seq, pg):
        """seq: vertices (part, name) in cyclic order; pg(a, b): page of an edge"""
        n = len(seq); best = None
        for mirror in (0, 1):
            for shift in range(n):
                q = [seq[(shift - i) % n] if mirror else seq[(shift + i) % n] for i in range(n)]; w = tuple(x[0] for x in q)
                if w not in s.table: continue
                name = {}; c = 0
                for a in [x[1] for x in q if x[0] == 0]:
                    for b in [x[1] for x in q if x[0] == 1]: c = c*K + name.setdefault(pg(a, b), len(name))
                if best is None or c < best[1]: best = (w, c)
        q, t = s.table[best[0]]; return int(s.off[q]) + t[best[1]]

def sharp_drawings(index):
    out = set()
    for ga in itertools.combinations_with_replacement((0, 2, 4), P):
        for gb in itertools.combinations_with_replacement((1, 3, 5), R):
            seq = sorted([(g, 0, i) for i, g in enumerate(ga)] + [(g, 1, i) for i, g in enumerate(gb)]); n = len(seq); S = [(t, i) for _, t, i in seq]
            add = lambda new: out.add(index(S, lambda a, b: new.get((a, b), page(ga[a], gb[b]))))
            def last(g, s):
                """last vertex of the group g in direction s"""
                W = [k for k in range(n) if seq[k][0] == g % 6]; return None if not W else W[-1] if s == 1 else W[0]
            add({})
            for x, s in itertools.product(range(n), (1, -1)):
                g, t, i = seq[x]
                if last(g, s) != x: continue
                edge = lambda y, t=t, i=i: (i, seq[y][2]) if t == 0 else (seq[y][2], i)
                near = [y for y in range(n) if seq[y][0] == (g + s) % 6]; extra = [{}]; y = last(g + 3, s); z = last(g - s, s)
                if y is not None: extra.append({edge(y): page(g, g - s)})
                if z is not None: extra += [{edge(z): c} for c in range(3)]
                for pages in itertools.product(range(3), repeat=len(near)):
                    for e in extra: add({**{edge(y): c for y, c in zip(near, pages)}, **e})
    return np.array(sorted(out))

def flag_vectors(typ, flags, t):
    """generators of the space of all average flag vectors: sets of pairs (flag, coefficient)"""
    word, code = typ; n = len(word); p0, r0, p1, r1 = t; ia = [i for i, x in enumerate(word) if x == 0]; ib = [i for i, x in enumerate(word) if x == 1]; number = {f: i for i, f in enumerate(flags)}; out = set()
    given = {(a, b): (code//K**(p0*r0 - 1 - i)) % K for i, (a, b) in enumerate(itertools.product(ia, ib))}
    def add(*terms):
        v = collections.Counter()
        for f, c in terms: v[f] += c
        v = sorted((f, c) for f, c in v.items() if c)
        if v: out.add(tuple((f, c if v[0][1] > 0 else -c) for f, c in v))
    def groups(us):
        """groups of the roots in cyclic order, as numbers that increase by 6 for every round"""
        if len(us) == n: yield us; return
        for u in range(6) if not us else range(us[-1], us[0] + 7):
            if u % 2 == word[len(us)]: yield from groups(us + [u])
    for mirror, us in itertools.product((1, -1), groups([])):
        pg = lambda u, w: page(mirror*u, mirror*w); ue = us + [us[0] + 6]
        def is_last(x, s): return ue[x + 1] != ue[x] if s == 1 else ue[x - 1] != ue[x] if x else ue[n - 1] != ue[0] + 6
        cases = [(None, 0, None, None)]                                  # changed vertex x, direction s, end y of a further changed edge, kind of this edge
        for x, s in itertools.product(range(n), (1, -1)):
            if not is_last(x, s): continue
            cases.append((x, s, None, None))
            for y in range(n):
                if word[y] != word[x] and is_last(y, s) and (us[y] - us[x]) % 6 == 3: cases.append((x, s, y, 'opposite'))
                if word[y] != word[x] and is_last(y, s) and (us[y] - us[x] + s) % 6 == 0: cases.append((x, s, y, 'other neighbour'))
        for x, s, y, kind in cases:
            near = None if x is None else (us[x] + s) % 6; name = {}; ok = True
            for a, b in given:                                           # do the pages of the edges between the roots fit?
                if (x == a and us[b] % 6 == near) or (x == b and us[a] % 6 == near): continue
                c = pg(us[a], us[b])
                if y is not None and {a, b} == {x, y}:
                    if kind == 'other neighbour': continue
                    c = pg(us[x], us[x] - s)
                if name.setdefault(c, given[(a, b)]) != given[(a, b)]: ok = False
            if not ok or len(set(name.values())) != len(name): continue
            free = [c for c in range(3) if c not in name]
            for per in itertools.permutations([c for c in range(3) if c not in name.values()]):
                pi = {**name, **dict(zip(free, per))}
                def places(part):
                    """for every group of this part the possible places of a further vertex: gap between the roots, group, pages of the edges to the roots"""
                    L = collections.defaultdict(list)
                    for k in range(n):
                        for u in range(ue[k], ue[k + 1] + 1):
                            if u % 2 != part: continue
                            if any(z is not None and word[z] == part and (u - us[z]) % 6 == 0 and ((s == 1 and k == z and u == ue[k]) or (s == -1 and k == (z - 1) % n and u == ue[k + 1])) for z in (x, y)): continue
                            pages = [(0, 1, 2) if x == z and u % 6 == near else (pi[pg(us[z], u)],) for z in (ib if part == 0 else ia)]
                            for f in itertools.product(*pages): L[u % 6].append((k + 1, u, f))
                    return [L[g] for g in sorted(L)]
                digits = lambda f: sum(c*K**(len(f) - 1 - i) for i, c in enumerate(f))
                if p1 + r1 == 1:
                    part = r1; L = [sorted({number[(((k, part),), digits(f))] for k, _, f in G}) for G in places(part)]
                    add(*((G[0], 1) for G in L))
                    for G in L:
                        for f in G[1:]: add((f, 1), (G[0], -1))
                else:
                    def flag(a, b):
                        o = sorted([(*a[:2], 0, a[2]), (*b[:2], 1, b[2])], key=lambda z: z[:2]); return number[(tuple((z[0], z[2]) for z in o), digits(o[0][3] + o[1][3] + (pi[pg(a[1], b[1])],)))]
                    La, Lb = places(0), places(1); A0 = [G[0] for G in La]; B0 = [G[0] for G in Lb]
                    add(*((flag(a, b), 1) for a in A0 for b in B0))
                    for G in La:
                        for a in G[1:]: add(*(z for b in B0 for z in ((flag(a, b), 1), (flag(G[0], b), -1))))
                    for H in Lb:
                        for b in H[1:]: add(*(z for a in A0 for z in ((flag(a, b), 1), (flag(a, H[0]), -1))))
                    for G in La:
                        for H in Lb:
                            for a in G[1:]:
                                for b in H[1:]: add((flag(a, b), 1), (flag(G[0], b), -1), (flag(a, H[0]), -1), (flag(G[0], H[0]), 1))
    return sorted(out)

def orthogonal(S, n):
    """basis of the lattice of the integer vectors of length n that are orthogonal to the vectors in S, as columns of a matrix"""
    used = sorted({i for t in S for i, _ in t}); k = len(used); place = {i: j for j, i in enumerate(used)}; free = [i for i in range(n) if i not in place]
    if not k: return np.eye(n, dtype=np.int64)
    M = flint.fmpz_mat(k, len(S) + k)
    for j, t in enumerate(S):
        for i, c in t: M[place[i], j] = c
    rank = flint.fmpz_mat(k, len(S), [M[i, j] for i in range(k) for j in range(len(S))]).rank(); B = np.zeros((n, n - rank), np.int64)
    for i in range(k): M[i, len(S) + i] = 1
    for j, i in enumerate(free): B[i, j] = 1
    if rank < k:
        H = M.hnf(); N = flint.fmpz_mat(k - rank, k, [H[rank + i, len(S) + j] for i in range(k - rank) for j in range(k)]).lll()
        for a in range(k - rank):
            for j in range(k): B[used[j], len(free) + a] = int(N[a, j])
    for t in S: assert not sum(c*B[i] for i, c in t).any()
    return B

if __name__ == "__main__":
    t0 = time.time(); B = pickle.load(open('blocks.pkl', 'rb')); T = sharp_drawings(Index(B)); np.save('sharp.npy', T); print('sharp drawings', len(T), f'{time.time() - t0:.0f}s', flush=True)
    G = [orthogonal(flag_vectors(b['typ'], b['flags'], b['t']), b['n']) for b in B['blocks']]; pickle.dump(G, open('basis.pkl', 'wb')); d = [g.shape[0] - g.shape[1] for g in G]
    print('types with conditions', sum(x > 0 for x in d), 'number of independent conditions', sum(d), 'entries of the bases', sorted({int(x) for g in G for x in np.unique(g)}), f'{time.time() - t0:.0f}s')
