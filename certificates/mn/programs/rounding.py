"""Exact certificate from a numerical solution.

1. The rows of the numerical solution are multiplied by a constant and rounded to integers in the coordinates of the lattice bases from sharp.py. So the quadratic forms still vanish where they have to.
   Small changes of the entries (descent.cpp) make the errors in the equations of the sharp drawings small.
2. `Equations.solve` gives a small integer matrix that corrects the errors exactly. This matrix, together with the fixed squares, is written as a sum of squares of integer linear forms: for every
   coordinate p, at most five rows with s_i in column p and t_iq in column q such that the sum of s_i^2 and the sums of s_i t_iq have the prescribed values.
3. All 222164 inequalities are tested with exact integers.

    python3 rounding.py numerical.npz certificate.pkl [A = 54000000] [KS = 450000]        (KS = kappa A / 18)
"""
import sys, os, time, pickle, ctypes, collections, itertools, math, numpy as np
from common import Data
from equations import Equations
from solve import SQUARES
lib = ctypes.CDLL(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'descent.so')); lib.descent.restype = ctypes.c_double; ptr = lambda a: a.ctypes.data_as(ctypes.c_void_p); i64 = ctypes.c_int64

def error(F, V, rhs):
    """right-hand side minus left-hand side of all equations for the matrices V_b V_b^T"""
    r = np.array(rhs, dtype=object)
    for (z, p, q, s), v in zip(F, V): np.add.at(r, z, -(s.astype(object)*np.einsum('ij,ij->i', v[p], v[q]).astype(object)))
    return np.array([int(x) for x in r], np.int64)

def improve(F, V, r, g, limit=3, rounds=40):
    """descent for the entries of V; every entry changes by at most `limit`"""
    k = [len(v) for v in V]; p0 = np.concatenate([[0], np.cumsum(k)]).astype(np.int64); A = [[], [], [], []]
    for b, (z, p, q, s) in enumerate(F):
        m = p != q
        for L, x in zip(A, ((p0[b] + p, p0[b] + q[m]), (z, z[m]), (q, p[m]), (s, s[m]))): L.append(np.concatenate(x))
    row, K, Q, C = map(np.concatenate, A); o = np.lexsort((Q, K, row)); start = np.searchsorted(row[o], np.arange(p0[-1] + 1)).astype(np.int64); K, Q, C = K[o].astype(np.int32), Q[o].astype(np.int32), C[o].astype(np.int64)
    c = [v.shape[1] for v in V]; ov = np.concatenate([[0], np.cumsum([a*b for a, b in zip(k, c)])]).astype(np.int64); x = np.concatenate([v.ravel() for v in V]).astype(np.int64); dx = np.zeros_like(x); w = 1.0/g.astype(float)**2; k_, c_ = np.array(k, np.int64), np.array(c, np.int64)
    for s in range(rounds): lib.descent(i64(len(V)), ptr(k_), ptr(c_), ptr(ov), ptr(x), ptr(dx), ptr(p0), ptr(start), ptr(K), ptr(Q), ptr(C), ptr(w), i64(len(r)), ptr(r), i64(limit), i64(5), i64(s))
    return [x[ov[b]:ov[b + 1]].reshape(k[b], c[b]).copy() for b in range(len(V))], r

def equal_squares(n, rng, m, trials=3000):
    """n as a sum of m squares of similar size without a common divisor, or None"""
    best = None; z = math.isqrt(n//m)
    for _ in range(trials):
        s = []; r = n; ok = True
        for i in range(m - 2):
            a = int(rng.integers(max(1, int(0.6*z)), int(1.3*z) + 2))
            if a*a > r: ok = False; break
            s.append(a); r -= a*a
        if not ok: continue
        lo = math.isqrt(r//2); lo = lo if lo*lo*2 >= r else lo + 1
        for a in range(lo, min(math.isqrt(r), lo + max(3, z//3)) + 1):
            b = math.isqrt(r - a*a)
            if b*b == r - a*a and b > 0:
                t = s + [a, b]
                if math.gcd(*t) == 1:
                    if best is None or max(t)/min(t) < best[0]: best = (max(t)/min(t), t)
                    break
        if best and best[0] < 1.7: break
    return best[1] if best else None
def squares(n, rng, coprime):
    """n as a sum of three to five squares of similar size, if possible without a common divisor"""
    d = n
    while d % 4 == 0: d //= 4
    for m in (3, 4, 5):
        if (m == 3 and d % 8 == 7) or (coprime and ((m == 3 and n % 4 == 0) or (m == 4 and n % 8 == 0))): continue
        s = equal_squares(n, rng, m)
        if s: return s
    for m in (1, 2, 3, 4, 5):                                 # small numbers: all representations
        for t in itertools.combinations_with_replacement(range(math.isqrt(n), 0, -1), m):
            if sum(x*x for x in t) == n and (not coprime or math.gcd(*t) == 1): return list(t)
    raise RuntimeError(f'no representation of {n}')
def shortest(s):
    """for every d with |d| <= limit a short integer vector c with c.s = d; result: limit, table"""
    m = len(s); limit = sum(s) + max(s); B = {1: 400, 2: 60, 3: 14, 4: 7, 5: 4}[m]; sa = np.array(s, np.int64)
    while True:
        x = np.arange(-B, B + 1, dtype=np.int16); rest = np.stack(np.meshgrid(*([x]*(m - 1)), indexing='ij'), -1).reshape(-1, m - 1) if m > 1 else np.zeros((1, 0), np.int16)
        wr = rest.astype(np.int32)@sa[1:].astype(np.int32) if m > 1 else np.zeros(1, np.int32); nr = (rest.astype(np.int32)**2).sum(1); o = np.argsort(nr, kind='stable'); wr, nr, rest = wr[o], nr[o], rest[o]
        norm = np.full(2*limit + 1, 1 << 30, np.int64); table = np.zeros((2*limit + 1, m), np.int64)
        for c in sorted(range(-B, B + 1), key=abs):
            w = wr + c*int(sa[0]) + limit; k = np.where((w >= 0) & (w <= 2*limit))[0]; u, first = np.unique(w[k], return_index=True); q = k[first]; n = nr[q] + c*c; b = n < norm[u]; u, q = u[b], q[b]; norm[u] = n[b]; table[u, 0] = c; table[u, 1:] = rest[q]
        if (norm < (1 << 30)).all(): assert (table@sa == np.arange(-limit, limit + 1)).all(); return limit, table
        B = int(B*1.6) + 1

def correction_rows(D, E, x, base, rng):
    """rows (as dictionaries coordinate -> entry) for every type such that the sum of their squares is base times the fixed squares plus the correction x, up to entries that occur in no equation"""
    goal = [collections.defaultdict(int) for _ in range(D.nb)]; near = [collections.defaultdict(set) for _ in range(D.nb)]; rows = [[] for _ in range(D.nb)]
    for _, b, p, q, *_ in E.S:
        if p != q: near[b][p].add(q); near[b][q].add(p)
    for b, p in E.centres: goal[b][(p, p)] += base
    for j, a in x.items(): b, p, q = E.S[j][1:4]; goal[b][(p, q)] += a
    for b, Z in enumerate(goal):
        done = set(); todo = {p for t, p in E.centres if t == b}
        while True:
            for (p, q), a in list(Z.items()):                 # further coordinates that are needed because of mixed terms
                if a and p == q and p not in done and (b, p) in E.diagonal: todo.add(p)
                if a and p != q and p not in done and q not in done and not ({p, q} & todo): todo.add(p if (b, p) in E.diagonal else q)
            if not todo: break
            p = min(todo, key=lambda p: (sum(abs(Z.get((min(p, q), max(p, q)), 0)) for q in near[b][p] if q not in done), p)); todo.discard(p); done.add(p)
            n = Z.pop((p, p), 0); L = [(q, Z.pop((min(p, q), max(p, q)), 0)) for q in sorted(near[b][p]) if q not in done]; L = [(q, a) for q, a in L if a]
            if n == 0 and not L: continue
            assert n > 0, (b, p, n); s = squares(n, rng, bool(L)); sa = np.array(s, np.int64); T = {}
            if L:
                limit, table = shortest(s)
                for q, a in L: t = np.rint(a*sa/n).astype(np.int64); d = a - int(t@sa); assert abs(d) <= limit; T[q] = t + table[d + limit]
            for i in range(len(s)): rows[b].append({p: int(sa[i]), **{q: int(t[i]) for q, t in T.items() if t[i]}})
            for i1, q1 in enumerate(sorted(T)):               # the products of the new rows in the other coordinates
                for q2 in sorted(T)[i1:]:
                    if (b, q1) in E.diagonal if q1 == q2 else q2 in near[b][q1]: Z[(q1, q2)] -= int(T[q1]@T[q2])
        assert not any(Z.values())
    return rows

if __name__ == "__main__":
    t0 = time.time(); A = int(float(sys.argv[3])) if len(sys.argv) > 3 else 54000000; KS = int(float(sys.argv[4])) if len(sys.argv) > 4 else 450000; base = round(A*SQUARES) + 1; D = Data(); E = Equations(); bases = pickle.load(open('basis.pkl', 'rb')); rng = np.random.default_rng(0)
    rhs = [4*A*(int(D.c18[t]) - 2) - 4*KS*int(D.square[t]) for t in E.T]
    for b, (z, p, q, s) in enumerate(E.F):
        m = (p == q) & np.isin(p, [x for t, x in E.centres if t == b])
        for k, a in zip(z[m], s[m]): rhs[k] -= base*int(a)
    y = np.load(sys.argv[1]); o = 0; V = []
    for b, (n, r) in enumerate(zip(D.n, y['ranks'])):
        U, S, _ = np.linalg.svd(y['R'][o:o + n*r].reshape(n, r), full_matrices=False); o += n*r; U = U*S*np.sqrt(72*A*D.scale[b]); B = bases[b].astype(float); X = np.linalg.lstsq(B, U, rcond=None)[0]; assert np.abs(B@X - U).max() < 1e-3*max(1, np.abs(U).max()); V.append(np.rint(X).astype(np.int64))
    r = error(E.F, V, rhs); print('largest error of the equations after rounding', np.abs(r).max(), flush=True); V, r = improve(E.F, V, r, E.g); assert (error(E.F, V, rhs) == r).all(); print('after small changes', np.abs(r).max(), f'{time.time() - t0:.0f}s', flush=True)
    x = E.solve(r); print('correction: columns', len(x), 'largest entry', max(abs(a) for a in x.values()), f'{time.time() - t0:.0f}s', flush=True)
    rows = correction_rows(D, E, x, base, rng); cert = []
    for b in range(D.nb):
        W = np.zeros((len(rows[b]), bases[b].shape[1]), np.int64)
        for i, z in enumerate(rows[b]):
            for p, a in z.items(): W[i, p] = a
        cert.append(((bases[b]@V[b]).T, W@bases[b].T))
    pickle.dump(dict(A=A, KS=KS, rows=cert), open(sys.argv[2], 'wb')); print('rows', sum(len(h) for h, _ in cert), 'and', sum(len(k) for _, k in cert), 'largest entries', max(np.abs(h).max() for h, _ in cert), max(np.abs(k).max() for _, k in cert if k.size), f'{time.time() - t0:.0f}s')
    value = 4*A*(D.c18 - 2) - 4*KS*D.square - D.sums([h.T@h + k.T@k for h, k in cert]); sharp = np.zeros(D.N, bool); sharp[E.T] = True
    print('equations exact:', bool((value[sharp] == 0).all()), ' least value of the other cases:', int(value[~sharp].min()), ' negative:', int((value < 0).sum()), f' {time.time() - t0:.0f}s')
