"""Relaxation fuer K_{m,n} auf drei Seiten in Koordinaten relativ zur Luecke.
Typ = (Luecke g, Folge f), f[i] = Seite der Kante zu a_{g+i}. Kern P(s,t) = sum_p K1_d(S_p,T_p) + sum_{p!=q} K2_d(S_p,T_q), d = Abstand der Luecken,
K1 = A + 2/3 B, K2 = A - 1/3 B, A und B psd (Bloecke je Frequenz j, gerade und ungerade Funktionen unter der Spiegelung)."""
import os, sys, time, ctypes, itertools
import numpy as np
HIER = os.path.dirname(os.path.abspath(__file__))
fl = np.ctypeslib.ndpointer(np.float32, flags="C"); db = np.ctypeslib.ndpointer(np.float64, flags="C"); il = np.ctypeslib.ndpointer(np.int32, flags="C")
lb = ctypes.CDLL(os.path.join(HIER, "sep.so")); I_, L_, F_ = ctypes.c_int, ctypes.c_long, ctypes.c_float
lb.init.argtypes = [I_]; lb.paare.argtypes = [I_, fl, fl, I_, il, F_, F_, L_, il, il, il, fl, fl, il]; lb.paare.restype = L_
lb.werte.argtypes = [L_, il, il, il, db, db, db]; lb.adj.argtypes = [L_, I_, il, il, il, db, db, db]
class Rel:
    def __init__(s, m, gt=None, gs=None, laut=True):
        s.m = m; s.n2 = n2 = 1 << m; s.n3 = n3 = 3 ** m; s.nd = nd = m // 2 + 1; lb.init(m); gt = m if gt is None else gt; gs = m if gs is None else gs
        s.B = B = ((np.arange(n2)[:, None] >> np.arange(m)) & 1).astype(np.int64); s.rev = (B[:, ::-1] << np.arange(m)).sum(1)
        X = np.zeros((nd, m, m), np.int64)
        for d in range(nd):
            for i in range(m):
                for jj in range(m):
                    j = (d + jj) % m
                    if i != j and ((i >= d) != (j < i)): X[d, i, jj] = 1
        s.X = X; s.c = np.stack([B @ X[d] @ B.T for d in range(nd)])
        s.dig = (np.arange(n3)[:, None] // 3 ** np.arange(m)) % 3; s.msk = np.stack([((s.dig == p) << np.arange(m)).sum(1) for p in range(3)], 1)
        kl = np.arange(n3); pot = 3 ** np.arange(m)
        for pi in itertools.permutations(range(3)): kl = np.minimum(kl, np.array(pi)[s.dig] @ pot)
        s.kl = kl; s.reps = np.unique(kl).astype(np.int32); s.vf = np.bincount(kl, minlength=n3)[s.reps]; s.revf = s.dig[:, ::-1] @ pot
        gr = B.sum(1); s.F = {}
        inkl = lambda A: ((np.arange(n2)[:, None] & A[None, :]) == A[None, :]).astype(float)        # Monome 1[A in S]
        for teil, gmax in (("t", gt), ("s", gs)):
            if gmax < 0: s.F[teil] = (np.zeros((n2, 0)), np.zeros((n2, 0))); continue
            A = np.array([a for a in range(n2) if gr[a] <= gmax and (gr[a] != 1 if teil == "t" else gr[a] >= 1)]); fix = A[s.rev[A] == A]; paar = A[A < s.rev[A]]
            E = np.hstack([inkl(fix), inkl(paar) + inkl(s.rev[paar])]); O = inkl(paar) - inkl(s.rev[paar]); aus = []
            for M in (E, O):
                if M.shape[1] == 0: aus.append(M); continue
                V = s.merk(teil, M); G = sum(v.T @ v for v in V) / n3; w, Q = np.linalg.eigh(G); assert w[0] > 1e-9 * w[-1], (teil, w[:3], w[-1]); L = np.linalg.cholesky(G); aus.append(np.linalg.solve(L, M.T).T)
            s.F[teil] = tuple(aus)
        s.bl = []                                                                                      # Bloecke: (Teil, j, Art)
        for teil in "ts":
            ne, no = s.F[teil][0].shape[1], s.F[teil][1].shape[1]
            for j in range(m // 2 + 1):
                if j == 0 or 2 * j == m: s.bl += [(teil, j, "E", ne)] * (ne > 0) + [(teil, j, "O", no)] * (no > 0)
                elif ne + no: s.bl.append((teil, j, "EO", ne + no))
        s.dim = [b[3] * (b[3] + 1) // 2 for b in s.bl]; s.D = sum(s.dim)
        if laut: print("m", m, "Bloecke", [(a, j, k, n) for a, j, k, n in s.bl], "Variablen", s.D, flush=True)
    def merk(s, teil, M):
        """Merkmale der Folgen f: trivialer Teil [sum_p M(S_p)], Standardteil zwei Partner"""
        a = [M[s.msk[:, p]] for p in range(3)]
        return [a[0] + a[1] + a[2]] if teil == "t" else [(a[0] - a[1]) / np.sqrt(2), (a[0] + a[1] - 2 * a[2]) / np.sqrt(6)]
    def tabellen(s, Z):
        """A_d, B_d aus den Bloecken"""
        T = {"t": np.zeros((s.nd, s.n2, s.n2)), "s": np.zeros((s.nd, s.n2, s.n2))}
        for (teil, j, art, n), z in zip(s.bl, Z):
            E, O = s.F[teil]; ne = E.shape[1]; th = 2 * np.pi * j / s.m
            if art == "E": K = E @ z @ E.T; H = None
            elif art == "O": K = O @ z @ O.T; H = None
            else: K = E @ z[:ne, :ne] @ E.T + O @ z[ne:, ne:] @ O.T; H = E @ z[:ne, ne:] @ O.T; H = H - H.T
            for d in range(s.nd):
                T[teil][d] += np.cos(th * d) * K
                if H is not None and np.sin(th * d) != 0: T[teil][d] -= np.sin(th * d) * H
        return T["t"], T["s"]
    def k12(s, Z): A, B = s.tabellen(Z); return A + 2 / 3 * B, A - B / 3
    def adjungiert(s, d, fs, ft, y):
        """Bloecke von sum_e y_e Q_e"""
        G1 = np.zeros((s.nd, s.n2, s.n2)); G2 = np.zeros_like(G1); lb.adj(len(y), s.nd, d, fs, ft, np.ascontiguousarray(y, dtype=np.float64), G1, G2); return s.adj_tab(G1 + G2, (2 * G1 - G2) / 3)
    def adj_tab(s, GA, GB):
        aus = []
        for (teil, j, art, n) in s.bl:
            E, O = s.F[teil]; G = GA if teil == "t" else GB; th = 2 * np.pi * j / s.m; co = np.cos(th * np.arange(s.nd)); K = np.tensordot(co, G, 1)
            if art == "E": M = E.T @ K @ E
            elif art == "O": M = O.T @ K @ O
            else:
                H = np.tensordot(np.sin(th * np.arange(s.nd)), G, 1); M = np.block([[E.T @ K @ E, -E.T @ H @ O], [O.T @ H @ E, O.T @ K @ O]])
            aus.append((M + M.T) / 2)
        return aus
    def suche(s, K1, K2, lam, schw, mx=20_000_000, reps=None):
        reps = s.reps if reps is None else reps; R1 = np.ascontiguousarray(s.c - K1, dtype=np.float32); K2 = np.ascontiguousarray(K2, dtype=np.float32); nz = s.nd * len(reps); mi = np.empty(nz, np.float32); ar = np.empty(nz, np.int32)
        a, b, c, v = np.empty(mx, np.int32), np.empty(mx, np.int32), np.empty(mx, np.int32), np.empty(mx, np.float32); n = lb.paare(s.nd, R1, K2, len(reps), reps, lam, schw, mx, a, b, c, v, mi, ar)
        k = min(n, mx); return n, a[:k].copy(), b[:k].copy(), c[:k].copy(), v[:k].copy(), mi, ar
    def kanon(s, d, fs, ft):
        """Vertreter unter Seitentausch und (f,f') ~ (rev f', rev f), als Schluessel"""
        pot = 3 ** np.arange(s.m); best = None
        for a, b in ((fs, ft), (s.revf[ft], s.revf[fs])):
            for pi in itertools.permutations(range(3)):
                pi = np.array(pi); k = (pi[s.dig[a]] @ pot).astype(np.int64) * s.n3 + pi[s.dig[b]] @ pot; best = k if best is None else np.minimum(best, k)
        return d.astype(np.int64) * s.n3 ** 2 + best
    def aus_schluessel(s, k): return (k // s.n3 ** 2).astype(np.int32), (k // s.n3 % s.n3).astype(np.int32), (k % s.n3).astype(np.int32)
    def cwert(s, d, fs, ft): return sum(s.c[d, s.msk[fs, p], s.msk[ft, p]] for p in range(3)).astype(float)
    def zeilen(s, d, fs, ft):
        """Matrix a_e (svec, Nebendiagonale mal sqrt 2) fuer das Innere-Punkte-Verfahren"""
        n = len(d); A = np.empty((n, s.D)); sp = 0; ms, mt = s.msk[fs], s.msk[ft]; e = np.array([[1, -1, 0], [1, 1, -2]]) / np.sqrt([[2], [6]])
        for (teil, j, art, nb), dm in zip(s.bl, s.dim):
            E, O = s.F[teil]; M = E if art == "E" else O if art == "O" else np.hstack([E, O]); ne = E.shape[1]; th = 2 * np.pi * j / s.m; co, si = np.cos(th * d), np.sin(th * d); iu = np.triu_indices(nb); f = np.where(iu[0] == iu[1], 1, np.sqrt(2)) / 2
            ko = [np.ones(3)] if teil == "t" else [e[0], e[1]]
            for a in range(0, n, 4000):
                sl = slice(a, min(n, a + 4000)); Q = np.zeros((sl.stop - a, nb, nb))
                for w in ko:
                    u = sum(w[p] * M[ms[sl, p]] for p in range(3)); v = sum(w[p] * M[mt[sl, p]] for p in range(3)); Q += u[:, :, None] * v[:, None, :]
                if art == "EO": vz = np.zeros((nb, nb)); vz[:ne, ne:] = -1; vz[ne:, :ne] = 1; dg = (vz == 0) * 1.0; Q *= co[sl, None, None] * dg + si[sl, None, None] * vz
                else: Q *= co[sl, None, None]
                A[sl, sp:sp + dm] = (Q[:, iu[0], iu[1]] + Q[:, iu[1], iu[0]]) * f
            sp += dm
        return A
def smat(s, v):
    aus = []; sp = 0
    for (_, _, _, n), dm in zip(s.bl, s.dim): iu = np.triu_indices(n); M = np.zeros((n, n)); x = v[sp:sp + dm] / np.where(iu[0] == iu[1], 1, np.sqrt(2)); M[iu] = x; M.T[iu] = x; aus.append(M); sp += dm
    return aus
def svec(s, Ms):
    aus = []
    for M in Ms: iu = np.triu_indices(len(M)); aus.append(M[iu] * np.where(iu[0] == iu[1], 1, np.sqrt(2)))
    return np.concatenate(aus)
