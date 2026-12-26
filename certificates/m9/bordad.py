"""Untere Schranke 2c >= lam n^2 - cmin n - kap fuer alle n (m = 6: lam 1, cmin 3; m = 9: lam 3, cmin 9), kap so klein wie moeglich.
Gesucht P (psd, Form wie in rel.py), a = lineare Funktion aus dem trivialen Block, [[kap,a],[a,P]] psd mit
  (Paare)     C_st - lam - P(s,t) >= 0
  (Diagonale) cmin - lam - P(s,s) - 2 a(s) >= 0
Alle Funktionen verschwinden auf den optimalen Verteilungen; erzwungene Paare als Gleichungen. Funktionenraum wird schrittweise erweitert."""
from exakt import *
class BA:
    def __init__(s, m, laut=True):
        s.r = r = Rel(m, m, m, laut=False); s.m = m; s.lam = m * (m - 3) / 18; k = m // 3; s.cmin = 3 * k * (k - 1) // 2; s.T = T = optimal(r); pruefe_opt(r, T); s.nk = erzwungen(r, T, s.lam); kb = kernbed(r, T); s.N = [b[1] for b in kb]
        s.kq = r.aus_schluessel(s.nk); pot = 3 ** np.arange(m); I = np.repeat([2, 1, 0], k); J = I.copy(); J[0], J[-1] = I[-1], I[0]; perms = list(itertools.permutations(range(3))); s.optf = np.array(sorted({int(np.array(p)[x] @ pot) for p in perms for x in (I, J)}), np.int32)
        s.cq = r.cwert(*s.kq) - s.lam
        if os.environ.get("GRAM"): s.vorgabe({k_: float(v) for k_, v in eval(os.environ["GRAM"], {"Fr": __import__("fractions").Fraction}).items()})
        s.dreps = r.reps[~np.isin(r.reps, s.optf)]; # Diagonalbedingungen, an den optimalen Typen automatisch scharf
        # Startraum: Grad <= 2
        r2 = Rel(m, 2, 2, laut=False); s.K = []
        for (teil, j, art, n), N in zip(r.bl, s.N):
            b2 = [b for b in r2.bl if b[:3] == (teil, j, art)]; E, O = r.F[teil]; E2, O2 = r2.F[teil]
            XE = np.linalg.lstsq(E, E2, rcond=None)[0]; XO = np.linalg.lstsq(O, O2, rcond=None)[0]
            X = XE if art == "E" else XO if art == "O" else np.block([[XE, np.zeros((len(XE), XO.shape[1]))], [np.zeros((len(XO), XE.shape[1])), XO]])
            # Schnitt von Bild(X) mit Zeilenraum(N): X y mit (1 - N^T N) X y = 0
            R = X - N.T @ (N @ X); u, sv, vt = np.linalg.svd(R, full_matrices=True); rk = int((sv > 1e-8).sum()); Y = X @ vt[rk:].T; q, _ = np.linalg.qr(N @ Y); s.K.append(q.T)      # Zeilen: Koordinaten in N
        s.setz()
        if laut: print("m", m, "voll", [len(N) for N in s.N], "Start", [len(k) for k in s.K], "erzwungen", len(s.nk), flush=True)
    def vorgabe(s, h):
        """h: (Abstand, Permutation) -> Wert von P(e_{0,id}, e_{d,pi}); alle Paare der Typen I und II"""
        m, r = s.m, s.r; pot = 3 ** np.arange(m); I = np.repeat([2, 1, 0], m // 3); J = I.copy(); J[0], J[-1] = I[-1], I[0]; ks = []; vs = []
        for (d, p), v in h.items():
            for a in (I, J):
                for b in (np.array(p)[I], np.array(p)[J]):
                    k = int(r.kanon(np.array([d], np.int32), np.array([int(a @ pot)]), np.array([int(b @ pot)]))[0]); ks.append(k); vs.append(v)
                    if d == 0: ks.append(int(r.kanon(np.array([0], np.int32), np.array([int(b @ pot)]), np.array([int(a @ pot)]))[0])); vs.append(v)
        k, i = np.unique(ks, return_index=True); v = np.array(vs)[i]; assert all(abs(vs[j] - v[np.searchsorted(k, ks[j])]) < 1e-9 for j in range(len(ks))), "Vorgabe widerspruechlich"
        neu = ~np.isin(k, s.nk); alt = {int(a): b for a, b in zip(s.nk, s.cq)}
        for a, b in zip(k[~neu], v[~neu]): assert abs(alt[int(a)] - b) < 1e-9, ("erzwungen anders", a, b, alt[int(a)])
        kk = r.aus_schluessel(k[neu]); ab = r.cwert(*kk) - s.lam - v[neu]; print("Vorgaben", int(neu.sum()), "kleinster Abstand dort", ab.min()); s.nk = np.concatenate([s.nk, k[neu]]); s.cq = np.concatenate([s.cq, v[neu]]); o = np.argsort(s.nk); s.nk, s.cq = s.nk[o], s.cq[o]; s.kq = r.aus_schluessel(s.nk)
    def setz(s):
        r = s.r; s.FE, s.FO = [], []; s.nb = []
        for (teil, j, art, n), N, K in zip(r.bl, s.N, s.K):
            E, O = r.F[teil]; V = K @ N; ne = E.shape[1]
            if art == "E": s.FE.append(E @ V.T); s.FO.append(None)
            elif art == "O": s.FE.append(O @ V.T); s.FO.append(None)
            else: s.FE.append(E @ V[:, :ne].T); s.FO.append(O @ V[:, ne:].T)
            s.nb.append(len(K))
        s.nb[0] += 1; s.dim = [n * (n + 1) // 2 for n in s.nb]; s.so = np.cumsum([0] + s.dim); s.D = int(s.so[-1]); s.C0 = np.zeros(s.D); s.C0[0] = 1.0; s.iu = [np.triu_indices(n) for n in s.nb]; s.fk = [np.where(i[0] == i[1], 1, np.sqrt(2)) for i in s.iu]
    def zeilen(s, d, fs, ft, a=None):
        """a: Gewicht des linearen Teils (2 a(s)) je Zeile oder None"""
        r = s.r; n = len(d); A = np.empty((n, s.D)); ms, mt = r.msk[fs], r.msk[ft]; e = np.array([[1, -1, 0], [1, 1, -2]]) / np.sqrt([[2], [6]])
        for b, (teil, j, art, _) in enumerate(r.bl):
            th = 2 * np.pi * j / s.m; co, si = np.cos(th * d), np.sin(th * d); ko = [np.ones(3)] if teil == "t" else [e[0], e[1]]; F, G = s.FE[b], s.FO[b]; k = F.shape[1]; o = 1 if b == 0 else 0; Q = np.zeros((n, k + o, k + o))
            for w in ko:
                u = sum(w[p] * F[ms[:, p]] for p in range(3)); v = sum(w[p] * F[mt[:, p]] for p in range(3)); Q[:, o:, o:] += co[:, None, None] * u[:, :, None] * v[:, None, :]
                if G is not None:
                    u2 = sum(w[p] * G[ms[:, p]] for p in range(3)); v2 = sum(w[p] * G[mt[:, p]] for p in range(3)); Q += co[:, None, None] * u2[:, :, None] * v2[:, None, :] + si[:, None, None] * (u2[:, :, None] * v[:, None, :] - u[:, :, None] * v2[:, None, :])
            if o and a is not None: u = sum(F[ms[:, p]] for p in range(3)); Q[:, 0, 1:] += a * u; Q[:, 1:, 0] += a * u
            i = s.iu[b]; A[:, s.so[b]:s.so[b + 1]] = (Q[:, i[0], i[1]] + Q[:, i[1], i[0]]) / 2 * s.fk[b]
        return A
    def smat(s, v):
        aus = []
        for b, n in enumerate(s.nb): M = np.zeros((n, n)); x = v[s.so[b]:s.so[b + 1]] / s.fk[b]; i = s.iu[b]; M[i] = x; M.T[i] = x; aus.append(M)
        return aus
    def svec(s, Ms): return np.concatenate([M[i] * f for M, i, f in zip(Ms, s.iu, s.fk)])
    def hoch(s, Z):
        """Bloecke im vollen Raum von rel.py (ohne Rand)"""
        return [N.T @ K.T @ (z[1:, 1:] if b == 0 else z) @ K @ N for b, (N, K, z) in enumerate(zip(s.N, s.K, Z))]
def loese(s, A, c, Aq, cq, tol=1e-7, maxit=100, laut=False, zst=0.05):
    E, D = A.shape; bl = s.nb; N = E + sum(bl); so = s.so; Z = [np.eye(n) * zst for n in bl]; zv = s.svec(Z); x = np.full(E, 1.0 / E); X = [np.eye(n) * 0.1 for n in bl]; n_ = np.maximum(c - A @ zv, 0.3); y = np.zeros(len(cq)); C0 = s.smat(s.C0); t0 = time.time(); stat = ""
    for it in range(maxit):
        rp = c - A @ zv - n_; rq = cq - Aq @ zv; Rd = [a - b + q for a, b, q in zip(s.smat(A.T @ x + Aq.T @ y), X, C0)]; mu = (n_ @ x + sum((a * b).sum() for a, b in zip(X, Z))) / N; dinf = max(np.abs(r).max() for r in Rd if r.size); pw, dw = float(s.C0 @ zv), float(-(c @ x) - cq @ y)
        if laut: print(f"   {it:3d} kap {pw:.6f} dual {dw:.6f} mu {mu:.1e} rp {np.abs(rp).max():.1e} rq {np.abs(rq).max(initial=0):.1e} Rd {dinf:.1e} {time.time()-t0:.0f}s", flush=True)
        if mu * N < tol and max(np.abs(rp).max(), np.abs(rq).max(initial=0)) < 1e-7 and dinf < 1e-4: stat = "ok"; break
        w = x / n_; M = blas.dsyrk(1.0, (A * np.sqrt(w)[:, None]).T, trans=0, lower=1); Zi = [np.linalg.inv(z) if len(z) else z for z in Z]; Zi = [(a + a.T) / 2 for a in Zi]
        for b, (n, a) in enumerate(zip(bl, so)):
            if n: ip.hs.hess(n, np.ascontiguousarray(X[b]), np.ascontiguousarray(Zi[b]), M, D, int(a))
        M[np.arange(D), np.arange(D)] *= 1 + 1e-13; L, info = lapack.dpotrf(M, lower=1, overwrite_a=1)
        if info: stat = f"Cholesky {info}"; break
        lo = lambda r: lapack.dpotrs(L, r, lower=1)[0]; MU = lo(np.asfortranarray(Aq.T)); S = Aq @ MU
        def richtung(sig, k=None):
            m_ = sig * mu; ko = 0 if k is None else k[1] * k[2]; r1 = (m_ - ko - x * rp) / n_ - x; Rb = [m_ * zi - xx - r for zi, xx, r in zip(Zi, X, Rd)]
            if k is not None:
                for b in range(len(bl)): T = k[4][b] @ k[3][b] @ Zi[b]; Rb[b] = Rb[b] - (T + T.T) / 2
            g = s.svec(Rb) - A.T @ r1; dy = np.linalg.solve(S, MU.T @ g - rq); dz = lo(g) - MU @ dy; dn = rp - A @ dz; dx = r1 + w * (A @ dz); dZ = s.smat(dz); dX = []
            for b in range(len(bl)):
                T = X[b] @ dZ[b] @ Zi[b]; Y = m_ * Zi[b] - X[b] - (T + T.T) / 2
                if k is not None: T = k[4][b] @ k[3][b] @ Zi[b]; Y = Y - (T + T.T) / 2
                dX.append(Y)
            return dz, dn, dx, dZ, dX, dy
        def schritt(v, dv): k = dv < 0; return 1 / float((-dv[k] / v[k]).max()) if k.any() else 1e9
        def schrittM(V, dV):
            a = 1e9
            for v, dv in zip(V, dV):
                if len(v) == 0: continue
                Lc = np.linalg.cholesky(v); T = solve_triangular(Lc, dv, lower=True); T = solve_triangular(Lc, T.T, lower=True); e = np.linalg.eigvalsh((T + T.T) / 2)[0]; a = min(a, 1e9 if e >= 0 else -1 / e)
            return a
        try:
            k = richtung(0.0); ap = min(1, schritt(n_, k[1]), schrittM(Z, k[3])); ad = min(1, schritt(x, k[2]), schrittM(X, k[4])); mua = ((n_ + ap * k[1]) @ (x + ad * k[2]) + sum(((z + ap * a) * (u + ad * b)).sum() for z, a, u, b in zip(Z, k[3], X, k[4]))) / N; sig = min(1.0, max(1e-4, (mua / mu)) ** 2 if min(ap, ad) > 0.1 else 0.5)
            k = richtung(sig, k); g = 0.9 + 0.09 * min(ap, ad); ap = min(1.0, g * min(schritt(n_, k[1]), schrittM(Z, k[3]))); ad = min(1.0, g * min(schritt(x, k[2]), schrittM(X, k[4])))
        except np.linalg.LinAlgError as ex: stat = str(ex); break
        zv = zv + ap * k[0]; n_ = n_ + ap * k[1]; x = x + ad * k[2]; Z = s.smat(zv); X = [u + ad * b for u, b in zip(X, k[4])]; y = y + ad * k[5]
    return float(s.C0 @ zv), Z, x, n_, y, float(-(c @ x) - cq @ y), stat, it
def hfkt(s):
    """h1(S) = 0, wenn S die Seite eines optimalen Typs ist, sonst 1/2; h(Typ) = Summe ueber die Seiten: 0 genau an den optimalen Typen, sonst 1 oder 3/2"""
    r = s.r; Om = np.unique(r.msk[s.optf]); h1 = np.full(r.n2, 0.5); h1[Om] = 0; h = h1[r.msk].sum(1); assert set(np.flatnonzero(h == 0)) == set(s.optf.tolist()) and h[h > 0].min() == 1; return h1, h
def ozeilen(s, K1, K2, sig, q):
    """ergaenzt die Paare mit einem optimalen Typ, deren Abstand kleiner als sig ist"""
    if not sig: return q
    r = s.r; m = s.m; pot = 3 ** np.arange(m); I = np.repeat([2, 1, 0], m // 3); J = I.copy(); J[0], J[-1] = I[-1], I[0]; al = np.arange(r.n3, dtype=np.int32); D, S_, T_, V = [q[1]], [q[2]], [q[3]], [q[4]]; k1, k2 = np.ascontiguousarray(K1), np.ascontiguousarray(K2)
    for x in (I, J):
        F = np.full(r.n3, int(x @ pot), np.int32)
        for d in range(r.nd):
            de = np.full(r.n3, d, np.int32)
            for a, b in ((F, al), (al, F)):
                o = np.empty(r.n3); lb.werte(r.n3, de, np.ascontiguousarray(a), np.ascontiguousarray(b), k1, k2, o); sl = r.cwert(de, a, b) - s.lam - o - sig; w = np.flatnonzero(sl < -1e-6); D.append(de[w]); S_.append(a[w]); T_.append(b[w]); V.append(sl[w])
    D, S_, T_, V = map(np.concatenate, (D, S_, T_, V)); return (max(q[0], len(D)) if q[0] > 5_000_000 else len(D), D, S_, T_, V, q[5], q[6])
def lauf(s, runden, neup=1500, neuf=6, datei=None, start=None, tol=1e-6, halten=1.0, tolz=1e-6, laut=False, umfang=0.0):
    r = s.r; t0 = time.time(); rng = np.random.default_rng(0); nr = len(r.reps); h1, hf = hfkt(s); sig = umfang; s1 = float(os.environ.get('S1', sig)); HH = s1 * np.outer(h1, h1)[None]; ab = lambda f, h: np.where((hf[f] == 0) | (hf[h] == 0), sig, s1 * hf[f] * hf[h])
    if start:
        z = np.load(start, allow_pickle=True); s.K = [np.array(a, float) for a in z["K"]]; keys = z["keys"]
        if "kap" not in z.files:
            s.K = [(lambda u, sv, vt: u[:, sv > 1e-7].T)(*np.linalg.svd(N @ K, full_matrices=False)) for N, K in zip(s.N, s.K)]      # Start aus exakt_ad.py
            # Funktion U = C_ss - cmin: damit ist die Aufgabe mit Rand sicher zulaessig, wenn alle freien Paare einen Abstand haben
            E = r.F["t"][0]; gr = r.B.sum(1); v = gr * (gr - 1) / 2 - s.cmin / 3; co = np.linalg.lstsq(np.hstack([E, r.B - 1 / 3]), v, rcond=None)[0][:E.shape[1]]; u = s.N[0] @ co; print("U im Raum: Rest", np.linalg.norm(co - s.N[0].T @ u) / np.linalg.norm(co)); a, b_, c_ = np.linalg.svd(np.vstack([s.K[0], u[None] / np.linalg.norm(u)]), full_matrices=False); s.K[0] = c_[b_ > 1e-7]
        for v in (r.B.sum(1) * (r.B.sum(1) - 1) / 2 - s.cmin / 3, h1):
            E = r.F["t"][0]; co = np.linalg.lstsq(np.hstack([E, r.B - 1 / 3, np.ones((r.n2, 0))]), v, rcond=None)[0][:E.shape[1]]; u = s.N[0] @ co; assert np.linalg.norm(co - s.N[0].T @ u) < 1e-9 * np.linalg.norm(co); a_, b_, c_ = np.linalg.svd(np.vstack([s.K[0], u[None] / np.linalg.norm(u)]), full_matrices=False); s.K[0] = c_[b_ > 1e-7]
        keys = keys[~np.isin(keys, s.nk)]; s.setz()
    else:
        K0 = np.zeros((r.nd, r.n2, r.n2)); q = r.suche(K0, K0, 0.0, s.lam + 0.5); keys = np.unique(r.kanon(q[1], q[2], q[3])); keys = keys[~np.isin(keys, s.nk)]; keys = rng.permutation(keys)[:neup]
    dg = np.unique(r.kanon(np.zeros(nr, np.int32), r.reps, r.reps)); keys = np.unique(np.concatenate([keys, dg[~np.isin(dg, s.nk)]])); nd = len(s.dreps)
    for rd in range(runden):
        t1 = time.time(); kk = r.aus_schluessel(keys); A = np.vstack([s.zeilen(np.zeros(nd, np.int32), s.dreps, s.dreps, a=1.0), s.zeilen(*kk)]); c = np.concatenate([s.cmin - s.lam - s1 * hf[s.dreps] ** 2, r.cwert(*kk) - s.lam - ab(kk[1], kk[2])]); Aq = s.zeilen(*s.kq); cq = s.cq; iq, wid = unabh(Aq, cq); Aq, cq = Aq[iq], cq[iq]
        kap, Z, x, n_, y, du, stat, it = loese(s, A, c, Aq, cq, tol=tol, laut=laut, zst=float(os.environ.get("ZST", "0.05")), maxit=int(os.environ.get("MAXIT", "150"))); t2 = time.time(); K1, K2 = r.k12(s.hoch(Z)); q = r.suche(K1 + HH, K2 + HH, s.lam, -1e-6, mx=5_000_000); mi, ar = q[5], q[6]; q = ozeilen(s, K1, K2, sig, q)
        # Funktionen mit negativem Eigenwert der dualen Matrix
        kq = [a[iq] for a in s.kq]; al = [np.concatenate([np.zeros(nd, np.int32), kk[0], kq[0]]), np.concatenate([s.dreps, kk[1], kq[1]]), np.concatenate([s.dreps, kk[2], kq[2]])]; M = r.adjungiert(*[np.ascontiguousarray(a, np.int32) for a in al], np.concatenate([x, y])); ew = []; F = []
        for b, (N, K) in enumerate(zip(s.N, s.K)):
            G = N @ M[b] @ N.T
            if b == 0:                                                    # Rand: Schurkomplement bezueglich der konstanten Koordinate (X_00 = 1)
                E = r.F["t"][0]; u = N @ (sum(E[r.msk[s.dreps, p]] for p in range(3)).T @ x[:nd]); G = G - np.outer(u, u)
            e, Q = np.linalg.eigh((G + G.T) / 2); ew.append(e[0]); zz = min(neuf, int((e < -1e-7).sum())); F.append(Q[:, :zz].T)
        if q[0] <= 5_000_000: kn, vv = r.kanon(q[1], q[2], q[3]), q[4]
        w = ~np.isin(kn, s.nk); kn, vv = kn[w], vv[w]; o = np.argsort(vv, kind="stable"); kn, vv = kn[o], vv[o]; _, i = np.unique(kn, return_index=True); i = np.sort(i); kn, vv = kn[i], vv[i]; f = ~np.isin(kn, keys); kn, vv = kn[f], vv[f]
        print(f"R {rd} Paare {len(keys)} D {s.D} kap {kap:.6f} dual {du:.6f} K {kap/2:.5f} {stat} {it} | verletzt {len(kn)} kl {vv.min() if len(vv) else 0:.2e} | kl.EW {min(ew):.1e} neue Fkt {sum(len(f) for f in F)} | aktiv {(x > 1e-6).sum()} Raenge {[int((np.linalg.eigvalsh(z) > 1e-4).sum()) for z in Z]} n {s.nb} {t2-t1:.0f}+{time.time()-t2:.0f}s ges {time.time()-t0:.0f}s", flush=True)
        leer = lambda L: np.array(L + [None], dtype=object)[:-1]
        if datei: np.savez(datei, K=leer(list(s.K)), Z=leer(Z), keys=keys, x=x, kap=kap, m=s.m, verletzt=len(kn), kl=vv.min() if len(vv) else 0.0, ew=min(ew))
        if (len(kn) == 0 or vv.min() > -1e-5) and min(ew) > -1e-5: break
        weg = (n_[nd:] > halten) & (x[nd:] < 1e-7) & ~np.isin(keys, dg); keys = np.concatenate([keys[~weg], kn[:neup]]); neuK = []
        for b, (K, z) in enumerate(zip(s.K, Z)):
            zz = z[1:, 1:] if b == 0 else z
            if len(zz): e, Q = np.linalg.eigh(zz); g = e > tolz; B = np.vstack([Q[:, g].T @ K, F[b]])
            else: B = F[b]
            if b == 0 and len(zz): B = np.vstack([B, (z[0, 1:] @ K)[None] / max(1e-300, np.linalg.norm(z[0, 1:] @ K))])
            if len(B): u, sv, vt = np.linalg.svd(B, full_matrices=False); B = vt[sv > 1e-6]
            neuK.append(B)
        s.K = neuK; s.setz()
    return kap, Z, keys, x
if __name__ == "__main__":
    m, rd, neup, neuf, datei = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4]), sys.argv[5]; s = BA(m); __import__('threadpoolctl').threadpool_limits(int(os.environ.get('THR', '1'))); lauf(s, rd, neup, neuf, datei, tol=float(os.environ.get("TOL", "1e-6")), start=sys.argv[6] if len(sys.argv) > 6 else None, laut=os.environ.get("IL") == "1", umfang=float(os.environ.get("UMF", "0")))
