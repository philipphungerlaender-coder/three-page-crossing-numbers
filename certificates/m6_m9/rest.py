"""Rest R bei festem exakten Teil: C - lam0 - P_exakt - R >= t, R psd aus Funktionen, die auf allen optimalen Typen verschwinden.
Aufruf: q.npz (aus exq.py) aus.npz runden neue_Paare neue_Funktionen [start.npz]
Umgebung: AL, E0, O0, N1 (Gram-Vorgabe), ZIEL=t (Spur minimieren bei festem Abstand) sonst t maximieren"""
from exq import *
class Teil:
    """exakter Teil als Liste von T- und S-Funktionen (Gewicht, Tafel h x T ganzzahlig)"""
    def __init__(s, m, qi, N, al, E0, O0, N1):
        s.m, s.k, s.n2, s.N = m, m // 3, 1 << m, N; q = qi.reshape(3, m, s.n2).astype(object).astype(np.int64); s.q = q; al, E0, O0, N1 = [Fr(x) for x in (al, E0, O0, N1)]; s.T = []; s.S = []; k = s.k; sh = lambda a, g: np.roll(a, g, axis=0)                 # a(h - g)
        for rho in range(k):
            g = [rho + k * i for i in range(3)]; a = [sum(sh(q[c], x) for c in range(3)) for x in g]; assert (a[0] + a[1] + a[2] == 0).all(); w = 1 / (27 * al * N * N); s.T += [(3 * w, a[2]), (w, a[0] - a[1])]
            fe = sum(sh(q[0] - 2 * q[1] + q[2], x) for x in g); fo = sum(sh(q[0] - q[2], x) for x in g); s.S += [(1 / (54 * E0 * N * N), fe), (1 / (18 * O0 * N * N), fo)]
            nul = [sum(sh(q[c], g[i]) for i in range(3) for c in range(3) if (c + i) % 3 == x) for x in range(3)]; assert all((y == 0).all() for y in nul)
            f = [sum(sh(q[c], g[i]) for i in range(3) for c in range(3) if (c - i) % 3 == x) for x in range(3)]; w = 1 / (9 * N1 * N * N); s.S += [(w / 3, 2 * f[2] - f[0] - f[1]), (w, f[0] - f[1])]
        def kurz(L):
            o = []
            for w, a in L:
                t = int(np.gcd.reduce(np.abs(a).reshape(-1)))
                if t: o.append((w * t * t, a // t))
            return o
        s.T, s.S = kurz(s.T), kurz(s.S)
    def tafeln(s, g=0):
        nd = s.m // 2 + 1; A = np.zeros((nd, s.n2, s.n2)); B = np.zeros_like(A)
        for d in range(nd):
            for w, a in s.T: A[d] += float(w) * np.outer(a[g].astype(float), a[(g + d) % s.m].astype(float))
            for w, a in s.S: B[d] += float(w) * np.outer(a[g].astype(float), a[(g + d) % s.m].astype(float))
        return A, B
def rand_opt(e, x, N):
    """genau: N (C - lam0) - Q >= 0 fuer alle t; Rueckgabe kleinster Wert ausserhalb der Gleichheit"""
    r, m = e.r, e.m; pot = 3 ** np.arange(m); alle = np.arange(r.n3, dtype=np.int32); mi = None; nul = 0
    for f0 in (int(x.I @ pot), int(x.II @ pot)):
        F = np.full(r.n3, f0, np.int32)
        for h in range(m):
            Q = x.wert(x.qi, h, alle)
            c = np.minimum(r.cwert(np.zeros(r.n3, np.int32), F, alle), r.cwert(np.zeros(r.n3, np.int32), alle, F)) if h == 0 else r.cwert(np.full(r.n3, h, np.int32), F, alle) if h <= m // 2 else r.cwert(np.full(r.n3, m - h, np.int32), alle, F)
            sl = (c.astype(np.int64) - int(e.lam)) * N - Q; assert e.lam == int(e.lam); nul += int((sl == 0).sum()); a = sl.min(); b = sl[sl != 0].min(); mi = (min(a, mi[0]), min(b, mi[1])) if mi else (a, b)
    return mi, nul
class RestAd(ExAd):
    def __init__(s, m, teil, laut=True):
        g = os.environ.pop("GRAM", None); super().__init__(m, laut=False)
        if g: os.environ["GRAM"] = g
        r = s.r; pot = 3 ** np.arange(m); I = np.repeat([2, 1, 0], m // 3); J = I.copy(); J[0], J[-1] = I[-1], I[0]; perms = list(itertools.permutations(range(3))); s.optf = np.array(sorted({int(np.array(p)[x] @ pot) for p in perms for x in (I, J)}), np.int32); s.kb = [b[1] for b in kernbed(r, [[(0, int(f))] for f in s.optf])]
        s.teil = teil; A, B = teil.tafeln(); s.A0, s.B0 = A, B; s.P1, s.P2 = A + 2 / 3 * B, A - B / 3; s.kq = tuple(np.zeros(0, np.int32) for _ in range(3)); s.cq = np.zeros(0); s.nk = np.zeros(0, np.int64); s.istopt = np.isin(np.arange(s.n3), s.optf); s.diag = np.array([k for k in s.diag if not s.istopt[(int(k) // s.n3) % s.n3]])
        if laut: print("Rest: Bedingungen je Block", [b[3] - len(v) for b, v in zip(r.bl, s.kb)], "T-Fkt", len(teil.T), "S-Fkt", len(teil.S), flush=True)
    def cost(s, k): o = np.empty(len(k[0])); lb.werte(len(o), *k, np.ascontiguousarray(s.P1), np.ascontiguousarray(s.P2), o); return s.r.cwert(*k) - s.lam - o
def ipm_spur(s, A, c, t, W, tol=1e-6, maxit=80, laut=False, zst=0.1):
    """min <W,Z> mit c - A z >= t, Z psd"""
    E, D = A.shape; bl = [b[3] for b in s.bl]; so = np.cumsum([0] + s.dim); Z = [np.eye(n) * zst for n in bl]; zv = svec(s, Z); wv = svec(s, W); c = c - t; n_ = np.maximum(c - A @ zv, 0.1); x = np.full(E, 0.1 / E); X = [np.eye(n) * 0.5 * (np.trace(w) / max(1, n)) for n, w in zip(bl, W)]; N = E + sum(bl); t0 = time.time(); stat = ""
    for it in range(maxit):
        rp = c - A @ zv - n_; Rd = [w + a - b for w, a, b in zip(W, smat(s, A.T @ x), X)]; mu = (n_ @ x + sum((a * b).sum() for a, b in zip(X, Z))) / N; dinf = max(np.abs(r).max() for r in Rd if r.size); wert = wv @ zv; dual = -(c @ x)
        if laut: print(f"   {it:3d} spur {wert:.6f} dual {dual:.6f} mu {mu:.1e} rp {np.abs(rp).max():.1e} Rd {dinf:.1e} {time.time()-t0:.0f}s", flush=True)
        if mu * N < tol * max(1, wert) and np.abs(rp).max() < 1e-7 and dinf < 1e-5: stat = "ok"; break
        G = x / n_; M = blas.dsyrk(1.0, (A * np.sqrt(G)[:, None]).T, trans=0, lower=1); Zi = [np.linalg.inv(z) if len(z) else z for z in Z]; Zi = [(a + a.T) / 2 for a in Zi]
        for b, (n, a) in enumerate(zip(bl, so)):
            if n: ip.hs.hess(n, np.ascontiguousarray(X[b]), np.ascontiguousarray(Zi[b]), M, D, int(a))
        M[np.arange(D), np.arange(D)] *= 1 + 1e-13; L, info = lapack.dpotrf(M, lower=1, overwrite_a=1)
        if info: stat = f"Cholesky {info}"; break
        def richtung(sig, k=None):
            m_ = sig * mu; ko = 0 if k is None else k[1] * k[2]; r1 = (m_ - ko - x * rp) / n_ - x; Rb = [m_ * zi - xx - r for zi, xx, r in zip(Zi, X, Rd)]
            if k is not None:
                for b in range(len(bl)): T = k[4][b] @ k[3][b] @ Zi[b]; Rb[b] = Rb[b] - (T + T.T) / 2
            dz = lapack.dpotrs(L, svec(s, Rb) - A.T @ r1, lower=1)[0]; dn = rp - A @ dz; dx = r1 + G * (A @ dz); dZ = smat(s, dz); dX = []
            for b in range(len(bl)):
                T = X[b] @ dZ[b] @ Zi[b]; Y = m_ * Zi[b] - X[b] - (T + T.T) / 2
                if k is not None: T = k[4][b] @ k[3][b] @ Zi[b]; Y = Y - (T + T.T) / 2
                dX.append(Y)
            return dz, dn, dx, dZ, dX
        def schritt(v, dv): k = dv < 0; return 1 / float((-dv[k] / v[k]).max()) if k.any() else 1e9
        def schrittM(V, dV):
            a = 1e9
            for v, dv in zip(V, dV):
                if len(v) == 0: continue
                Lc = np.linalg.cholesky(v); T = solve_triangular(Lc, dv, lower=True); T = solve_triangular(Lc, T.T, lower=True); e = np.linalg.eigvalsh((T + T.T) / 2)[0]; a = min(a, 1e9 if e >= 0 else -1 / e)
            return a
        try:
            k = richtung(0.0); ap = min(1, schritt(n_, k[1]), schrittM(Z, k[3])); ad = min(1, schritt(x, k[2]), schrittM(X, k[4])); mua = ((n_ + ap * k[1]) @ (x + ad * k[2]) + sum(((z + ap * a) * (u + ad * b)).sum() for z, a, u, b in zip(Z, k[3], X, k[4]))) / N; sig = min(1.0, max(1e-4, (mua / mu)) ** 2 if min(ap, ad) > 0.1 else 0.5); k = richtung(sig, k); g = 0.9 + 0.09 * min(ap, ad); ap = min(1.0, g * min(schritt(n_, k[1]), schrittM(Z, k[3]))); ad = min(1.0, g * min(schritt(x, k[2]), schrittM(X, k[4])))
        except np.linalg.LinAlgError as ex: stat = str(ex); break
        zv = zv + ap * k[0]; n_ = n_ + ap * k[1]; x = x + ad * k[2]; Z = smat(s, zv); X = [u + ad * b for u, b in zip(X, k[4])]
    return wert, Z, x, n_, dual, stat, it
def lauf_rest(s, runden, neup, neuf, datei, start=None, ziel=None, tolz=1e-4, tolip=1e-4, halten=1.0, gew=None, fest=False):
    """ziel None: t maximieren; sonst Spur (mit Gewichten gew je Block, Matrix in der Metrik-Basis) minimieren bei Abstand ziel"""
    r = s.r; nr = len(r.reps); t0 = time.time(); rng = np.random.default_rng(0); leer = lambda L: np.array(L + [None], dtype=object)[:-1]; reps = r.reps[~s.istopt[r.reps]]; nr = len(reps)
    def ohneopt(k): _, f, h = r.aus_schluessel(k); return ~(s.istopt[f] | s.istopt[h])
    z = np.load(start, allow_pickle=True); s.K = [np.array(a, float) for a in z["K"]]; s.ortho(1e-7); keys = np.unique(np.concatenate([z["keys"], s.diag])); keys = keys[ohneopt(keys)]
    for rd in range(runden):
        t1 = time.time(); kk = r.aus_schluessel(keys); A = s.zeilen(*kk); c = s.cost(kk); t2 = time.time()
        if ziel is None: t, Z, x, n_, y_, du, stat, it = ipm_eq(s, A, c, np.ones(len(c)), np.zeros((0, s.D)), np.zeros(0), tol=tolip); wert = t; tt = t; pr = x; nl = n_ + 0
        else:
            W = [k.T @ (gm @ k) if gew is None else k.T @ (gm @ (g_ @ (gm @ k))) for k, gm, g_ in zip(s.K, s.Gm, gew or s.Gm)]; W = [(w + w.T) / 2 for w in W]; wert, Z, x, n_, du, stat, it = ipm_spur(s, A, c, ziel, W, tol=tolip); tt = ziel
        t3 = time.time(); K1, K2 = s.k12(Z); sw = tt - 1e-5; q = r.suche(K1 + s.P1, K2 + s.P2, s.lam, sw, mx=8_000_000, reps=reps); mi, ar = q[5], q[6]; M = r.adjungiert(*kk, x); mi_e = []; F = []
        for b, (G, u) in enumerate(zip(M, s.U)):
            G = u.T @ G @ u
            if ziel is not None: G = G + (np.eye(len(G)) if gew is None else u.T @ (s.Gm[b] @ gew[b] @ s.Gm[b]) @ u)
            e, Q = np.linalg.eigh((G + G.T) / 2); mi_e.append(e[0]); zz = 0 if fest else min(neuf, int((e < -1e-6).sum())); F.append(u @ Q[:, :zz])
        if q[0] < 3_000_000: kn, vv = r.kanon(q[1], q[2], q[3]), q[4]
        else: zz = np.flatnonzero(mi < sw); kn = r.kanon((zz // nr).astype(np.int32), reps[zz % nr], ar[zz]); vv = mi[zz]
        w = ohneopt(kn); kn, vv = kn[w], vv[w]; o = np.argsort(vv, kind="stable"); kn, vv = kn[o], vv[o]; _, i = np.unique(kn, return_index=True); i = np.sort(i); kn, vv = kn[i], vv[i]; f = ~np.isin(kn, keys); kn, vv = kn[f], vv[f]; evs = [np.linalg.eigvalsh(z) if len(z) else np.zeros(0) for z in Z]
        print(f"R {rd} Paare {len(c)} D {s.D} {'t' if ziel is None else 'Spur'} {wert:.6f} dual {du:.6f} {stat} {it} | verletzt {len(kn)} kl {vv.min() if len(vv) else 0:.2e} | kl.EW {min(mi_e):.1e} neue Fkt {sum(f.shape[1] for f in F)} | aktiv {(x > 1e-6).sum()} Raenge {[int((e > 1e-3).sum()) for e in evs]} n {[b[3] for b in s.bl]} | {t2-t1:.0f}+{t3-t2:.0f}+{time.time()-t3:.0f}s, ges {time.time()-t0:.0f}s", flush=True)
        np.savez(datei + ".tmp.npz", K=leer(list(s.K)), Z=leer(Z), keys=keys, x=x, t=tt, wert=wert, m=s.m, verletzt=len(kn), kl=vv.min() if len(vv) else 0.0); os.replace(datei + ".tmp.npz", datei)
        if len(kn) == 0 and (fest or min(mi_e) > -1e-5 or (ziel is None and t > float(os.environ.get("GENUG", 1e9)))): return Z
        zl = kn // s.n3; pos = np.zeros(len(kn), int)
        if len(kn) > neup: od = np.argsort(zl, kind="stable"); a = zl[od]; an = np.r_[0, np.flatnonzero(a[1:] != a[:-1]) + 1]; rk = np.arange(len(a)) - np.repeat(an, np.diff(np.r_[an, len(a)])); pos[od] = rk; g = np.flatnonzero(pos < 3); kn = kn[g][:neup]
        weg = (n_ - (tt if ziel is None else 0) > halten) & (x < 1e-7) & ~np.isin(keys, s.diag); keys = np.concatenate([keys[~weg], kn])
        if not fest:
            neuK = []
            for b, (k, z) in enumerate(zip(s.K, Z)):
                if len(z): e, Q = np.linalg.eigh(z); g = e > tolz; neuK.append(np.hstack([k @ (Q[:, g]), F[b]]))
                else: neuK.append(F[b])
            s.K = neuK; s.ortho()
    return Z
if __name__ == "__main__":
    qd, aus, rd, neup, neuf = sys.argv[1], sys.argv[2], int(sys.argv[3]), int(sys.argv[4]), int(sys.argv[5]); z = np.load(qd); m, N = int(z["m"]), int(z["N"]); par = [Fr(os.environ.get(a, b)) for a, b in (("AL", "3"), ("E0", "3/2"), ("O0", "1/2"), ("N1", "1"))]; T = Teil(m, z["qi"], N, *par); s = RestAd(m, T); x = Exakt(s, {}); x.qi = z["qi"]
    # Proben: Invarianz des exakten Teils, P(e, t) = Q(t), Vorzeichen an den optimalen Typen
    A, B = T.tafeln(); print("Invarianz", max(max(np.abs(a - b).max() for a, b in zip((A, B), T.tafeln(g))) for g in range(1, m))); f = np.arange(s.n3, dtype=np.int32); o = np.empty(s.n3); fe = int(x.I @ 3 ** np.arange(m)); ab = 0
    for h in range(m // 2 + 1): lb.werte(s.n3, np.full(s.n3, h, np.int32), np.full(s.n3, fe, np.int32), f, np.ascontiguousarray(s.P1), np.ascontiguousarray(s.P2), o); ab = max(ab, np.abs(o - x.wert(x.qi, h, f) / N).max())
    print("P_exakt(e, t) gegen Q:", ab, "| Abstand an den optimalen Typen (Einheiten 1/N): kleinster, kleinster ungleich 0, Nullen", rand_opt(s, x, N))
    if "NUR" in os.environ: sys.exit()
    ziel = os.environ.get("ZIEL"); lauf_rest(s, rd, neup, neuf, aus, start=sys.argv[6], ziel=None if ziel is None else float(ziel), tolz=float(os.environ.get("TOLZ", 1e-4)), tolip=float(os.environ.get("TOLIP", 1e-4)))
