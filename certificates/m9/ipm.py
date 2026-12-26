"""max lam: C_e - lam - <Q_e,Z> >= 0 (e in Liste), Z psd. Primal-duales Innere-Punkte-Verfahren (HKM), Schnittebenen aussen herum.
Aufruf: m gradT gradS runden neu [datei]"""
from rel import *
from scipy.linalg import blas, lapack, solve_triangular
hs = ctypes.CDLL(os.path.join(HIER, 'hess.so')); hs.hess.argtypes = [I_, db, db, np.ctypeslib.ndpointer(np.float64, flags='F'), L_, L_]
def ipm(s, A, c, tol=1e-6, maxit=60, laut=False, start=None):
    E, D = A.shape; bl = [b[3] for b in s.bl]; N = E + sum(bl); so = np.cumsum([0] + s.dim)
    Z = [np.eye(n) * (0.05 if s.bl[i][0] == "t" else 0.05) for i, n in enumerate(bl)]; zv = svec(s, Z); lam = float((c - A @ zv).min()) - 1.0; x = np.full(E, 1.0 / E); X = [np.eye(n) * 0.1 for n in bl]
    if start is not None: Z = [z + np.eye(len(z)) * start[1] for z in start[0]]; zv = svec(s, Z); lam = float((c - A @ zv).min()) - start[1] * 5
    n_ = c - lam - A @ zv; t0 = time.time()
    for it in range(maxit):
        rp = c - lam - A @ zv - n_; Rd = smat(s, A.T @ x); Rd = [a - b for a, b in zip(Rd, X)]; rl = 1 - x.sum(); mu = (n_ @ x + sum((a * b).sum() for a, b in zip(X, Z))) / N; gap = float(c @ x) - lam
        dinf = max(np.abs(r).max() for r in Rd) if Rd else 0
        if laut: print(f"   {it:3d} lam {lam:.7f} dual {c @ x:.7f} mu {mu:.1e} rp {np.abs(rp).max():.1e} Rd {dinf:.1e} rl {abs(rl):.1e} {time.time()-t0:.0f}s", flush=True)
        if mu * N < tol and np.abs(rp).max() < 1e-7 and dinf < 1e-6: break
        w = x / n_; B = A * np.sqrt(w)[:, None]; M = blas.dsyrk(1.0, B, trans=1, lower=1) if B.flags.f_contiguous else blas.dsyrk(1.0, B.T, trans=0, lower=1)
        Zi = [np.linalg.inv(z) for z in Z]; Zi = [(a + a.T) / 2 for a in Zi]
        for b, (n, a) in enumerate(zip(bl, so)):
            hs.hess(n, X[b], Zi[b], M, D, int(a))
        a1 = A.T @ w; w1 = w.sum(); M[np.arange(D), np.arange(D)] *= 1 + 1e-13; L, info = lapack.dpotrf(M, lower=1, overwrite_a=1)
        if info: print("   Cholesky", info); break
        lo = lambda r: lapack.dpotrs(L, r, lower=1)[0]; u1 = lo(a1); nen = w1 - a1 @ u1
        def richtung(sig, dZa=None, dXa=None, dna=None, dxa=None):
            m_ = sig * mu; ko = 0 if dna is None else dna * dxa; r1 = (m_ - ko - x * rp) / n_ - x; Rb = [m_ * zi - xx - r for zi, xx, r in zip(Zi, X, Rd)]
            if dZa is not None:
                for b in range(len(bl)): T = dXa[b] @ dZa[b] @ Zi[b]; Rb[b] = Rb[b] - (T + T.T) / 2
            g = svec(s, Rb) - A.T @ r1; gl = rl - r1.sum()                                            # M dz + a1 dl = g,  a1 dz + w1 dl = gl
            dl = (gl - u1 @ g) / nen; dz = lo(g) - dl * u1; dn = rp - dl - A @ dz; dx = r1 + w * (A @ dz + dl) ; dZ = smat(s, dz); dX = []
            for b in range(len(bl)): T = X[b] @ dZ[b] @ Zi[b]; Y = m_ * Zi[b] - X[b] - (T + T.T) / 2; Y = Y if dZa is None else Y - (lambda T: (T + T.T) / 2)(dXa[b] @ dZa[b] @ Zi[b]); dX.append(Y)
            return dz, dl, dn, dx, dZ, dX
        def schritt(v, dv): k = dv < 0; return min(1.0, 1 / max(1e-300, float((-dv[k] / v[k]).max()))) if k.any() else 1.0
        def schrittM(V, dV):
            a = 1.0
            for v, dv in zip(V, dV): Lc = np.linalg.cholesky(v); T = solve_triangular(Lc, dv, lower=True); T = solve_triangular(Lc, T.T, lower=True); e = np.linalg.eigvalsh((T + T.T) / 2)[0]; a = min(a, 1.0 if e >= -1e-300 else -1 / e)
            return a
        dz, dl, dn, dx, dZ, dX = richtung(0.0); ap = min(schritt(n_, dn), schrittM(Z, dZ)); ad = min(schritt(x, dx), schrittM(X, dX)); mua = ((n_ + ap * dn) @ (x + ad * dx) + sum(((z + ap * a) * (q + ad * b)).sum() for z, a, q, b in zip(Z, dZ, X, dX))) / N; sig = min(1.0, max(1e-4, (mua / mu)) ** 2 if min(ap, ad) > 0.1 else 0.5)
        dz, dl, dn, dx, dZ, dX = richtung(sig, dZ, dX, dn, dx); g = 0.9 + 0.09 * min(ap, ad); ap = min(1.0, g * min(1 / g, min(schritt(n_, dn), schrittM(Z, dZ)))); ad = min(1.0, g * min(1 / g, min(schritt(x, dx), schrittM(X, dX))))
        ap = ap * (1 if ap < 1 else 0.999); ad = ad * (1 if ad < 1 else 0.999); zv = zv + ap * dz; lam += ap * dl; n_ = n_ + ap * dn; x = x + ad * dx; Z = smat(s, zv); X = [q + ad * b for q, b in zip(X, dX)]
    return lam, Z, x, n_, float(c @ x)
def schnitt(s, runden, neu, laut=True, datei=None, halten=1.0, tol=1e-6, start=None):
    """Schnittebenen; Rueckgabe untere und obere Schranke fuer das groesste lam"""
    Z = [np.zeros((n, n)) for _, _, _, n in s.bl]; keys = np.zeros(0, np.int64); best = -1e9; t0 = time.time(); A = np.zeros((0, s.D)); rng = np.random.default_rng(0)
    if start is not None: keys = start; s.diag = np.unique(s.kanon(np.zeros(len(s.reps), np.int32), s.reps, s.reps)); keys = np.unique(np.concatenate([keys, s.diag]))
    else:
        nr = len(s.reps); K1, K2 = s.k12(Z); r = s.suche(K1, K2, 0.0, -1.0); d = np.repeat(np.arange(s.nd), nr).astype(np.int32); keys = np.unique(s.kanon(d, np.tile(s.reps, s.nd), r[6])); z = min(len(keys), neu); s.diag = np.unique(s.kanon(np.zeros(nr, np.int32), s.reps, s.reps)); keys = np.unique(np.concatenate([s.diag, rng.choice(keys, z, replace=False), s.kanon(rng.integers(0, s.nd, neu).astype(np.int32), rng.integers(0, s.n3, neu).astype(np.int32), rng.integers(0, s.n3, neu).astype(np.int32))]))
    k = s.aus_schluessel(keys); A = s.zeilen(*k); c = s.cwert(*k)
    for rd in range(runden):
        lam, Z, x, n_, ob = ipm(s, A, c, tol=tol); K1, K2 = s.k12(Z); r = s.suche(K1, K2, lam, -1e9 if False else -1e-5, mx=3_000_000); mi, ar = r[5], r[6]; v = float(mi.min()); best = max(best, lam + min(0, v))
        if laut: print(f"Runde {rd} Paare {len(c)} lam {lam:.6f} dual {ob:.6f} kleinste Luecke {v:.2e} verletzt {r[0]} sichere Schranke {best:.6f} aktiv {(x > 1e-7).sum()} Raenge {[int((np.linalg.eigvalsh(z) > 1e-4).sum()) for z in Z]} {time.time()-t0:.0f}s", flush=True)
        if datei: np.savez(datei, keys=keys, x=x, lam=lam, best=best, ob=ob, **{f"Z{i}": z for i, z in enumerate(Z)})
        if v > -2e-5: break
        nr = len(s.reps); z = np.flatnonzero(mi < -1e-5); d = (z // nr).astype(np.int32); ks = s.kanon(d, s.reps[z % nr], ar[z]); vv = mi[z]
        if r[0] <= 3_000_000 and len(z) < neu: ks = np.concatenate([ks, s.kanon(r[1], r[2], r[3])]); vv = np.concatenate([vv - 1, r[4]])
        o = np.argsort(vv); ks = ks[o]; _, i = np.unique(ks, return_index=True); ks = ks[np.sort(i)]; ks = ks[~np.isin(ks, keys)][:neu]
        weg = (n_ > halten) & (x < 1e-7) & ~np.isin(keys, s.diag); keys = np.concatenate([keys[~weg], ks]); k = s.aus_schluessel(ks); A = np.vstack([A[~weg], s.zeilen(*k)]); c = np.concatenate([c[~weg], s.cwert(*k)])
    return best, ob, Z, keys, x
if __name__ == "__main__":
    m, gt, gs, rd, neu = [int(a) for a in sys.argv[1:6]]; s = Rel(m, gt, gs); schnitt(s, rd, neu, datei=sys.argv[6] if len(sys.argv) > 6 else None)
