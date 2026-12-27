"""Relaxation mit Typgewichten aus den Optimalitaetsbedingungen: (w_s + w_t)/2 (C_st - lam) - P(s,t) >= t fuer alle Paare, w je Bahn (Seitentausch, Spiegelung, Drehung) in [WMIN, WMAX].
Fuer ein Minimum x mit Wert q gilt sum x_s x_t (w_s+w_t)/2 (C_st - lam) = (q - lam) sum x_s w_s, also q >= lam, sobald t >= 0.
Aufruf: m gradT0 gradS0 sekunden neue_Paare neue_Funktionen datei lam [start]   Umgebung: WMIN, WMAX, ALT, HALTEN, NEULAM"""
from maxlam2 import *
lw = ctypes.CDLL(os.path.join(HIER, "sepw.so")); lw.initw.argtypes = [I_]; lw.paarew.argtypes = [I_, fl, fl, fl, I_, il, fl, F_, F_, L_, il, il, il, fl, fl, il]; lw.paarew.restype = L_
def ipm4(s, A, c, w, nu, tol=1e-6, maxit=80, zst=0.1):
    """max t: c - w t - A v >= 0, v = (svec Z, u), Z psd, u (nu Zahlen) frei; Zeilen mit w = 0 erlaubt"""
    E, Dg = A.shape; D = Dg - nu; assert D == s.D; bl = [b[3] for b in s.bl]; so = np.cumsum([0] + s.dim); Z = [np.eye(n) * zst for n in bl]; v = np.concatenate([svec(s, Z), np.zeros(nu)]); g_ = w > 0; t = float(((c - A @ v)[g_] / w[g_]).min()) - 0.5; x = np.full(E, 1.0 / w.sum()); X = [np.eye(n) * 0.1 for n in bl]; n_ = np.maximum(c - w * t - A @ v, 0.05); N = E + sum(bl); stat = "max"
    f32 = True
    for it in range(maxit):
        rp = c - w * t - A @ v - n_; Ax = A.T @ x; Rd = [a - b for a, b in zip(smat(s, Ax[:D]), X)]; ru = Ax[D:]; rl = 1 - w @ x; mu = (n_ @ x + sum((a * b).sum() for a, b in zip(X, Z))) / N; dinf = max(max(np.abs(r).max() for r in Rd if r.size), np.abs(ru).max(initial=0)); dual = c @ x
        if mu * N < tol and np.abs(rp).max() < 1e-7 and dinf < 1e-5: stat = "ok"; break
        W = x / n_; As = A * np.sqrt(W)[:, None]; Zi = [np.linalg.inv(z) if len(z) else z for z in Z]; Zi = [(a + a.T) / 2 for a in Zi]
        def hv(q): V = smat(s, q[:D]); return np.concatenate([svec(s, [0.5 * (x_ @ a @ z_ + z_ @ a @ x_) for x_, a, z_ in zip(X, V, Zi)]), np.zeros(nu)])
        def zerlege(f32):
            if f32: M = blas.ssyrk(1.0, As.astype(np.float32).T, trans=0, lower=1).astype(np.float64, order="F")
            else: M = blas.dsyrk(1.0, As.T, trans=0, lower=1)
            for b, (n, a) in enumerate(zip(bl, so)):
                if n: ip.hs.hess(n, np.ascontiguousarray(X[b]), np.ascontiguousarray(Zi[b]), M, Dg, int(a))
            M[np.arange(Dg), np.arange(Dg)] *= 1 + (1e-13 if not f32 else 3e-6)
            return (lapack.spotrf(M.astype(np.float32, order="F"), lower=1, overwrite_a=1) if f32 else lapack.dpotrf(M, lower=1, overwrite_a=1))[:2]
        L, info = zerlege(f32)
        if info and f32: f32 = False; L, info = zerlege(False)
        if info: stat = f"Cholesky {info}"; break
        def loes1(g):
            pc = lambda r: lapack.spotrs(L, r.astype(np.float32), lower=1)[0].astype(np.float64); z = pc(g); r = g - (A.T @ (W * (A @ z)) + hv(z)); g0 = np.sqrt(max(g @ pc(g), 0)) + 1e-300; p = None; rz = None; rn = 0
            for i in range(25):
                h = pc(r); rn = r @ h
                if rn <= 0 or np.sqrt(rn) < 1e-10 * g0: return z, True
                p = h if p is None else h + rn / rz * p; rz = rn; q_ = A.T @ (W * (A @ p)) + hv(p); al = rz / (p @ q_); z = z + al * p; r = r - al * q_
            return z, np.sqrt(max(rn, 0)) < 1e-6 * g0
        def lo(r):
            nonlocal L, f32
            if f32:
                z, ok = loes1(r)
                if ok: return z
                f32 = False; L, info = zerlege(False)
            return lapack.dpotrs(L, r, lower=1)[0]
        AW = A.T @ (W * w); MU = lo(AW); S = (W * w * w).sum() - AW @ MU
        def richtung(sig, k=None):
            m_ = sig * mu; ko = 0 if k is None else k[2] * k[3]; r1 = (m_ - ko - x * rp) / n_ - x; Rb = [m_ * zi - xx - r for zi, xx, r in zip(Zi, X, Rd)]
            if k is not None:
                for b in range(len(bl)): T = k[5][b] @ k[4][b] @ Zi[b]; Rb[b] = Rb[b] - (T + T.T) / 2
            g = np.concatenate([svec(s, Rb), -ru]) - A.T @ r1; dt = (rl - w @ r1 - MU @ g) / S; dv = lo(g) - MU * dt; Ad = A @ dv; dn = rp - w * dt - Ad; dx = r1 + W * (Ad + w * dt); dZ = smat(s, dv[:D]); dX = []
            for b in range(len(bl)):
                T = X[b] @ dZ[b] @ Zi[b]; Y = m_ * Zi[b] - X[b] - (T + T.T) / 2
                if k is not None: T = k[5][b] @ k[4][b] @ Zi[b]; Y = Y - (T + T.T) / 2
                dX.append(Y)
            return dv, dt, dn, dx, dZ, dX
        def schritt(v, dv): k = dv < 0; return 1 / float((-dv[k] / v[k]).max()) if k.any() else 1e9
        def schrittM(V, dV):
            a = 1e9
            for v_, dv in zip(V, dV):
                if len(v_) == 0: continue
                Lc = np.linalg.cholesky(v_); T = solve_triangular(Lc, dv, lower=True); T = solve_triangular(Lc, T.T, lower=True); e = np.linalg.eigvalsh((T + T.T) / 2)[0]; a = min(a, 1e9 if e >= 0 else -1 / e)
            return a
        try:
            k = richtung(0.0); ap = min(1, schritt(n_, k[2]), schrittM(Z, k[4])); ad = min(1, schritt(x, k[3]), schrittM(X, k[5])); mua = ((n_ + ap * k[2]) @ (x + ad * k[3]) + sum(((z + ap * a) * (u + ad * b)).sum() for z, a, u, b in zip(Z, k[4], X, k[5]))) / N; sig = min(1.0, max(1e-4, (mua / mu)) ** 2 if min(ap, ad) > 0.1 else 0.5)
            k = richtung(sig, k); g = 0.9 + 0.09 * min(ap, ad); ap = min(1.0, g * min(schritt(n_, k[2]), schrittM(Z, k[4]))); ad = min(1.0, g * min(schritt(x, k[3]), schrittM(X, k[5])))
        except np.linalg.LinAlgError as ex: stat = str(ex); break
        v = v + ap * k[0]; t += ap * k[1]; n_ = n_ + ap * k[2]; x = x + ad * k[3]; Z = smat(s, v[:D]); X = [u + ad * b for u, b in zip(X, k[5])]
    return t, Z, v[D:], x, n_, dual, stat, it
class Wl(Max):
    def __init__(s, m, lam, schaetz):
        super().__init__(m, schaetz); lw.initw(m); r = s.r; kl = np.minimum(r.kl, r.kl[r.revf]); kl = np.minimum(kl, kl[kl]); s.bvert, s.bnr = np.unique(kl, return_inverse=True); s.nw = len(s.bvert); s.l0 = lam; s.cf = r.c.astype(np.float32).copy(); s.metrik()
        # Selbstkosten je Bahn fuer die Diagonale
    def zeilenw(s, k, c):
        """Spalten der Gewichte: A_w = -(C - lam)/2 (e_s + e_t)"""
        n = len(c); A = np.zeros((n, s.nw)); i = np.arange(n); np.add.at(A, (i, s.bnr[k[1]]), -(c - s.l0) / 2); np.add.at(A, (i, s.bnr[k[2]]), -(c - s.l0) / 2); return A
    def suchew(s, K1, K2, w, schw, mx=3_000_000):
        r = s.r; nz = s.nd * len(r.reps); mi = np.empty(nz, np.float32); ar = np.empty(nz, np.int32); a, b, c, v = np.empty(mx, np.int32), np.empty(mx, np.int32), np.empty(mx, np.int32), np.empty(mx, np.float32)
        n = lw.paarew(s.nd, s.cf, np.ascontiguousarray(K1, np.float32), np.ascontiguousarray(K2, np.float32), len(r.reps), r.reps, w[s.bnr].astype(np.float32), s.l0, schw, mx, a, b, c, v, mi, ar); q = min(n, mx); return n, a[:q].copy(), b[:q].copy(), c[:q].copy(), v[:q].copy(), mi, ar
def laufw(s, sek, neup, neuf, datei, grad0, start=None, wmin=0.1, wmax=3.0, alt=5, halten=0.25, tolz=1e-4, tolf=1e-7, tolip=1e-5, dinkel=True):
    r = s.r; nr = len(r.reps); t0 = time.time(); leer = lambda L: np.array(L + [None], dtype=object)[:-1]; Kalt = None; rng = np.random.default_rng(0)
    if start: z = np.load(start, allow_pickle=True); keys = np.unique(np.concatenate([z["keys"], s.diag])); s.K = [np.array(a, float) for a in z["K"]]; s.ortho(1e-9)
    else: s.anfang(*grad0); K0 = np.zeros((s.nd, s.n2, s.n2)); q = r.suche(K0, K0, 0.0, -1.0); d = np.repeat(np.arange(s.nd), nr).astype(np.int32); k = np.unique(r.kanon(d, np.tile(r.reps, s.nd), q[6])); keys = np.unique(np.concatenate([s.diag, rng.choice(k, min(len(k), neup), replace=False)]))
    rd = 0
    while time.time() - t0 < sek:
        t1 = time.time(); kk = r.aus_schluessel(keys); C = r.cwert(*kk).astype(float); A = np.hstack([s.zeilen(*kk), s.zeilenw(kk, C)]); I = np.eye(s.nw); A = np.vstack([A, np.hstack([np.zeros((s.nw, s.D)), -I]), np.hstack([np.zeros((s.nw, s.D)), I])]); c = np.concatenate([C - s.l0, np.full(s.nw, 1 - wmin), np.full(s.nw, wmax - 1)]); wt = np.concatenate([np.ones(len(C)), np.zeros(2 * s.nw)])
        t, Z, u, x, n_, du, stat, it = ipm4(s, A, c, wt, s.nw, tol=tolip); t3 = time.time(); w = 1 + u; xp = x[:len(C)]; K1, K2 = s.k12(Z); q = s.suchew(K1, K2, w, t - 1e-5); mi, ar = q[5], q[6]; ew, F = s.neue(kk, xp, np.zeros(0), neuf, tolf)
        if q[0] < 3_000_000: kn, vv = r.kanon(q[1], q[2], q[3]), q[4]
        else: z = np.flatnonzero(mi < t - 1e-5); kn = r.kanon((z // nr).astype(np.int32), r.reps[z % nr], ar[z]); vv = mi[z]
        o = np.argsort(vv, kind="stable"); kn, vv = kn[o], vv[o] - t; _, i = np.unique(kn, return_index=True); i = np.sort(i); kn, vv = kn[i], vv[i]; f = ~np.isin(kn, keys); kn, vv = kn[f], vv[f]; vm = float(vv.min()) if len(vv) else 0.0; evs = [np.linalg.eigvalsh(z) if len(z) else np.zeros(0) for z in Z]
        # mittleres Gewicht der dualen Loesung: Schaetzung fuer das groesste lam
        mw = float(xp @ (w[s.bnr[kk[1]]] + w[s.bnr[kk[2]]]) / 2); est = s.l0 + t / mw
        print(f"R {rd} lam0 {s.l0:.5f} Paare {len(C)} D {s.D}+{s.nw} t {t:.6f} {stat} {it} geschaetzt lam {est:.6f} | verletzt {len(kn)} kl {vm:.2e} | kl.EW {ew.min():.1e} neu {sum(f.shape[1] for f in F)} | aktiv {(xp > 1e-6).sum()} w {np.quantile(w, [0, .1, .5, .9, 1]).round(2).tolist()} Raenge {[int((e > 1e-4).sum()) for e in evs]} n {[b[3] for b in s.bl]} | {t3-t1:.0f}+{time.time()-t3:.0f}s, ges {time.time()-t0:.0f}s", flush=True)
        np.savez(datei + ".tmp.npz", K=leer(list(s.K)), Z=leer(Z), keys=keys, x=xp, t=t, lam=s.l0, w=w, m=s.m, est=est); os.replace(datei + ".tmp.npz", datei); rd += 1
        if len(kn) == 0 and ew.min() > -tolf * 3 and abs(t) < 1e-5: break
        if len(kn) > neup: zl = kn // s.n3; pos = np.zeros(len(kn), int); od = np.argsort(zl, kind="stable"); a = zl[od]; an = np.r_[0, np.flatnonzero(a[1:] != a[:-1]) + 1]; rk = np.arange(len(a)) - np.repeat(an, np.diff(np.r_[an, len(a)])); pos[od] = rk; g = np.flatnonzero(pos < 3); kn = kn[g][:neup]
        weg = (n_[:len(C)] > halten) & (xp < 1e-7) & ~np.isin(keys, s.diag); keys = np.concatenate([keys[~weg], kn]); neuK = []; Kneu = []
        for b, (k, z) in enumerate(zip(s.K, Z)):
            if len(z):
                e, Q = np.linalg.eigh(z); g = e > tolz; V = k @ Q[:, g]; S = V * np.sqrt(e[g])
                if Kalt is not None and Kalt[b].shape[1]: a1 = s.U[b].T @ (s.Gm[b] @ V); a2 = s.U[b].T @ (s.Gm[b] @ Kalt[b]); qv = np.linalg.qr(np.hstack([a1, s.U[b].T @ (s.Gm[b] @ F[b])]))[0] if a1.shape[1] + F[b].shape[1] else np.zeros((a2.shape[0], 0)); a2 = a2 - qv @ (qv.T @ a2); uu, sv, _ = np.linalg.svd(a2, full_matrices=False); uu = uu[:, sv > 1e-4][:, :alt]; neuK.append(np.hstack([V, F[b], s.U[b] @ uu]))
                else: neuK.append(np.hstack([V, F[b]]))
                Kneu.append(S)
            else: neuK.append(F[b]); Kneu.append(np.zeros((s.r.bl[b][3], 0)))
        Kalt = Kneu; s.K = neuK; s.ortho(1e-7)
        if dinkel: s.l0 = est
if __name__ == "__main__":
    m, g1, g2 = [int(a) for a in sys.argv[1:4]]; sek = float(sys.argv[4]); np_, nf_ = int(sys.argv[5]), int(sys.argv[6]); lam = float(sys.argv[8]); s = Wl(m, lam, lam); laufw(s, sek, np_, nf_, sys.argv[7], (g1, g2), sys.argv[9] if len(sys.argv) > 9 else None, wmin=float(os.environ.get("WMIN", 0.1)), wmax=float(os.environ.get("WMAX", 3)), alt=int(os.environ.get("ALT", 5)), halten=float(os.environ.get("HALTEN", 0.25)), dinkel=os.environ.get("DINKEL", "1") == "1")
