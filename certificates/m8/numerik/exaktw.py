"""Wie exakt8.py (Zielwert genau, Funktionen verschwinden auf allen optimalen Verteilungen), dazu Typgewichte w wie in wlam.py; w = 1 auf den Typen der optimalen Loesungen.
Erzwungene Gleichheit: P(s,t) = (w_s + w_t)/2 (C_st - lam). Groesster Abstand t an allen uebrigen Paaren.
Aufruf: m gradT0 gradS0 sekunden neue_Paare neue_Funktionen datei [start]"""
from wlam import *
from exakt8 import Ex8
import exakt
def ipm5(s, A, c, w, nu, Aq, cq, tol=1e-6, maxit=80, zst=0.1):
    """wie ipm4, zusaetzlich Aq v = cq"""
    E, Dg = A.shape; D = Dg - nu; assert D == s.D; bl = [b[3] for b in s.bl]; so = np.cumsum([0] + s.dim); Z = [np.eye(n) * zst for n in bl]; v = np.concatenate([svec(s, Z), np.zeros(nu)]); g_ = w > 0; t = float(((c - A @ v)[g_] / w[g_]).min()) - 0.5; x = np.full(E, 1.0 / w.sum()); X = [np.eye(n) * 0.1 for n in bl]; n_ = np.maximum(c - w * t - A @ v, 0.05); y = np.zeros(len(cq)); N = E + sum(bl); stat = "max"
    f32 = len(cq) == 0
    for it in range(maxit):
        rp = c - w * t - A @ v - n_; Ax = A.T @ x + Aq.T @ y; rq = cq - Aq @ v; Rd = [a - b for a, b in zip(smat(s, Ax[:D]), X)]; ru = Ax[D:]; rl = 1 - w @ x; mu = (n_ @ x + sum((a * b).sum() for a, b in zip(X, Z))) / N; dinf = max(max(np.abs(r).max() for r in Rd if r.size), np.abs(ru).max(initial=0)); dual = c @ x + cq @ y
        if mu * N < tol and max(np.abs(rp).max(), np.abs(rq).max(initial=0)) < 1e-7 and dinf < 1e-5: stat = "ok"; break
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
        U_ = np.hstack([(A.T @ (W * w))[:, None], Aq.T]); MU = np.column_stack([lo(U_[:, i_]) for i_ in range(U_.shape[1])]) if f32 else lo(U_); S = -U_.T @ MU; S[0, 0] += (W * w * w).sum()
        def richtung(sig, k=None):
            m_ = sig * mu; ko = 0 if k is None else k[2] * k[3]; r1 = (m_ - ko - x * rp) / n_ - x; Rb = [m_ * zi - xx - r for zi, xx, r in zip(Zi, X, Rd)]
            if k is not None:
                for b in range(len(bl)): T = k[5][b] @ k[4][b] @ Zi[b]; Rb[b] = Rb[b] - (T + T.T) / 2
            g = np.concatenate([svec(s, Rb), -ru]) - A.T @ r1; h_ = np.linalg.solve(S, np.concatenate([[rl - w @ r1], rq]) - MU.T @ g); dv = lo(g) - MU @ h_; dt = h_[0]; dy = h_[1:]; Ad = A @ dv; dn = rp - w * dt - Ad; dx = r1 + W * (Ad + w * dt); dZ = smat(s, dv[:D]); dX = []
            for b in range(len(bl)):
                T = X[b] @ dZ[b] @ Zi[b]; Y = m_ * Zi[b] - X[b] - (T + T.T) / 2
                if k is not None: T = k[5][b] @ k[4][b] @ Zi[b]; Y = Y - (T + T.T) / 2
                dX.append(Y)
            return dv, dt, dn, dx, dZ, dX, dy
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
        v = v + ap * k[0]; t += ap * k[1]; n_ = n_ + ap * k[2]; x = x + ad * k[3]; Z = smat(s, v[:D]); X = [u + ad * b for u, b in zip(X, k[5])]; y = y + ad * k[6]
    return t, Z, v[D:], x, n_, y, dual, stat, it

class ExW(Ex8):
    def __init__(s, m, lam):
        super().__init__(m, lam); lw.initw(m); r = s.r; kl = np.minimum(r.kl, r.kl[r.revf]); kl = np.minimum(kl, kl[kl]); s.bvert, s.bnr = np.unique(kl, return_inverse=True); s.l0 = lam; s.cf = r.c.astype(np.float32).copy(); s.schaetz = lam
        opt = np.unique([s.bnr[f] for t in s.T for _, f in t]); s.frei = np.setdiff1d(np.arange(len(s.bvert)), opt); s.nw = len(s.frei); s.wpos = np.full(len(s.bvert), -1); s.wpos[s.frei] = np.arange(s.nw); print("Bahnen", len(s.bvert), "in optimalen Loesungen", len(opt), "freie Gewichte", s.nw, flush=True); s.metrik()
    def zeilenw(s, k, c):
        n = len(c); A = np.zeros((n, s.nw)); i = np.arange(n)
        for f in (k[1], k[2]): p = s.wpos[s.bnr[f]]; g = p >= 0; np.add.at(A, (i[g], p[g]), -(c[g] - s.l0) / 2)
        return A
    suchew = Wl.suchew
def laufx(s, sek, neup, neuf, datei, grad0, start=None, wmin=0.2, wmax=5.0, alt=5, halten=0.3, tolz=1e-5, tolf=1e-7, tolip=1e-5):
    r = s.r; nr = len(r.reps); t0 = time.time(); leer = lambda L: np.array(L + [None], dtype=object)[:-1]; Kalt = None; rng = np.random.default_rng(0)
    if start: z = np.load(start, allow_pickle=True); keys = np.unique(np.concatenate([z["keys"], s.diag])); keys = keys[~np.isin(keys, s.nk)]; s.K = [np.array(a, float) for a in z["K"]]; s.ortho(1e-7)
    else: s.anfang(*grad0); K0 = np.zeros((s.nd, s.n2, s.n2)); q = r.suche(K0, K0, 0.0, -1.0); d = np.repeat(np.arange(s.nd), nr).astype(np.int32); k = np.unique(r.kanon(d, np.tile(r.reps, s.nd), q[6])); k = k[~np.isin(k, s.nk)]; keys = np.unique(np.concatenate([s.diag, rng.choice(k, min(len(k), neup), replace=False)]))
    rd = 0; Cq = r.cwert(*s.kq).astype(float)
    while time.time() - t0 < sek:
        t1 = time.time(); kk = r.aus_schluessel(keys); C = r.cwert(*kk).astype(float); A = np.hstack([s.zeilen(*kk), s.zeilenw(kk, C)]); I = np.eye(s.nw); A = np.vstack([A, np.hstack([np.zeros((s.nw, s.D)), -I]), np.hstack([np.zeros((s.nw, s.D)), I])]); c = np.concatenate([C - s.l0, np.full(s.nw, 1 - wmin), np.full(s.nw, wmax - 1)]); wt = np.concatenate([np.ones(len(C)), np.zeros(2 * s.nw)])
        Aq = np.hstack([s.zeilen(*s.kq), s.zeilenw(s.kq, Cq)]); cq = Cq - s.l0; iq, wid = exakt.unabh(Aq, cq); t2 = time.time()
        t, Z, u, x, n_, y_, du, stat, it = ipm5(s, A, c, wt, s.nw, Aq[iq], cq[iq], tol=tolip); t3 = time.time(); w = np.ones(len(s.bvert)); w[s.frei] += u; xp = x[:len(C)]; y = np.zeros(len(cq)); y[iq] = y_; K1, K2 = s.k12(Z); schw = max(t - 1e-5, 1e-6) if t > 0 else t - 1e-5; q = s.suchew(K1, K2, w, schw); mi, ar = q[5], q[6]; ew, F = s.neue(kk, xp, y, neuf, tolf)
        if q[0] < 3_000_000: kn, vv = r.kanon(q[1], q[2], q[3]), q[4]
        else: z = np.flatnonzero(mi < schw); kn = r.kanon((z // nr).astype(np.int32), r.reps[z % nr], ar[z]); vv = mi[z]
        g = ~np.isin(kn, s.nk); kn, vv = kn[g], vv[g]; o = np.argsort(vv, kind="stable"); kn, vv = kn[o], vv[o] - t; _, i = np.unique(kn, return_index=True); i = np.sort(i); kn, vv = kn[i], vv[i]; f = ~np.isin(kn, keys); kn, vv = kn[f], vv[f]; vm = float(vv.min()) if len(vv) else 0.0; evs = [np.linalg.eigvalsh(z) if len(z) else np.zeros(0) for z in Z]
        print(f"R {rd} Paare {len(C)} D {s.D}+{s.nw} Gl {len(iq)} ({wid:.0e}) t {t:.6f} {stat} {it} | verletzt {len(kn)} kl {vm:.2e} | kl.EW {ew.min():.1e} neu {sum(f.shape[1] for f in F)} | aktiv {(xp > 1e-6).sum()} w {np.quantile(w[s.frei], [0, .1, .5, .9, 1]).round(2).tolist()} Raenge {[int((e > 1e-4).sum()) for e in evs]} n {[b[3] for b in s.bl]} | {t2-t1:.0f}+{t3-t2:.0f}+{time.time()-t3:.0f}s, ges {time.time()-t0:.0f}s", flush=True)
        np.savez(datei + ".tmp.npz", K=leer(list(s.K)), Z=leer(Z), keys=keys, x=xp, y=y, t=t, lam=s.l0, w=w, m=s.m); os.replace(datei + ".tmp.npz", datei); rd += 1
        if len(kn) == 0 and (ew.min() > -tolf * 3 or t > 1e-3): break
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
if __name__ == "__main__":
    m, g1, g2 = [int(a) for a in sys.argv[1:4]]; sek = float(sys.argv[4]); np_, nf_ = int(sys.argv[5]), int(sys.argv[6]); s = ExW(m, 7 / 3 if m == 8 else m * (m - 3) / 18); laufx(s, sek, np_, nf_, sys.argv[7], (g1, g2), sys.argv[8] if len(sys.argv) > 8 else None, wmin=float(os.environ.get("WMIN", 0.2)), wmax=float(os.environ.get("WMAX", 5)), alt=int(os.environ.get("ALT", 5)), halten=float(os.environ.get("HALTEN", 0.3)))
