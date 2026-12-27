"""Wie maxlam.py, aber schneller: im Newton-System nur Paare mit nennenswertem Gewicht, und die Funktionen der vorigen Loesung bleiben eine Runde laenger im Raum (wie bei LOBPCG).
Aufruf: m gradT0 gradS0 sekunden neue_Paare neue_Funktionen datei lam_schaetz [start]   Umgebung: GT, GS, RAUS, ALT (Zahl der alten Richtungen je Block), ZIEL (Seite: 7/3 fuer m = 8), PRUNE"""
from maxlam import *
import exakt
def ipm3(s, A, c, w, Aq, cq, tol=1e-7, maxit=80, zst=0.1, prune=1e-7):
    """max t: c - w t - A z >= 0, Aq z = cq, Z psd (wie ipm_eq, Paare mit kleinem Gewicht fehlen in der Matrix)"""
    T0_ = time.time(); E, D = A.shape; q = len(cq); bl = [b[3] for b in s.bl]; so = np.cumsum([0] + s.dim); Z = [np.eye(n) * zst for n in bl]; zv = svec(s, Z); t = float(((c - A @ zv) / w).min()) - 0.5; x = np.full(E, 1.0 / E / w.mean()); X = [np.eye(n) * 0.1 for n in bl]; y = np.zeros(q); n_ = c - w * t - A @ zv; N = E + sum(bl); stat = "max"
    s.f32 = True
    for it in range(maxit):
        rp = c - w * t - A @ zv - n_; rq = cq - Aq @ zv; Rd = [a - b for a, b in zip(smat(s, A.T @ x + Aq.T @ y), X)]; rl = 1 - w @ x; mu = (n_ @ x + sum((a * b).sum() for a, b in zip(X, Z))) / N; dinf = max(np.abs(r).max() for r in Rd if r.size); dual = c @ x + cq @ y
        if os.environ.get('LAUT'): print('   it', it, 'E', E, 'D', D, 't', round(t, 5), 'mu', mu, 'dinf', dinf, 'f32', getattr(s, 'f32', None), round(time.time() - T0_, 1), flush=True)
        if mu * N < tol and max(np.abs(rp).max(), np.abs(rq).max(initial=0)) < 1e-7 and dinf < 1e-5: stat = "ok"; break
        W = x / n_; ix = np.flatnonzero(W > prune * W.max()); As = A[ix] * np.sqrt(W[ix])[:, None]; W0 = np.zeros(E); W0[ix] = W[ix]; W = W0                                  # uebrige Paare ohne Kopplung
        Zi = [np.linalg.inv(z) if len(z) else z for z in Z]; Zi = [(a + a.T) / 2 for a in Zi]; f32 = getattr(s, "f32", True)
        def hv(v):
            V = smat(s, v); return svec(s, [0.5 * (x_ @ a @ z_ + z_ @ a @ x_) for x_, a, z_ in zip(X, V, Zi)])
        def zerlege(f32):
            if f32: M = blas.ssyrk(1.0, As.astype(np.float32).T, trans=0, lower=1).astype(np.float64, order="F")
            else: M = blas.dsyrk(1.0, As.T, trans=0, lower=1)
            for b, (n, a) in enumerate(zip(bl, so)):
                if n: ip.hs.hess(n, np.ascontiguousarray(X[b]), np.ascontiguousarray(Zi[b]), M, D, int(a))
            M[np.arange(D), np.arange(D)] *= 1 + (1e-13 if not f32 else 3e-6)
            if f32: L, info = lapack.spotrf(M.astype(np.float32, order="F"), lower=1, overwrite_a=1)
            else: L, info = lapack.dpotrf(M, lower=1, overwrite_a=1)
            return L, info
        L, info = zerlege(f32)
        if info and f32: f32 = False; L, info = zerlege(False)
        if info: stat = f"Cholesky {info}"; break
        def loes1(g):
            """CG mit der einfachgenauen Zerlegung als Vorkonditionierer"""
            pc = lambda r: lapack.spotrs(L, r.astype(np.float32), lower=1)[0].astype(np.float64); z = pc(g); r = g - (A.T @ (W * (A @ z)) + hv(z)); g0 = np.sqrt(g @ pc(g)) + 1e-300; p = None; rz = None
            for i in range(25):
                h = pc(r); rn = r @ h
                if rn <= 0 or np.sqrt(rn) < 1e-10 * g0: return z, True
                p = h if p is None else h + rn / rz * p; rz = rn; q_ = A.T @ (W * (A @ p)) + hv(p); al = rz / (p @ q_); z = z + al * p; r = r - al * q_
            return z, np.sqrt(max(rn, 0)) < 1e-6 * g0
        def lo(r):
            nonlocal L, f32
            if not f32: return lapack.dpotrs(L, r, lower=1)[0]
            R = r.reshape(D, -1); aus = np.empty_like(R)
            for i in range(R.shape[1]):
                z, ok = loes1(R[:, i])
                if not ok: f32 = False; s.f32 = False; L, info = zerlege(False); return lapack.dpotrs(L, r, lower=1)[0]
                aus[:, i] = z
            return aus.reshape(r.shape)
        U = np.hstack([(A.T @ (W * w))[:, None], Aq.T]); MU = lo(U); S = -U.T @ MU; S[0, 0] += (W * w * w).sum()
        def richtung(sig, k=None):
            m_ = sig * mu; ko = 0 if k is None else k[2] * k[3]; r1 = (m_ - ko - x * rp) / n_ - x; Rb = [m_ * zi - xx - r for zi, xx, r in zip(Zi, X, Rd)]
            if k is not None:
                for b in range(len(bl)): T = k[5][b] @ k[4][b] @ Zi[b]; Rb[b] = Rb[b] - (T + T.T) / 2
            g = svec(s, Rb) - A.T @ r1; h = np.linalg.solve(S, np.concatenate([[rl - w @ r1], rq]) - MU.T @ g); dz = lo(g) - MU @ h; dt = h[0]; dy = h[1:]; Ad = A @ dz; dn = rp - w * dt - Ad; dx = r1 + W * (Ad + w * dt); dZ = smat(s, dz); dX = []
            for b in range(len(bl)):
                T = X[b] @ dZ[b] @ Zi[b]; Y = m_ * Zi[b] - X[b] - (T + T.T) / 2
                if k is not None: T = k[5][b] @ k[4][b] @ Zi[b]; Y = Y - (T + T.T) / 2
                dX.append(Y)
            return dz, dt, dn, dx, dZ, dX, dy
        def schritt(v, dv): k = dv < 0; return 1 / float((-dv[k] / v[k]).max()) if k.any() else 1e9
        def schrittM(V, dV):
            a = 1e9
            for v, dv in zip(V, dV):
                if len(v) == 0: continue
                Lc = np.linalg.cholesky(v); T = solve_triangular(Lc, dv, lower=True); T = solve_triangular(Lc, T.T, lower=True); e = np.linalg.eigvalsh((T + T.T) / 2)[0]; a = min(a, 1e9 if e >= 0 else -1 / e)
            return a
        try:
            k = richtung(0.0); ap = min(1, schritt(n_, k[2]), schrittM(Z, k[4])); ad = min(1, schritt(x, k[3]), schrittM(X, k[5])); mua = ((n_ + ap * k[2]) @ (x + ad * k[3]) + sum(((z + ap * a) * (u + ad * b)).sum() for z, a, u, b in zip(Z, k[4], X, k[5]))) / N; sig = min(1.0, max(1e-4, (mua / mu)) ** 2 if min(ap, ad) > 0.1 else 0.5)
            k = richtung(sig, k); g = 0.9 + 0.09 * min(ap, ad); ap = min(1.0, g * min(schritt(n_, k[2]), schrittM(Z, k[4]))); ad = min(1.0, g * min(schritt(x, k[3]), schrittM(X, k[5])))
        except np.linalg.LinAlgError as ex: stat = str(ex); break
        zv = zv + ap * k[0]; t += ap * k[1]; n_ = n_ + ap * k[2]; x = x + ad * k[3]; Z = smat(s, zv); X = [u + ad * b for u, b in zip(X, k[5])]; y = y + ad * k[6]
    return t, Z, x, n_, y, dual, stat, it
def lauf2(s, sek, neup, neuf, datei, grad0, start=None, tolz=1e-4, tolip=1e-4, halten=0.25, tolf=1e-7, alt=8, prune=0):
    r = s.r; reps = r.reps[~s.aus[r.reps]]; nr = len(reps); t0 = time.time(); rng = np.random.default_rng(0); leer = lambda L: np.array(L + [None], dtype=object)[:-1]; gut = lambda k: ~(s.aus[(k // s.n3) % s.n3] | s.aus[k % s.n3]); Kalt = None
    exak = len(s.nk) > 0
    if start:
        z = np.load(start, allow_pickle=True); keys = np.unique(np.concatenate([z["keys"], s.diag])); keys = keys[gut(keys)]; keys = keys[~np.isin(keys, s.nk)]
        if "K" in z: s.K = [np.array(a, float) for a in z["K"]]; s.ortho(1e-9)
        else: s.anfang(*grad0)
    else:
        s.anfang(*grad0); K0 = np.zeros((s.nd, s.n2, s.n2)); q = r.suche(K0, K0, 0.0, -1.0, reps=reps); d = np.repeat(np.arange(s.nd), nr).astype(np.int32); k = np.unique(r.kanon(d, np.tile(reps, s.nd), q[6])); k = k[gut(k) & ~np.isin(k, s.nk)]; keys = np.unique(np.concatenate([s.diag, rng.choice(k, min(len(k), neup), replace=False)]))
    rd = 0; ob = 1e9
    while time.time() - t0 < sek:
        t1 = time.time(); kk = r.aus_schluessel(keys); A = s.zeilen(*kk); c = r.cwert(*kk).astype(float) - s.lam
        if exak: Aq = s.zeilen(*s.kq); iq, wid = exakt.unabh(Aq, s.cq); Aq, cq = Aq[iq], s.cq[iq]
        else: Aq, cq = np.zeros((0, s.D)), np.zeros(0); iq = []
        t2 = time.time(); t, Z, x, n_, y_, du, stat, it = ipm3(s, A, c, np.ones(len(c)), Aq, cq, tol=tolip, prune=prune); t3 = time.time(); del A; y = np.zeros(len(s.nk)); y[iq] = y_; K1, K2 = s.k12(Z); schw = -1e-5 if not exak else t - 1e-5; q = r.suche(K1, K2, s.lam + (0 if exak else t), schw, mx=8_000_000, reps=reps); mi, ar = q[5], q[6]
        ew, F = s.neue(kk, x, y, neuf, tolf)
        if q[0] < 3_000_000: kn, vv = r.kanon(q[1], q[2], q[3]), q[4]
        else: z = np.flatnonzero(mi < schw); kn = r.kanon((z // nr).astype(np.int32), reps[z % nr], ar[z]); vv = mi[z]
        w = gut(kn) & ~np.isin(kn, s.nk); kn, vv = kn[w], vv[w] - (t if exak else 0); o = np.argsort(vv, kind="stable"); kn, vv = kn[o], vv[o]; _, i = np.unique(kn, return_index=True); i = np.sort(i); kn, vv = kn[i], vv[i]; f = ~np.isin(kn, keys); kn, vv = kn[f], vv[f]; v = float(vv.min()) if len(vv) else 0.0; evs = [np.linalg.eigvalsh(z) if len(z) else np.zeros(0) for z in Z]
        print(f"R {rd} Paare {len(c)} D {s.D} lam {t + s.lam:.6f} {stat} {it} | verletzt {len(kn)} kl {v:.2e} sicher {t + s.lam + min(0, v):.5f} | kl.EW {ew.min():.1e} neu {sum(f.shape[1] for f in F)} | aktiv {(x > 1e-6).sum()} Raenge {[int((e > 1e-4).sum()) for e in evs]} n {[b[3] for b in s.bl]} | {t2-t1:.0f}+{t3-t2:.0f}+{time.time()-t3:.0f}s, ges {time.time()-t0:.0f}s", flush=True)
        np.savez(datei + ".tmp.npz", K=leer(list(s.K)), Z=leer(Z), keys=keys, x=x, y=y, t=t + s.lam, m=s.m, v=v, ew=ew); os.replace(datei + ".tmp.npz", datei); rd += 1
        if len(kn) == 0 and ew.min() > -tolf * 3: break
        if len(kn) > neup: zl = kn // s.n3; pos = np.zeros(len(kn), int); od = np.argsort(zl, kind="stable"); a = zl[od]; an = np.r_[0, np.flatnonzero(a[1:] != a[:-1]) + 1]; rk = np.arange(len(a)) - np.repeat(an, np.diff(np.r_[an, len(a)])); pos[od] = rk; g = np.flatnonzero(pos < 3); kn = kn[g][:neup]
        weg = (n_ > halten) & (x < 1e-7) & ~np.isin(keys, s.diag); keys = np.concatenate([keys[~weg], kn]); neuK = []; Kneu = []
        for b, (k, z) in enumerate(zip(s.K, Z)):
            if len(z):
                e, Q = np.linalg.eigh(z); g = e > tolz; V = k @ Q[:, g]; S = V * np.sqrt(e[g])
                if Kalt is not None and Kalt[b].shape[1]:
                    # alte Loesung ausserhalb der neuen: groesste Richtungen
                    a1 = s.U[b].T @ (s.Gm[b] @ V); a2 = s.U[b].T @ (s.Gm[b] @ Kalt[b]); qv = np.linalg.qr(np.hstack([a1, s.U[b].T @ (s.Gm[b] @ F[b])]))[0] if a1.shape[1] + F[b].shape[1] else np.zeros((a2.shape[0], 0)); a2 = a2 - qv @ (qv.T @ a2); u, sv, _ = np.linalg.svd(a2, full_matrices=False); u = u[:, sv > 1e-4][:, :alt]; neuK.append(np.hstack([V, F[b], s.U[b] @ u]))
                else: neuK.append(np.hstack([V, F[b]]))
                Kneu.append(S)
            else: neuK.append(F[b]); Kneu.append(np.zeros((s.r.bl[b][3], 0)))
        Kalt = Kneu; s.K = neuK; s.ortho(1e-7)
if __name__ == "__main__":
    m, g1, g2 = [int(a) for a in sys.argv[1:4]]; sek = float(sys.argv[4]); np_, nf_ = int(sys.argv[5]), int(sys.argv[6]); gt, gs = os.environ.get("GT"), os.environ.get("GS")
    if os.environ.get("ZIEL"):
        from exakt8 import Ex8
        s = Ex8(m, 7 / 3 if m == 8 else m * (m - 3) / 18); s.aus = np.zeros(s.n3, bool)
    else: s = Max(m, float(sys.argv[8]), None if gt is None else int(gt), None if gs is None else int(gs))
    s.metrik(); lauf2(s, sek, np_, nf_, sys.argv[7], (g1, g2), sys.argv[9] if len(sys.argv) > 9 else None, tolip=float(os.environ.get("TOLIP", 1e-4)), tolz=float(os.environ.get("TOLZ", 1e-4)), alt=int(os.environ.get("ALT", 8)), prune=float(os.environ.get("PRUNE", 0)), halten=float(os.environ.get("HALTEN", 0.25)))
