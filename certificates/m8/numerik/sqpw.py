"""Genauer Zielwert lam0 (m = 8: 7/3, m = 3k: m(m-3)/18) mit Typgewichten: (w_s+w_t)/2 (C_st - lam0) - P(s,t) >= t, Gleichheit an den erzwungenen Paaren, Funktionen verschwinden auf allen optimalen Tripeln.
t wird im vollen Funktionenraum maximiert (Folge quadratischer Programme wie in sqp.py, dazu freie Multiplikatoren und Gewichte).
Aufruf: m datei sekunden start.npz   Umgebung: NE, SIG, SIGU, WMIN, WMAX, RMAX, OHNEW=1 (alle Gewichte 1)"""
from sqp import *
from exaktw import ExW
import exakt
def nnqp3(S, g, a, frei, B, tol=1e-8, maxit=60, x0=None):
    """min 1/2 x'Sx + g'x, a'x = 1, x_i >= 0 ausser fuer frei, Bx >= 0"""
    n = len(g); nb = len(B); P = ~frei; di = np.arange(n); x = np.where(P, 1.0 / max(1, a[P].sum()), 0.0); s_ = np.maximum(B @ x, 1e-2 / max(1, nb)); de = np.full(nb, 1e-3 / max(1, nb)); r0 = S @ x + g - B.T @ de; nu = float(r0[a > 0].min()) - 0.1 * (np.ptp(g[a > 0]) + 1e-3); z = np.where(P, np.maximum(r0 - nu * a, 1e-3), 0.0); nn = P.sum() + nb
    for it in range(maxit):
        mu = (x[P] @ z[P] + s_ @ de) / nn; rd = S @ x + g - nu * a - B.T @ de - z; rs = B @ x - s_; rp = 1 - a @ x
        if mu * nn < tol * (1 + abs(nu)) and np.abs(rd).max() < 1e-7 and np.abs(rs).max(initial=0) < 1e-8: break
        zx = np.zeros(n); zx[P] = z[P] / x[P]; M = S.copy(); M[di, di] += zx
        if nb: M += (B * (de / s_)[:, None]).T @ B
        L, info = lapack.dpotrf(M, lower=1, overwrite_a=1)
        if info: M = S.copy(); M += (B * (de / s_)[:, None]).T @ B; M[di, di] += zx + 1e-9 * np.trace(S) / n; L, info = lapack.dpotrf(M, lower=1, overwrite_a=1)
        lo = lambda r: lapack.dpotrs(L, r, lower=1)[0]; e1 = lo(a); s1 = a @ e1
        def ri(m_, k, ks):
            q = np.zeros(n); q[P] = (m_ - (k[P] if np.ndim(k) else k)) / x[P] - z[P]; r = -rd + q + B.T @ ((m_ - ks) / s_ - de - de / s_ * rs); u = lo(r); dnu = (rp - a @ u) / s1; dx = u + dnu * e1; dz = q - zx * dx; ds = B @ dx + rs; dd = (m_ - ks) / s_ - de - de / s_ * ds; return dx, dz, dnu, ds, dd
        o = ri(0.0, 0.0, 0.0); st = lambda v, d: 1.0 if len(v) == 0 else min(1.0, 0.995 / max(1e-300, float((-d / v).max()))); ap, ad = min(st(x[P], o[0][P]), st(s_, o[3])), min(st(z[P], o[1][P]), st(de, o[4])); mua = ((x + ap * o[0])[P] @ (z + ad * o[1])[P] + (s_ + ap * o[3]) @ (de + ad * o[4])) / nn; sig = (mua / mu) ** 3
        o = ri(sig * mu, o[0] * o[1], o[3] * o[4]); al = min(st(x[P], o[0][P]), st(z[P], o[1][P]), st(s_, o[3]), st(de, o[4])); x = x + al * o[0]; z = z + al * o[1]; nu += al * o[2]; s_ = s_ + al * o[3]; de = de + al * o[4]
    return x, nu, de, z
class FaceW(ExW, Sqp):
    def __init__(s, m, lam):
        ExW.__init__(s, m, lam)
        if os.environ.get("OPTFREI", "1") == "1":                                                 # auch die Gewichte der optimalen Typen frei, nur eines fest (Massstab)
            opt = np.setdiff1d(np.arange(len(s.bvert)), s.frei); s.fest = int(opt[0]); s.frei = np.setdiff1d(np.arange(len(s.bvert)), [s.fest]); s.nw = len(s.frei); s.wpos = np.full(len(s.bvert), -1); s.wpos[s.frei] = np.arange(s.nw)
        s.K = [u.copy() for u in s.U]; s.W = [s.funk(b, k) for b, k in enumerate(s.K)]; s.setz(); s.nb = [u.shape[1] for u in s.U]; s.th = [2 * np.pi * j / m for _, j, _ in s.kopf]; s.co = [np.cos(t * np.arange(s.nd)) for t in s.th]; s.si = [np.sin(t * np.arange(s.nd)) for t in s.th]; s.aus = np.zeros(s.n3, bool)
        # unabhaengige erzwungene Paare (Zufallsunterraum der Funktionen, auch mit den Gewichten)
        rng = np.random.default_rng(5); K, W = s.K, s.W; s.K = [k @ np.linalg.qr(rng.normal(size=(k.shape[1], min(k.shape[1], 14))))[0] for k in K]; s.W = [s.funk(b, k) for b, k in enumerate(s.K)]; s.setz(); C = s.r.cwert(*s.kq).astype(float); A = np.hstack([s.zeilen(*s.kq), s.zeilenw(s.kq, C)]); i, wid = exakt.unabh(A, C - s.lam); s.unab = i; s.K, s.W = K, W; s.setz(); print("unabhaengige erzwungene Paare", len(i), "Widerspruch", wid, flush=True)
class FreiW(Wl, Sqp):
    """ohne erzwungene Paare und ohne Bedingungen an die Funktionen, alle Gewichte frei"""
    def __init__(s, m, lam):
        Wl.__init__(s, m, lam, lam); s.K = [u.copy() for u in s.U]; s.W = [s.funk(b, k) for b, k in enumerate(s.K)]; s.setz(); s.nb = [u.shape[1] for u in s.U]; s.th = [2 * np.pi * j / m for _, j, _ in s.kopf]; s.co = [np.cos(t * np.arange(s.nd)) for t in s.th]; s.si = [np.sin(t * np.arange(s.nd)) for t in s.th]; s.frei = np.arange(s.nw); s.wpos = np.arange(s.nw); s.unab = np.zeros(0, int); s.lam = 0.0
def lauf_sqpw(s, datei, sek, Y, w, x0=None, k0=None, y0=None, ne=2000, sigma=0.3, sigu=1.0, rmax=22, pool=8, inner=6, neup=400, nmax=3800, wmin=0.2, wmax=5.0, rho=1e3, ohne=False, ziel=None):
    r = s.r; t0 = time.time(); nr = len(r.reps); s.reps_ = r.reps; R_ = len(Y); nk = s.nk; kq = s.kq; Cq = r.cwert(*kq).astype(float); leer = lambda L: np.array(L + [None], dtype=object)[:-1]; l0 = s.l0; nw = s.nw
    ws = lambda w, k: (w[s.bnr[k[1]]] + w[s.bnr[k[2]]]) / 2
    def ju(k, C):
        A = np.zeros((len(C), nw)); i = np.arange(len(C))
        for f in (k[1], k[2]): p = s.wpos[s.bnr[f]]; g = p >= 0; np.add.at(A, (i[g], p[g]), (C[g] - l0) / 2)
        return A
    def hole(K, w, schw, hoechst):
        q = s.suchew(K[0], K[1], w, schw)
        if q[0] >= 3_000_000: mi, ar = q[5], q[6]; z = np.flatnonzero(mi < schw); kn, vv = r.kanon((z // nr).astype(np.int32), r.reps[z % nr], ar[z]), mi[z]
        else: kn, vv = r.kanon(q[1], q[2], q[3]), q[4]
        g = ~np.isin(kn, nk); kn, vv = kn[g], vv[g]; o = np.argsort(vv, kind="stable"); kn, vv = kn[o], vv[o]; _, i = np.unique(kn, return_index=True); i = np.sort(i); return kn[i][:hoechst], vv[i][:hoechst], len(i)
    def mini(Y, w, guess):
        """kleinster Wert ausserhalb der erzwungenen Paare, groesste Abweichung an den erzwungenen"""
        K = s.tab(s.eo(Y)); fe = float(np.abs(ws(w, kq) * (Cq - l0) - s.wert(kq, K)).max()) if len(nk) else 0.0; mi = float(s.suchew(K[0], K[1], w, -1e8, mx=10)[5].min())
        if mi < -(fe + 1e-5): return K, mi, fe
        schw = 0.002
        while True:
            kn, vv, nz = hole(K, w, schw, 1)
            if nz: return K, float(vv[0]), fe
            schw = schw * 1.6
    merit = lambda t, fe: t - 20.0 * max(fe - 1e-7, 0)
    K, t, fe = mini(Y, w, 0.0); print(f"Start t {t:.6f} Abweichung erzw {fe:.1e} Raenge {[y.shape[1] for y in Y]}", flush=True); xk = {} if x0 is None else dict(zip(k0.tolist(), x0.tolist())); yq = np.zeros(len(s.unab)); kqu = tuple(a[s.unab] for a in kq); it = 0; Q_ = [np.zeros((n, 0)) for n in s.nb]; delta = 0.01
    while time.time() - t0 < sek:
        t1 = time.time(); alt = np.array([a for _, a in sorted(((b, a) for a, b in xk.items() if b > (1e-7 if it else 3e-5)), reverse=True)[:int(1.5 * ne)]], np.int64); kn, vv, nz = hole(K, w, t + delta, max(400, ne - len(alt))); delta = delta * (0.7 if nz > ne else 1.3); keys = np.union1d(kn, alt); x = np.array([xk.get(int(a), 0.0) for a in keys]); eo = s.eo(Y)
        if x.sum() <= 0: x = np.ones(len(keys))
        f_ = x.sum(); x = x / f_; km = [np.concatenate([a, b]) for a, b in zip(r.aus_schluessel(keys), kqu)]; s.adjY(km, np.concatenate([x, yq]), eo); M = [(a + a.T) / 2 for a in s.Mvoll(*s.GAB)]; T = []
        for b in range(R_): e, Q = np.linalg.eigh(M[b]); T.append(Q / np.sqrt(2 * np.maximum(e, 0) + sigma))
        # Zeilen: zuerst die erzwungenen Paare (Art 0, frei), dann Paare (Art 1), dann Schranken der Gewichte (Art 2)
        Js = [None] * R_; W = np.zeros(0, np.int64); art = np.zeros(0, int); S = np.zeros((0, 0)); g = np.zeros(0); Ju = np.zeros((0, nw)); nB = sum(q.shape[1] for q in Q_); B = np.zeros((nB, 0)); dazu = [(0, nk[s.unab]), (1, keys)]; tj = tq = 0
        for inn in range(inner):
            ta = time.time()
            for ar, kn_ in dazu:
                n0, n1 = len(W), len(kn_)
                if n1 == 0: continue
                if ar < 2: k = r.aus_schluessel(kn_); C = r.cwert(*k).astype(float); gn = ws(w, k) * (C - l0) - s.wert(k, K) - (t if ar == 1 else yq / rho); J1 = ju(k, C)
                else: j_ = kn_ // 2; J1 = np.zeros((n1, nw)); J1[np.arange(n1), j_] = np.where(kn_ % 2 == 0, 1.0, -1.0); ww = w[s.frei][j_]; gn = np.where(kn_ % 2 == 0, ww - wmin, wmax - ww)
                S21 = np.zeros((n1, n0)); S22 = np.zeros((n1, n1))
                for b in range(R_):
                    if Y[b].shape[1] == 0: continue
                    J = s.jac(b, k, Y[b], T[b]) if ar < 2 else np.zeros((n1, T[b].shape[1] * Y[b].shape[1]), np.float32); S22 += J @ J.T
                    if n0: S21 += J @ Js[b].T; Js[b] = np.vstack([Js[b], J])
                    else: Js[b] = J
                if not ohne: S22 += J1 @ J1.T / sigu; S21 += J1 @ Ju.T / sigu
                if ar == 0: S22[np.arange(n1), np.arange(n1)] += 1 / rho
                Sn = np.zeros((n0 + n1, n0 + n1)); Sn[:n0, :n0] = S; Sn[n0:, :n0] = S21; Sn[:n0, n0:] = S21.T; Sn[n0:, n0:] = (S22 + S22.T) / 2; S = Sn; g = np.concatenate([g, gn]); Ju = np.vstack([Ju, J1])
                Bn = np.hstack([paarform(s, b, k, Q_[b]) for b in range(R_) if Q_[b].shape[1]]).T if nB and ar < 2 else np.zeros((nB, n1)); B = np.hstack([B, Bn]); W = np.concatenate([W, kn_]); art = np.concatenate([art, np.full(n1, ar)])
            tb = time.time(); bs = np.maximum(np.abs(B).max(1, initial=0), 1e-12); a_ = (art == 1) * 1.0; xn, nu, de, zz = nnqp3(S, g, a_, art == 0, B / bs[:, None]); de = de / bs; tc = time.time(); pw = art < 2; kw = r.aus_schluessel(W[pw]); MY = s.adjY(kw, xn[pw], eo); GABn = s.GAB; dY = [-(t_ @ (t_.T @ (2 * a))) for t_, a in zip(T, MY)]; du = np.zeros(nw) if ohne else Ju.T @ xn / sigu; dw = np.zeros(len(w)); dw[s.frei] = du; p = 0; Zu = []
            for b in range(R_): nq = Q_[b].shape[1]; Zu.append(Q_[b] * np.sqrt(np.maximum(de[p:p + nq], 0))); p += nq
            dK = s.tab(eo, s.eo(dY)); zK = s.tab(s.eo(Zu)) if any(z.shape[1] for z in Zu) else (0, 0); Kl = (K[0] + dK[0] + zK[0], K[1] + dK[1] + zK[1]); kn, vv, nz = hole(Kl, np.maximum(w + dw, 1e-3), t + nu - max(0.03 * abs(nu), 2e-6), neup + len(W)); kn = kn[~np.isin(kn, W[art == 1])][:neup]
            wn = (w + dw)[s.frei]; sb = np.concatenate([2 * np.flatnonzero(wn < wmin - 1e-6), 2 * np.flatnonzero(wn > wmax + 1e-6) + 1]); sb = sb[~np.isin(sb, W[art == 2])]; tj += tb - ta; tq += tc - tb
            if os.environ.get("LAUT"): print(f"    inn {inn} N {len(W)} linear {t+nu:.6f} neu {len(kn)}+{len(sb)} J {tb-ta:.1f} QP {tc-tb:.1f} Rest {time.time()-tc:.1f}", flush=True)
            if len(kn) + len(sb) == 0 or time.time() - t0 > sek or len(W) + len(kn) > nmax or inn == inner - 1: break
            be = (xn > 1e-8) | (art == 0)
            if be.sum() < 0.9 * len(W): W, g, art, Ju = W[be], g[be], art[be], Ju[be]; S = S[np.ix_(be, be)]; B = B[:, be]; Js = [None if a is None else a[be] for a in Js]
            dazu = [(1, kn), (2, sb)]
        best = (merit(t, fe), 0.0, Y, K, w, t, fe); ph0 = t
        for st in (1.0, 0.5, 0.25, 0.1, 0.03, 0.01):
            Yn = [np.hstack([a + st * b, np.sqrt(st) * z]) for a, b, z in zip(Y, dY, Zu)]; wn = w.copy(); wn[s.frei] = np.clip((w + st * dw)[s.frei], wmin, wmax); Kn, pn, fn = mini(Yn, wn, t); me = merit(pn, fn)
            if me > best[0]: best = (me, st, Yn, Kn, wn, pn, fn)
            if me > merit(t, fe) + 0.5 * st * nu: break
            if best[1] > 0 and me < best[0]: break
        m0 = merit(t, fe); me, st, Y, K, w, t, fe = best; p1 = art == 1; xk = dict(zip(W[p1].tolist(), xn[p1].tolist())); yq = xn[art == 0]; dn = np.sqrt(sum((a * a).sum() for a in dY)); it += 1; sig0 = sigma
        fk = 0.3 if st >= 0.99 else 0.8 if st >= 0.4 else 6.0 if st <= 0.03 else 2.5 if st <= 0.1 else 1.3
        sigma = float(np.clip(sigma * fk, 1e-7, 100)); pass
        Mn = [(a + a.T) / 2 for a in s.Mvoll(*GABn)]; ewn = []; p = 0; Yk = []; cap = rmax if it % 4 else rmax
        for b in range(R_):
            e, Q = np.linalg.eigh(Mn[b]); ewn.append(e[0]); nq = Q_[b].shape[1]; gut = de[p:p + nq] > 1e-7; p += nq; nn = min(3, int((e < -1e-6).sum())); V = np.hstack([Q[:, :nn], Q_[b][:, gut][:, :pool]]); Q_[b] = V[:, :pool]
            u, sv, _ = np.linalg.svd(Y[b], full_matrices=False); g_ = sv > 3e-3; Yk.append((u, sv, g_))
        for lim in (rmax, int(1.3 * rmax), int(1.7 * rmax), 3 * rmax):
            Yt = [u[:, :lim][:, g_[:lim]] * sv[:lim][g_[:lim]] for u, sv, g_ in Yk]; Kk, pk, fk_ = mini(Yt, w, t)
            if merit(pk, fk_) >= me - 0.1 * max(me - m0, 1e-7): Y, K, t, fe = Yt, Kk, pk, fk_; break
        else:
            if it % 5 == 0: Y, K, t, fe = Yt, Kk, pk, fk_
        print(f"S {it} t {t:.6f} (vorher {ph0:.6f}, linear {ph0 + nu:.6f}) erzw {fe:.0e} st {st} |dY| {dn:.1e} |dw| {np.abs(du).max():.1e} neu {de.sum():.1e} sigma {sig0:.1e} | N {len(W)} inn {inn} aktiv {int((xn[p1] > 1e-6).sum())} kl.EW {min(ewn):.1e} w {np.quantile(w[s.frei], [0, .1, .5, .9, 1]).round(2).tolist()} Rang {[y.shape[1] for y in Y]} | J {tj:.0f} QP {tq:.0f} ges {time.time()-t1:.0f}s, {time.time()-t0:.0f}s", flush=True)
        np.savez(datei + ".tmp.npz", Y=leer(Y), F=leer([u @ y for u, y in zip(s.U, Y)]), t=t, lam=l0, w=w, keys=W[p1], x=xn[p1], y=yq, m=s.m, ew=np.array(ewn), fe=fe); os.replace(datei + ".tmp.npz", datei)
        if len(nk) == 0 and t > 2e-5:
            kw = r.aus_schluessel(W[p1]); mw = float(xn[p1] @ ws(w, kw)); print(f"    lam0 {l0:.6f} + {t / mw:.6f}", flush=True); l0 = l0 + 0.999 * t / mw; s.l0 = l0; K, t, fe = mini(Y, w, 0.0)
        if ziel is not None and t > ziel and fe < 1e-6: break
        if abs(nu) < 1e-6 and min(ewn) > -1e-4 and fe < 1e-6: print("fertig"); break
        if st == 0 and sig0 > 50: print("kein Fortschritt"); break
    return Y, w, t
if __name__ == "__main__":
    m = int(sys.argv[1]); s = FreiW(m, float(os.environ['LAM0'])) if os.environ.get('LAM0') else FaceW(m, 7 / 3 if m == 8 else m * (m - 3) / 18); E = os.environ.get
    if len(sys.argv) > 4 and sys.argv[4] != "-":
        z = np.load(sys.argv[4], allow_pickle=True); Y, _ = ([u.T @ (g @ np.array(f, float)) for u, g, f in zip(s.U, s.Gm, z["F"])], 0) if "F" in z else ladeY(s, z) if "K" in z else ([np.array(y, float) for y in z["Y"]], 0); w = np.array(z["w"], float) if "w" in z else np.ones(len(s.bvert)); x0 = np.maximum(z["x"], 0); k0 = z["keys"]; y0 = z["y"] if "y" in z else None
        if E("OHNEW") == "1": w = np.ones_like(w)
    else: rng = np.random.default_rng(0); Y = [0.05 * rng.normal(size=(n, 4)) for n in s.nb]; w = np.ones(len(s.bvert)); x0 = k0 = y0 = None
    lauf_sqpw(s, sys.argv[2], float(sys.argv[3]), Y, w, x0, k0, y0, ne=int(E("NE", 2000)), sigma=float(E("SIG", 0.3)), sigu=float(E("SIGU", 1.0)), rmax=int(E("RMAX", 22)), wmin=float(E("WMIN", 0.2)), wmax=float(E("WMAX", 5)), ohne=E("OHNEW") == "1")
