"""Zielwert genau (m = 8: 7/3, m = 3k: m(m-3)/18) mit Nachbarbedingungen u >= 0 (Wechsel einer Kante auf eine andere Seite), auf Wunsch auch mit Typgewichten w:
(w_s+w_t)/2 (C_st - lam0) - 1/2 sum u(s;i,q) (C_s's - C_st) - 1/2 sum u(t;j,q) (C_st' - C_st) - P(s,t) >= t, Gleichheit an den erzwungenen Paaren, u = 0 auf allen Typen, die in erzwungenen Paaren vorkommen (dort ist (Cx)_s = q fuer eine optimale Loesung x).
Fuer ein Minimum x (Wert q) ist sum_r x_r (C_s'r - C_sr) >= 0 fuer jeden Typ s mit x_s > 0 und jeden Typ s', also q >= lam0, sobald t >= 0.
Aufruf: m datei sekunden start.npz   Umgebung: NE, SIG, SIGU (Gewichte), SIGV (u), RMAX, MITW=1 (Gewichte frei), NMAX, NUMAX"""
import os
if os.environ.get("MITW") != "1": os.environ["OPTFREI"] = "0"
from sqpw import *
lu = ctypes.CDLL(os.path.join(HIER, "sepu.so")); lu.initu.argtypes = [I_]; lu.paareu.argtypes = [I_, fl, fl, fl, I_, il, fl, fl, fl, fl, F_, F_, L_, il, il, il, fl, fl, il]; lu.paareu.restype = L_
def nnqp4(S, g, a, frei, B, R, d0, tol=1e-8, maxit=60):
    """min 1/2 x'Sx + g'x, a'x = 1, x_i >= 0 ausser fuer frei; Zeilen B: Bx + R (de - d0) >= 0, de >= 0 (R = 0: gewoehnliche Ungleichung). Rueckgabe x, nu, de, z"""
    n = len(g); nb = len(B); P = ~frei; di = np.arange(n); x = np.where(P, 1.0 / max(1, a[P].sum()), 0.0); de = np.maximum(d0, 1e-3 / max(1, nb)); s_ = np.maximum(B @ x + R * (de - d0), 1e-2 / max(1, nb)); r0 = S @ x + g - B.T @ de; nu = float(r0[a > 0].min()) - 0.1 * (np.ptp(g[a > 0]) + 1e-3); z = np.where(P, np.maximum(r0 - nu * a, 1e-3), 0.0); nn = P.sum() + nb
    for it in range(maxit):
        mu = (x[P] @ z[P] + s_ @ de) / nn; rd = S @ x + g - nu * a - B.T @ de - z; rs = B @ x + R * (de - d0) - s_; rp = 1 - a @ x
        if mu * nn < tol * (1 + abs(nu)) and np.abs(rd).max() < 1e-7 and np.abs(rs).max(initial=0) < 1e-8: break
        zx = np.zeros(n); zx[P] = z[P] / x[P]; om = (de / s_) / (1 + R * de / s_); BB = (B * om[:, None]).T @ B if nb else 0.0; M = S + BB; M[di, di] += zx
        L, info = lapack.dpotrf(M, lower=1, overwrite_a=1)
        if info: M = S + BB; M[di, di] += zx + 1e-9 * np.trace(S) / n; L, info = lapack.dpotrf(M, lower=1, overwrite_a=1)
        lo = lambda r: lapack.dpotrs(L, r, lower=1)[0]; e1 = lo(a); s1 = a @ e1
        def ri(m_, k, ks):
            c1 = (m_ - ks) / s_ - de; q = np.zeros(n); q[P] = (m_ - (k[P] if np.ndim(k) else k)) / x[P] - z[P]; r = -rd + q + B.T @ (c1 - om * (rs + R * c1)); u = lo(r); dnu = (rp - a @ u) / s1; dx = u + dnu * e1; dz = q - zx * dx; dd = c1 - om * (B @ dx + rs + R * c1); ds = B @ dx + R * dd + rs; return dx, dz, dnu, ds, dd
        o = ri(0.0, 0.0, 0.0); st = lambda v, d: 1.0 if len(v) == 0 else min(1.0, 0.995 / max(1e-300, float((-d / v).max()))); ap, ad = min(st(x[P], o[0][P]), st(s_, o[3])), min(st(z[P], o[1][P]), st(de, o[4])); mua = ((x + ap * o[0])[P] @ (z + ad * o[1])[P] + (s_ + ap * o[3]) @ (de + ad * o[4])) / nn; sig = (mua / mu) ** 3
        o = ri(sig * mu, o[0] * o[1], o[3] * o[4]); al = min(st(x[P], o[0][P]), st(z[P], o[1][P]), st(s_, o[3]), st(de, o[4])); x = x + al * o[0]; z = z + al * o[1]; nu += al * o[2]; s_ = s_ + al * o[3]; de = de + al * o[4]
    if it == maxit - 1 and os.environ.get("DUMP"): np.savez(os.environ["DUMP"], S=S, g=g, a=a, frei=frei, B=B, R=R, d0=d0)
    if os.environ.get("LAUT") == "2": print(f"      QP {n}+{nb}: {it + 1} Schritte, mu {mu * nn:.1e} rd {np.abs(rd).max():.1e} rs {np.abs(rs).max(initial=0):.1e}", flush=True)
    return x, nu, de, z
def prod(A, B=None, st=6000):
    """A B' (oder A A') in doppelter Genauigkeit aus einfach genauen Tafeln, spaltenweise in Stuecken"""
    aus = np.zeros((len(A), len(A if B is None else B)), order="F")
    for i in range(0, A.shape[1], st):
        a = np.asfortranarray(A[:, i:i + st], np.float64)
        if B is None: aus = blas.dsyrk(1.0, a, beta=1.0, c=aus, lower=1, overwrite_c=1)
        else: aus = blas.dgemm(1.0, a, np.asfortranarray(B[:, i:i + st], np.float64), beta=1.0, c=aus, trans_b=1, overwrite_c=1)
    if B is None: aus = np.tril(aus); aus = aus + np.tril(aus, -1).T
    return aus
class FaceU(FaceW):
    def __init__(s, m, lam):
        super().__init__(m, lam); lu.initu(m); r = s.r; nd, n2, n3 = s.nd, s.n2, s.n3; pot = 3 ** np.arange(m); s.XT = np.stack([r.X[d] @ r.B.T for d in range(nd)]).astype(np.float32); s.XS = np.stack([r.B @ r.X[d] for d in range(nd)]).astype(np.float32)
        # Bahnen von (f, i, q) unter Seitentausch und Spiegelung
        f = np.arange(n3); best = np.full((n3, m, 3), np.iinfo(np.int64).max); I, Q = np.meshgrid(np.arange(m), np.arange(3), indexing="ij")
        for sp in (0, 1):
            f1 = r.revf[f] if sp else f; i1 = m - 1 - I if sp else I
            for pi in itertools.permutations(range(3)): pi = np.array(pi); f2 = pi[r.dig[f1]] @ pot; best = np.minimum(best, f2[:, None, None] * (3 * m) + (3 * i1 + pi[Q])[None])
        opt = np.unique(np.concatenate([s.bnr[s.kq[1]], s.bnr[s.kq[2]]])); aus = np.isin(s.bnr, opt); best[aus] = -1; best[f[:, None], np.arange(m)[None, :], r.dig] = -1; u, inv = np.unique(best, return_inverse=True); inv = inv.reshape(best.shape); s.uk = np.where(best >= 0, inv - (u[0] < 0), -1); s.uvert = u[u >= 0]; s.nu = len(s.uvert); print("Nachbarbedingungen (Bahnen)", s.nu, flush=True)
    def utab(s, u):
        U = np.where(s.uk >= 0, u[s.uk], 0.0); e = U.sum(2); U[np.arange(s.n3)[:, None], np.arange(s.m)[None, :], s.r.dig] = -e; return np.ascontiguousarray(U.reshape(s.n3, 3 * s.m).T, np.float32)
    def gidx(s, k):
        """zu jedem Paar die beteiligten Nachbarbedingungen (Index, Koeffizient)"""
        d, fs, ft = k; r = s.r; ms, mt = r.msk[fs], r.msk[ft]; I = np.arange(s.m)[None, :, None]; a = s.XT[d[:, None, None], I, mt[:, None, :]]; a = 0.5 * (a - np.take_along_axis(a, r.dig[fs][:, :, None], 2)); b = s.XS[d[:, None, None], ms[:, None, :], I]; b = 0.5 * (b - np.take_along_axis(b, r.dig[ft][:, :, None], 2)); n = len(d)
        return np.concatenate([s.uk[fs].reshape(n, -1), s.uk[ft].reshape(n, -1)], 1), np.concatenate([a.reshape(n, -1), b.reshape(n, -1)], 1).astype(float)
    def suchu(s, K1, K2, w, Ut, schw, mx=3_000_000):
        r = s.r; nz = s.nd * len(r.reps); mi = np.empty(nz, np.float32); ar = np.empty(nz, np.int32); a, b, c, v = np.empty(mx, np.int32), np.empty(mx, np.int32), np.empty(mx, np.int32), np.empty(mx, np.float32)
        n = lu.paareu(s.nd, s.cf, np.ascontiguousarray(K1, np.float32), np.ascontiguousarray(K2, np.float32), len(r.reps), r.reps, w[s.bnr].astype(np.float32), Ut, s.XT, s.XS, s.l0, schw, mx, a, b, c, v, mi, ar); q = min(n, mx); return n, a[:q].copy(), b[:q].copy(), c[:q].copy(), v[:q].copy(), mi, ar
def lauf_sqpu(s, datei, sek, Y, w, u, x0=None, k0=None, ne=2000, sigma=0.3, sigu=0.01, sigv=0.05, rmax=40, pool=8, inner=6, neup=400, nmax=3800, numax=500, wmin=0.3, wmax=3.0, rho=1e3, ohne=True, ziel=None):
    r = s.r; t0 = time.time(); nr = len(r.reps); s.reps_ = r.reps; R_ = len(Y); nk = s.nk; kq = s.kq; Cq = r.cwert(*kq).astype(float); leer = lambda L: np.array(L + [None], dtype=object)[:-1]; l0 = s.l0; nw = s.nw; NU = s.nu
    ws = lambda w, k: (w[s.bnr[k[1]]] + w[s.bnr[k[2]]]) / 2
    def ju(k, C):
        A = np.zeros((len(C), nw)); i = np.arange(len(C))
        for f in (k[1], k[2]): p = s.wpos[s.bnr[f]]; g = p >= 0; np.add.at(A, (i[g], p[g]), (C[g] - l0) / 2)
        return A
    def dicht(ix, co, ku):
        """Zeilen der Nachbarbedingungen ku auf den Paaren"""
        pos = np.full(NU + 1, -1); pos[ku] = np.arange(len(ku)); p = pos[ix]; g = p >= 0; e = np.nonzero(g)[0]; return np.bincount(p[g] * len(ix) + e, weights=co[g], minlength=len(ku) * len(ix)).reshape(len(ku), len(ix))
    def red(ix, co, x): g = ix >= 0; return np.bincount(ix[g], weights=(co * x[:, None])[g], minlength=NU)
    gw = lambda ix, co, u: (co * np.where(ix >= 0, u[ix], 0.0)).sum(1)
    def hole(K, w, Ut, schw, hoechst):
        q = s.suchu(K[0], K[1], w, Ut, schw)
        if q[0] >= 3_000_000: mi, ar = q[5], q[6]; z = np.flatnonzero(mi < schw); kn, vv = r.kanon((z // nr).astype(np.int32), r.reps[z % nr], ar[z]), mi[z]
        else: kn, vv = r.kanon(q[1], q[2], q[3]), q[4]
        g = ~np.isin(kn, nk); kn, vv = kn[g], vv[g]; o = np.argsort(vv, kind="stable"); kn, vv = kn[o], vv[o]; _, i = np.unique(kn, return_index=True); i = np.sort(i); return kn[i][:hoechst], vv[i][:hoechst], len(i)
    def mini(Y, w, u, _=0):
        K = s.tab(s.eo(Y)); fe = float(np.abs(ws(w, kq) * (Cq - l0) - s.wert(kq, K)).max()) if len(nk) else 0.0; Ut = s.utab(u); mi = float(s.suchu(K[0], K[1], w, Ut, -1e8, mx=10)[5].min())
        if mi < -(fe + 1e-5): return K, mi, fe
        schw = 0.002
        while True:
            kn, vv, nz = hole(K, w, Ut, schw, 1)
            if nz: return K, float(vv[0]), fe
            schw = schw * 1.6
    merit = lambda t, fe: t - 20.0 * max(fe - 1e-7, 0)
    K, t, fe = mini(Y, w, u); print(f"Start t {t:.6f} Abweichung erzw {fe:.1e} Raenge {[y.shape[1] for y in Y]} u>0: {(u > 0).sum()}", flush=True); xk = {} if x0 is None else dict(zip(k0.tolist(), x0.tolist())); yq = np.zeros(len(s.unab)); kqu = tuple(a[s.unab] for a in kq); it = 0; Q_ = [np.zeros((n, 0)) for n in s.nb]; delta = 0.01; ku = np.flatnonzero(u > 1e-9)
    while time.time() - t0 < sek:
        t1 = time.time(); alt = np.array([a for _, a in sorted(((b, a) for a, b in xk.items() if b > (1e-7 if it else 3e-5)), reverse=True)[:int(1.5 * ne)]], np.int64); kn, vv, nz = hole(K, w, s.utab(u), t + delta, max(400, ne - len(alt))); delta = delta * (0.7 if nz > ne else 1.3); keys = np.union1d(kn, alt); x = np.array([xk.get(int(a), 0.0) for a in keys]); eo = s.eo(Y)
        if x.sum() <= 0: x = np.ones(len(keys))
        x = x / x.sum(); km = [np.concatenate([a, b]) for a, b in zip(r.aus_schluessel(keys), kqu)]; s.adjY(km, np.concatenate([x, yq]), eo); M = [(a + a.T) / 2 for a in s.Mvoll(*s.GAB)]; T = []
        for b in range(R_): e, Q = np.linalg.eigh(M[b]); T.append(Q / np.sqrt(2 * np.maximum(e, 0) + sigma))
        Js = [None] * R_; W = np.zeros(0, np.int64); art = np.zeros(0, int); S = np.zeros((0, 0)); g = np.zeros(0); Ju = np.zeros((0, nw)); nB = sum(q.shape[1] for q in Q_); B = np.zeros((nB, 0)); IX = np.zeros((0, 6 * s.m), int); CO = np.zeros((0, 6 * s.m)); dazu = [(0, nk[s.unab]), (1, keys)]; tj = tq = 0; ku = np.flatnonzero(u > 1e-9)
        for inn in range(inner):
            ta = time.time()
            for ar, kn_ in dazu:
                n0, n1 = len(W), len(kn_)
                if n1 == 0: continue
                if ar < 2: k = r.aus_schluessel(kn_); C = r.cwert(*k).astype(float); ix, co = s.gidx(k); gn = ws(w, k) * (C - l0) - s.wert(k, K) - gw(ix, co, u) - (t if ar == 1 else yq / rho); J1 = None if ohne else ju(k, C)
                else: j_ = kn_ // 2; J1 = np.zeros((n1, nw)); J1[np.arange(n1), j_] = np.where(kn_ % 2 == 0, 1.0, -1.0); ww = w[s.frei][j_]; gn = np.where(kn_ % 2 == 0, ww - wmin, wmax - ww); ix = np.full((n1, 6 * s.m), -1); co = np.zeros((n1, 6 * s.m))
                S21 = np.zeros((n1, n0)); S22 = np.zeros((n1, n1))
                for b in range(R_):
                    if Y[b].shape[1] == 0: continue
                    J = s.jac(b, k, Y[b], T[b]) if ar < 2 else np.zeros((n1, T[b].shape[1] * Y[b].shape[1]), np.float32); S22 += prod(J)
                    if n0: S21 += prod(J, Js[b]); Js[b] = np.vstack([Js[b], J])
                    else: Js[b] = J
                if not ohne: S22 += J1 @ J1.T / sigu; S21 += J1 @ Ju.T / sigu
                if ar == 0: S22[np.arange(n1), np.arange(n1)] += 1 / rho
                Sn = np.zeros((n0 + n1, n0 + n1)); Sn[:n0, :n0] = S; Sn[n0:, :n0] = S21; Sn[:n0, n0:] = S21.T; Sn[n0:, n0:] = (S22 + S22.T) / 2; S = Sn; g = np.concatenate([g, gn])
                if not ohne: Ju = np.vstack([Ju, J1])
                Bn = np.hstack([paarform(s, b, k, Q_[b]) for b in range(R_) if Q_[b].shape[1]]).T if nB and ar < 2 else np.zeros((nB, n1)); B = np.hstack([B, Bn]); W = np.concatenate([W, kn_]); art = np.concatenate([art, np.full(n1, ar)]); IX = np.vstack([IX, ix]); CO = np.vstack([CO, co])
            tb = time.time(); D = dicht(IX, CO, ku); BB = np.vstack([B, D]); bs = np.abs(BB).max(1, initial=0); bs = np.where(bs < 1e-6, 1.0, bs); a_ = (art == 1) * 1.0; Rv = np.concatenate([np.zeros(nB), np.full(len(ku), sigv)]) / bs ** 2; d0 = np.concatenate([np.zeros(nB), u[ku]]) * bs; xn, nu, de, zz = nnqp4(S, g + D.T @ u[ku], a_, art == 0, BB / bs[:, None], Rv, d0); de = de / bs; un = np.zeros(NU); un[ku] = np.where(de[nB:] > 1e-7, de[nB:], 0.0); de = de[:nB]; tc = time.time(); pw = art < 2; kw = r.aus_schluessel(W[pw]); MY = s.adjY(kw, xn[pw], eo); GABn = s.GAB; dY = [-(t_ @ (t_.T @ (2 * a))) for t_, a in zip(T, MY)]; dw = np.zeros(len(w)); p = 0; Zu = []
            if not ohne: dw[s.frei] = Ju.T @ xn / sigu
            for b in range(R_): nq = Q_[b].shape[1]; Zu.append(Q_[b] * np.sqrt(np.maximum(de[p:p + nq], 0))); p += nq
            dK = s.tab(eo, s.eo(dY)); zK = s.tab(s.eo(Zu)) if any(z.shape[1] for z in Zu) else (0, 0); Kl = (K[0] + dK[0] + zK[0], K[1] + dK[1] + zK[1]); kn, vv, nz = hole(Kl, np.maximum(w + dw, 1e-3), s.utab(un), t + nu - max(0.03 * abs(nu), 2e-6), neup + len(W)); kn = kn[~np.isin(kn, W[art == 1])][:neup]; rc = red(IX, CO, xn); rc[ku] = 0; nu_ = np.argsort(rc)[:max(0, min(200, numax - len(ku)))]; nu_ = nu_[rc[nu_] < -1e-5]; ku_ = np.concatenate([ku, nu_])
            wn = (w + dw)[s.frei]; sb = np.zeros(0, int) if ohne else np.concatenate([2 * np.flatnonzero(wn < wmin - 1e-6), 2 * np.flatnonzero(wn > wmax + 1e-6) + 1]); sb = sb[~np.isin(sb, W[art == 2])]; tj += tb - ta; tq += tc - tb
            if os.environ.get("LAUT"): print(f"    inn {inn} N {len(W)} linear {t+nu:.6f} neu {len(kn)}+{len(sb)} u {len(ku)}+{len(nu_)} rc {rc.min():.1e} J {tb-ta:.1f} QP {tc-tb:.1f} Rest {time.time()-tc:.1f}", flush=True)
            if len(kn) + len(sb) + len(nu_) == 0 or time.time() - t0 > sek or len(W) + len(kn) > nmax or inn == inner - 1: break
            be = (xn > 1e-8) | (art == 0); ku = ku_
            if be.sum() < 0.9 * len(W): W, g, art, IX, CO = W[be], g[be], art[be], IX[be], CO[be]; Ju = Ju if ohne else Ju[be]; S = S[np.ix_(be, be)]; B = B[:, be]; Js = [None if a is None else a[be] for a in Js]
            dazu = [(1, kn), (2, sb)]
        best = (merit(t, fe), 0.0, Y, K, w, u, t, fe); ph0 = t
        for st in (1.0, 0.5, 0.25, 0.1, 0.03, 0.01):
            Yn = [np.hstack([a + st * b, np.sqrt(st) * z]) for a, b, z in zip(Y, dY, Zu)]; wn = w.copy(); wn[s.frei] = np.clip((w + st * dw)[s.frei], wmin, wmax); u_ = np.maximum(u + st * (un - u), 0); Kn, pn, fn = mini(Yn, wn, u_); me = merit(pn, fn)
            if os.environ.get("LAUT") == "2": print(f"      st {st} t {pn:.6f} erzw {fn:.2e}; linear vorhergesagt fuer die erzwungenen: {np.abs(ws(w + st * dw, kq) * (Cq - l0) - s.wert(kq, [K[0] + st * (dK[0] + zK[0]), K[1] + st * (dK[1] + zK[1])])).max() if any(z.shape[1] for z in Zu) else np.abs(ws(w + st * dw, kq) * (Cq - l0) - s.wert(kq, [K[0] + st * dK[0], K[1] + st * dK[1]])).max():.2e}, unabhaengige {np.abs((ws(w + st * dw, kq) * (Cq - l0) - s.wert(kq, [K[0] + st * dK[0], K[1] + st * dK[1]]))[s.unab]).max():.2e}", flush=True)
            if me > best[0]: best = (me, st, Yn, Kn, wn, u_, pn, fn)
            if me > merit(t, fe) + 0.5 * st * nu: break
            if best[1] > 0 and me < best[0]: break
        m0 = merit(t, fe); me, st, Y, K, w, u, t, fe = best; p1 = art == 1; xk = dict(zip(W[p1].tolist(), xn[p1].tolist())); yq = xn[art == 0]; dn = np.sqrt(sum((a * a).sum() for a in dY)); it += 1; sig0 = sigma
        fk = 0.3 if st >= 0.99 else 0.8 if st >= 0.4 else 6.0 if st <= 0.03 else 2.5 if st <= 0.1 else 1.3
        sigma = float(np.clip(sigma * fk, 1e-7, 100)); Mn = [(a + a.T) / 2 for a in s.Mvoll(*GABn)]; ewn = []; p = 0; Yk = []
        for b in range(R_):
            e, Q = np.linalg.eigh(Mn[b]); ewn.append(e[0]); nq = Q_[b].shape[1]; gut = de[p:p + nq] > 1e-7; p += nq; nn = min(3, int((e < -1e-6).sum())); V = np.hstack([Q[:, :nn], Q_[b][:, gut][:, :pool]]); Q_[b] = V[:, :pool]
            uu, sv, _ = np.linalg.svd(Y[b], full_matrices=False); g_ = sv > 3e-3; Yk.append((uu, sv, g_))
        for lim in (rmax, int(1.3 * rmax), int(1.7 * rmax), 3 * rmax):
            Yt = [uu[:, :lim][:, g_[:lim]] * sv[:lim][g_[:lim]] for uu, sv, g_ in Yk]; Kk, pk, fk_ = mini(Yt, w, u)
            if merit(pk, fk_) >= me - 0.1 * max(me - m0, 1e-7): Y, K, t, fe = Yt, Kk, pk, fk_; break
        else:
            if it % 5 == 0: Y, K, t, fe = Yt, Kk, pk, fk_
        print(f"S {it} t {t:.6f} (vorher {ph0:.6f}, linear {ph0 + nu:.6f}) erzw {fe:.0e} st {st} |dY| {dn:.1e} neu {de.sum():.1e} sigma {sig0:.1e} | N {len(W)} inn {inn} aktiv {int((xn[p1] > 1e-6).sum())} kl.EW {min(ewn):.1e} u {(u > 1e-6).sum()} max {u.max():.2f} Summe {u.sum():.2f} Rang {[y.shape[1] for y in Y]} | J {tj:.0f} QP {tq:.0f} ges {time.time()-t1:.0f}s, {time.time()-t0:.0f}s", flush=True)
        np.savez(datei + ".tmp.npz", Y=leer(Y), F=leer([a @ y for a, y in zip(s.U, Y)]), t=t, lam=l0, w=w, u=u, uvert=s.uvert, keys=W[p1], x=xn[p1], y=yq, m=s.m, ew=np.array(ewn), fe=fe); os.replace(datei + ".tmp.npz", datei)
        if ziel is not None and t > ziel and fe < 1e-6: break
        if abs(nu) < 1e-6 and min(ewn) > -1e-4 and fe < 1e-6: print("fertig"); break
        if st == 0 and sig0 > 50: print("kein Fortschritt"); break
    return Y, w, u, t
if __name__ == "__main__":
    m = int(sys.argv[1]); s = FaceU(m, 7 / 3 if m == 8 else m * (m - 3) / 18); E = os.environ.get; z = np.load(sys.argv[4], allow_pickle=True)
    if "F" in z: Y = [a.T @ (g @ np.array(f, float)) for a, g, f in zip(s.U, s.Gm, z["F"])]
    else: voll = Wl(m, float(z["lam"]), float(z["lam"])); Y = [a.T @ (g @ (v @ np.array(y, float))) for a, g, v, y in zip(s.U, s.Gm, voll.U, z["Y"])]
    sch = float(E("SCHW", 3e-3)); Y2 = []
    for y in Y: uu, sv, _ = np.linalg.svd(y, full_matrices=False); g = sv > sch; Y2.append(uu[:, g] * sv[g])
    w = np.array(z["w"], float) if "w" in z and E("MITW") == "1" else np.ones(len(s.bvert)); u = np.array(z["u"], float) if "u" in z else np.zeros(s.nu)
    lauf_sqpu(s, sys.argv[2], float(sys.argv[3]), Y2, w, u, np.maximum(z["x"], 0), z["keys"], ne=int(E("NE", 1600)), sigma=float(E("SIG", 0.3)), sigu=float(E("SIGU", 0.01)), sigv=float(E("SIGV", 0.05)), rmax=int(E("RMAX", 40)), nmax=int(E("NMAX", 3800)), numax=int(E("NUMAX", 500)), ohne=E("MITW") != "1", rho=float(E("RHO", 1e3)), ziel=float(E("ZIEL")) if E("ZIEL") else None)
