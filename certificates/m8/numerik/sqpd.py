"""Zielwert genau (m = 8: 7/3, m = 3k: m(m-3)/18), Einseitenfunktionen plus Diagonaldominanz auf den vollen Typen:
L(s,t) = (w_s+w_t)/2 (C_st - lam0) - P(s,t). Erlaubt sind negative Eintraege, wenn fuer jeden Typ s die Summe der negativen Teile ueber alle t hoechstens L(s,s) ist
(sum x_s x_t L >= sum_s x_s^2 (L_ss - sum_t L^-_st) >= 0). Mit Abstand t an allen nicht erzwungenen Paaren: L_e + del_e >= t, L_ss - sum del_e >= t.
Aufruf: m datei sekunden start.npz   Umgebung: NE, SIG, SIGU, RMAX, MITW=1 (Gewichte frei), NMAX, SCHW, OHNEDD=1"""
import os
if os.environ.get("MITW") != "1": os.environ["OPTFREI"] = "0"
from sqpu import *
import scipy.sparse as sp
def nnqp5(S, g, a, frei, B, B2, tol=1e-8, maxit=60):
    """min 1/2 x'Sx + g'x, a'x = 1, x_i >= 0 ausser fuer frei; Bx >= 0 (dicht), B2 x >= 0 (duenn). Rueckgabe x, nu, Multiplikatoren zu B und B2, z"""
    n = len(g); n1 = len(B); n2 = B2.shape[0]; nb = n1 + n2; P = ~frei; di = np.arange(n); x = np.where(P, 1.0 / max(1, a[P].sum()), 0.0); B2T = B2.T.tocsr()
    mal = lambda v: np.concatenate([B @ v, B2 @ v]); trans = lambda d: B.T @ d[:n1] + B2T @ d[n1:]
    s_ = np.maximum(mal(x), 1e-2 / max(1, nb)); de = np.full(nb, 1e-3 / max(1, nb)); r0 = S @ x + g - trans(de); nu = float(r0[a > 0].min()) - 0.1 * (np.ptp(g[a > 0]) + 1e-3); z = np.where(P, np.maximum(r0 - nu * a, 1e-3), 0.0); nn = P.sum() + nb
    for it in range(maxit):
        mu = (x[P] @ z[P] + s_ @ de) / nn; rd = S @ x + g - nu * a - trans(de) - z; rs = mal(x) - s_; rp = 1 - a @ x
        if mu * nn < tol * (1 + abs(nu)) and np.abs(rd).max() < 1e-7 and np.abs(rs).max(initial=0) < 1e-8: break
        zx = np.zeros(n); zx[P] = z[P] / x[P]; om = de / s_; M = np.array(S, order="F"); M[di, di] += zx
        if n1: M += (B * om[:n1, None]).T @ B
        if n2: Q = (B2T @ sp.diags(om[n1:]) @ B2).tocoo(); np.add.at(M, (Q.row, Q.col), Q.data) if Q.nnz < 50 else M.__setitem__((Q.row, Q.col), M[Q.row, Q.col] + Q.data)
        L, info = lapack.dpotrf(M, lower=1, overwrite_a=0)
        if info: M[di, di] += 1e-9 * np.trace(S) / n; L, info = lapack.dpotrf(M, lower=1, overwrite_a=1)
        lo = lambda r: lapack.dpotrs(L, r, lower=1)[0]; e1 = lo(a); s1 = a @ e1
        def ri(m_, k, ks):
            q = np.zeros(n); q[P] = (m_ - (k[P] if np.ndim(k) else k)) / x[P] - z[P]; c1 = (m_ - ks) / s_ - de; r = -rd + q + trans(c1 - om * rs); u = lo(r); dnu = (rp - a @ u) / s1; dx = u + dnu * e1; dz = q - zx * dx; ds = mal(dx) + rs; dd = c1 - om * ds; return dx, dz, dnu, ds, dd
        o = ri(0.0, 0.0, 0.0); st = lambda v, d: 1.0 if len(v) == 0 else min(1.0, 0.995 / max(1e-300, float((-d / v).max()))); ap, ad = min(st(x[P], o[0][P]), st(s_, o[3])), min(st(z[P], o[1][P]), st(de, o[4])); mua = ((x + ap * o[0])[P] @ (z + ad * o[1])[P] + (s_ + ap * o[3]) @ (de + ad * o[4])) / nn; sig = (mua / mu) ** 3
        o = ri(sig * mu, o[0] * o[1], o[3] * o[4]); al = min(st(x[P], o[0][P]), st(z[P], o[1][P]), st(s_, o[3]), st(de, o[4])); x = x + al * o[0]; z = z + al * o[1]; nu += al * o[2]; s_ = s_ + al * o[3]; de = de + al * o[4]
    if os.environ.get("LAUT") == "2": print(f"      QP {n}+{n1}+{n2}: {it + 1} Schritte, mu {mu * nn:.1e} rd {np.abs(rd).max():.1e} rs {np.abs(rs).max(initial=0):.1e}", flush=True)
    return x, nu, de[:n1], de[n1:], z
class FaceD(FaceW):
    def __init__(s, m, lam):
        super().__init__(m, lam); r = s.r; s.nb_ = len(s.bvert); s.diagk = r.kanon(np.zeros(s.nb_, np.int32), s.bvert.astype(np.int32), s.bvert.astype(np.int32)); fd = np.isin(s.diagk, s.nk); s.weich = ~fd; print("Typbahnen", s.nb_, "mit erzwungener Diagonale", int(fd.sum()), flush=True)
    def partner(s, d, f, g):
        """Zahl der verschiedenen Partner von Typ (0,f) in der Bahn des Paares {(0,f),(d,g)}"""
        r = s.r; m, n3 = s.m, s.n3; pot = 3 ** np.arange(m); L = []
        for sp_ in (0, 1):
            a, b, de = (f, g, d) if sp_ == 0 else (r.revf[f], r.revf[g], -d)
            for pi in itertools.permutations(range(3)):
                pi = np.array(pi); a2 = pi[r.dig[a]] @ pot; b2 = pi[r.dig[b]] @ pot; L.append(np.where(a2 == f, (de % m).astype(np.int64) * n3 + b2, -1)); L.append(np.where(b2 == f, ((-de) % m).astype(np.int64) * n3 + a2, -1))
        L = np.sort(np.stack(L, 1), 1); return ((L[:, 1:] != L[:, :-1]) & (L[:, 1:] >= 0)).sum(1) + (L[:, 0] >= 0)
    def info(s, keys):
        """Kennung des Typpaares (bei d = 0 und d = m/2 unabhaengig von der Reihenfolge), Bahnen und Vielfachheiten"""
        r = s.r; d, fs, ft = r.aus_schluessel(keys); g = (d == 0) | (2 * d == s.m); idn = keys.copy(); idn[g] = np.minimum(keys[g], r.kanon(d[g], ft[g], fs[g])); oa, ob = s.bnr[fs], s.bnr[ft]; ma = s.partner(d, fs, ft); mb = s.partner(-d, ft, fs); return idn, oa, ob, ma, np.where(oa == ob, 0, mb), (d == 0) & (fs == ft)
def lauf_sqpd(s, datei, sek, Y, w, x0=None, k0=None, ne=2000, sigma=0.3, sigu=0.01, rmax=40, pool=8, inner=6, neup=500, nmax=4200, wmin=0.3, wmax=3.0, rho=1e3, ohne=True, ziel=None, dd=True):
    r = s.r; t0 = time.time(); nr = len(r.reps); s.reps_ = r.reps; R_ = len(Y); nk = s.nk; kq = s.kq; Cq = r.cwert(*kq).astype(float); leer = lambda L: np.array(L + [None], dtype=object)[:-1]; l0 = s.l0; nw = s.nw
    ws = lambda w, k: (w[s.bnr[k[1]]] + w[s.bnr[k[2]]]) / 2; kd = r.aus_schluessel(s.diagk); Cd = r.cwert(*kd).astype(float); wd = np.flatnonzero(s.weich); dkw = s.diagk[wd]
    def ju(k, C):
        A = np.zeros((len(C), nw)); i = np.arange(len(C))
        for f in (k[1], k[2]): p = s.wpos[s.bnr[f]]; g = p >= 0; np.add.at(A, (i[g], p[g]), (C[g] - l0) / 2)
        return A
    def hole(K, w, schw, hoechst):
        q = s.suchew(K[0], K[1], w, schw)
        if q[0] >= 3_000_000: mi, ar = q[5], q[6]; z = np.flatnonzero(mi < schw); kn, vv = r.kanon((z // nr).astype(np.int32), r.reps[z % nr], ar[z]), mi[z]
        else: kn, vv = r.kanon(q[1], q[2], q[3]), q[4]
        g = ~np.isin(kn, nk); kn, vv = kn[g], vv[g]; o = np.argsort(vv, kind="stable"); kn, vv = kn[o], vv[o]; _, i = np.unique(kn, return_index=True); i = np.sort(i); return kn[i][:hoechst], vv[i][:hoechst], (q[0] if q[0] >= 3_000_000 else len(i))
    def phi(K, w, thr):
        """groesstes t <= thr, fuer das alle Bedingungen gelten; dazu Paare unter t mit del"""
        kn, vv, nz = hole(K, w, thr, 10 ** 9)
        if nz >= 3_000_000: return float(vv[0]) if not dd else -1e9, None
        Ld = ws(w, kd) * (Cd - l0) - s.wert(kd, K); t = float(min(thr, Ld[s.weich].min()))
        if len(kn) == 0: return t, None
        if not dd: return min(t, float(vv[0])), None
        idn, oa, ob, ma, mb, dg = s.info(kn); g = ~dg; idn, oa, ob, ma, mb, vv = [a[g] for a in (idn, oa, ob, ma, mb, vv)]
        if len(vv) == 0: return t, None
        _, i = np.unique(idn, return_index=True); oa, ob, ma, mb, vv = [a[i] for a in (oa, ob, ma, mb, vv)]          # vv ist aufsteigend sortiert, np.unique nimmt das erste Vorkommen
        h = ~(s.weich[oa] & s.weich[ob])
        if h.any(): t = min(t, float(vv[h].min()))
        g = ~h; oa, ob, ma, mb, vv = [a[g] for a in (oa, ob, ma, mb, vv)]; ok = lambda t: (Ld - t - np.bincount(oa, weights=ma * np.maximum(t - vv, 0), minlength=s.nb_) - np.bincount(ob, weights=mb * np.maximum(t - vv, 0), minlength=s.nb_))[s.weich].min() >= 0
        if not ok(t):
            lo, hi = float(vv.min()), t
            if not ok(lo): lo = -10.0
            for _ in range(45):
                mi = (lo + hi) / 2
                if ok(mi): lo = mi
                else: hi = mi
            t = lo
        return t, (int((vv < t).sum()), float(np.maximum(t - vv, 0).max()))
    def mini(Y, w, guess):
        K = s.tab(s.eo(Y)); fe = float(np.abs(ws(w, kq) * (Cq - l0) - s.wert(kq, K)).max()); thr = guess + 0.01
        while True:
            t, i = phi(K, w, thr)
            if t < thr - 1e-9 or thr > 3: return K, t, fe, i
            thr = thr + 0.05
    pen = [5.0]; merit = lambda t, fe: t - pen[0] * max(fe - 1e-7, 0)
    K, t, fe, inf = mini(Y, w, -0.05); print(f"Start t {t:.6f} Abweichung erzw {fe:.1e} Raenge {[y.shape[1] for y in Y]} Paare mit del {inf}", flush=True); xk = {} if x0 is None else dict(zip(k0.tolist(), x0.tolist())); yq = np.zeros(len(s.unab)); kqu = tuple(a[s.unab] for a in kq); it = 0; Q_ = [np.zeros((n, 0)) for n in s.nb]; delta = 0.01
    while time.time() - t0 < sek:
        t1 = time.time(); alt = np.array([a for _, a in sorted(((b, a) for a, b in xk.items() if b > (1e-7 if it else 3e-5)), reverse=True)[:int(1.5 * ne)]], np.int64); kn, vv, nz = hole(K, w, t + delta, max(400, ne - len(alt))); delta = delta * (0.7 if nz > ne else 1.3); keys = np.union1d(kn, alt); keys = np.union1d(keys, dkw); keys = keys[~np.isin(keys, nk)]; x = np.array([xk.get(int(a), 0.0) for a in keys]); eo = s.eo(Y)
        if x.sum() <= 0: x = np.ones(len(keys))
        x = x / x.sum(); km = [np.concatenate([a, b]) for a, b in zip(r.aus_schluessel(keys), kqu)]; s.adjY(km, np.concatenate([x, yq]), eo); M = [(a + a.T) / 2 for a in s.Mvoll(*s.GAB)]; T = []
        for b in range(R_): e, Q = np.linalg.eigh(M[b]); T.append(Q / np.sqrt(2 * np.maximum(e, 0) + sigma))
        Js = [None] * R_; W = np.zeros(0, np.int64); art = np.zeros(0, int); S = np.zeros((0, 0)); g = np.zeros(0); Ju = np.zeros((0, nw)); nB = sum(q.shape[1] for q in Q_); B = np.zeros((nB, 0)); dazu = [(0, nk[s.unab]), (1, keys)]; tj = tq = 0
        for inn in range(inner):
            ta = time.time()
            for ar, kn_ in dazu:
                n0, n1 = len(W), len(kn_)
                if n1 == 0: continue
                if ar < 2: k = r.aus_schluessel(kn_); C = r.cwert(*k).astype(float); gn = ws(w, k) * (C - l0) - s.wert(k, K) - (t if ar == 1 else yq / rho); J1 = None if ohne else ju(k, C)
                else: j_ = kn_ // 2; J1 = np.zeros((n1, nw)); J1[np.arange(n1), j_] = np.where(kn_ % 2 == 0, 1.0, -1.0); ww = w[s.frei][j_]; gn = np.where(kn_ % 2 == 0, ww - wmin, wmax - ww)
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
                Bn = np.hstack([paarform(s, b, k, Q_[b]) for b in range(R_) if Q_[b].shape[1]]).T if nB and ar < 2 else np.zeros((nB, n1)); B = np.hstack([B, Bn]); W = np.concatenate([W, kn_]); art = np.concatenate([art, np.full(n1, ar)])
            # Diagonaldominanz: x_e (Summe ueber die Reihenfolgen desselben Typpaares) <= Vielfachheit mal Gewicht der Diagonalen
            pos = {int(a): i for i, a in enumerate(W) if art[i] == 1}; p1 = np.flatnonzero(art == 1); idn, oa, ob, ma, mb, dg = s.info(W[p1]); we = s.weich[oa] & s.weich[ob] & ~dg & dd; q1 = p1[we]; u_, inv = np.unique(idn[we], return_inverse=True); nz2 = len(u_); fi = np.zeros(nz2, int); fi[inv] = np.arange(len(inv)); da = np.array([pos[int(a)] for a in s.diagk[oa[we][fi]]], int); db_ = np.array([pos[int(a)] for a in s.diagk[ob[we][fi]]], int)
            B2 = sp.csr_matrix((np.concatenate([-np.ones(len(q1)), ma[we][fi], mb[we][fi]]).astype(float), (np.concatenate([inv, np.arange(nz2), np.arange(nz2)]), np.concatenate([q1, da, db_]))), shape=(nz2, len(W)))
            tb = time.time(); bs = np.maximum(np.abs(B).max(1, initial=0), 1e-12); a_ = (art == 1) * 1.0; xn, nu, de, de2, zz = nnqp5(S, g, a_, art == 0, B / bs[:, None], B2); de = de / bs; tc = time.time(); pw = art < 2; kw = r.aus_schluessel(W[pw]); MY = s.adjY(kw, xn[pw], eo); GABn = s.GAB; dY = [-(t_ @ (t_.T @ (2 * a))) for t_, a in zip(T, MY)]; dw = np.zeros(len(w)); p = 0; Zu = []
            if not ohne: dw[s.frei] = Ju.T @ xn / sigu
            for b in range(R_): nq = Q_[b].shape[1]; Zu.append(Q_[b] * np.sqrt(np.maximum(de[p:p + nq], 0))); p += nq
            dK = s.tab(eo, s.eo(dY)); zK = s.tab(s.eo(Zu)) if any(z.shape[1] for z in Zu) else (0, 0); Kl = (K[0] + dK[0] + zK[0], K[1] + dK[1] + zK[1]); kn, vv, nz = hole(Kl, np.maximum(w + dw, 1e-3), t + nu - max(0.02 * abs(nu), 2e-6), neup + len(W)); kn = kn[~np.isin(kn, W[art == 1])]; nneu = len(kn); kn = kn[:neup]
            wn = (w + dw)[s.frei]; sb = np.zeros(0, int) if ohne else np.concatenate([2 * np.flatnonzero(wn < wmin - 1e-6), 2 * np.flatnonzero(wn > wmax + 1e-6) + 1]); sb = sb[~np.isin(sb, W[art == 2])]; tj += tb - ta; tq += tc - tb
            if os.environ.get("LAUT"): print(f"    inn {inn} N {len(W)} linear {t+nu:.6f} neu {nneu}+{len(sb)} DD {nz2} davon mit del {(de2 > 1e-6).sum()} J {tb-ta:.1f} QP {tc-tb:.1f} Rest {time.time()-tc:.1f}", flush=True)
            if len(kn) + len(sb) == 0 or time.time() - t0 > sek or len(W) + len(kn) > nmax or inn == inner - 1: break
            be = (xn > 1e-8) | (art == 0) | np.isin(W, dkw)
            if be.sum() < 0.9 * len(W): W, g, art = W[be], g[be], art[be]; Ju = Ju if ohne else Ju[be]; S = S[np.ix_(be, be)]; B = B[:, be]; Js = [None if a is None else a[be] for a in Js]
            dazu = [(1, kn), (2, sb)]
        pen[0] = max(0.3, 2 * float(np.abs(xn[art == 0]).sum())); best = (merit(t, fe), 0.0, Y, K, w, t, fe, inf); ph0 = t; pwk = art < 2; kwk = r.aus_schluessel(W[pwk]); Ckw = r.cwert(*kwk).astype(float); soc = int(os.environ.get("SOC", 3)); sinfo = []; m00 = merit(t, fe); g2 = g.copy(); erste = (dY, Zu, dw)
        for so in range(soc + 1):
            Yn = [np.hstack([a + b, z]) for a, b, z in zip(Y, dY, Zu)]; wn = w.copy(); wn[s.frei] = np.clip((w + dw)[s.frei], wmin, wmax); Kn, pn, fn, in_ = mini(Yn, wn, t); me = merit(pn, fn); sinfo.append(f"{pn:.6f}/{fn:.0e}")
            if me > best[0]: best = (me, 1.0, Yn, Kn, wn, pn, fn, in_)
            if so == soc or best[0] > m00 + 0.9 * (nu + pen[0] * fe) or (so and me < best[0] - 1e-9) or time.time() - t0 > sek: break
            # Korrektur zweiter Ordnung: Abweichung von der Linearisierung auf den Paaren des Programms, dann dasselbe Programm mit verschobener rechter Seite
            g2 = g.copy(); g2[pwk] = (ws(wn, kwk) * (Ckw - l0) - s.wert(kwk, Kn) - np.where(art[pwk] == 1, t, 0.0)) - (S @ xn - B.T @ de)[pwk]; xn, nu2, de, de2, zz = nnqp5(S, g2, a_, art == 0, B / bs[:, None], B2); de = de / bs; MY = s.adjY(kwk, xn[pwk], eo); GABn = s.GAB; dY = [-(t_ @ (t_.T @ (2 * a))) for t_, a in zip(T, MY)]; dw = np.zeros(len(w)); p = 0; Zu = []
            if not ohne: dw[s.frei] = Ju.T @ xn / sigu
            for b in range(R_): nq = Q_[b].shape[1]; Zu.append(Q_[b] * np.sqrt(np.maximum(de[p:p + nq], 0))); p += nq
            dK = s.tab(eo, s.eo(dY)); zK = s.tab(s.eo(Zu)) if any(z.shape[1] for z in Zu) else (0, 0)
        gewinn = best[0] - m00
        if gewinn < 0.3 * (nu + pen[0] * fe): dY, Zu, dw = erste
        for st in (() if gewinn >= 0.3 * (nu + pen[0] * fe) else (0.5, 0.25, 0.1, 0.03, 0.01)):
            Yn = [np.hstack([a + st * b, np.sqrt(st) * z]) for a, b, z in zip(Y, dY, Zu)]; wn = w.copy(); wn[s.frei] = np.clip((w + st * dw)[s.frei], wmin, wmax); Kn, pn, fn, in_ = mini(Yn, wn, t); me = merit(pn, fn)
            if os.environ.get("LAUT") == "2": print(f"      st {st} t {pn:.6f} erzw {fn:.1e} {in_}", flush=True)
            if me > best[0]: best = (me, st, Yn, Kn, wn, pn, fn, in_)
            if me > merit(t, fe) + 0.5 * st * nu: break
            if best[1] > 0 and me < best[0]: break
        m0 = merit(t, fe); me, st, Y, K, w, t, fe, inf = best; p1 = art == 1; xk = dict(zip(W[p1].tolist(), xn[p1].tolist())); yq = xn[art == 0]; dn = np.sqrt(sum((a * a).sum() for a in dY)); it += 1; sig0 = sigma
        fk = 0.3 if st >= 0.99 else 0.8 if st >= 0.4 else 6.0 if st <= 0.03 else 2.5 if st <= 0.1 else 1.3
        sigma = float(np.clip(sigma * fk, 1e-7, 100)); Mn = [(a + a.T) / 2 for a in s.Mvoll(*GABn)]; ewn = []; p = 0; Yk = []
        for b in range(R_):
            e, Q = np.linalg.eigh(Mn[b]); ewn.append(e[0]); nq = Q_[b].shape[1]; gut = de[p:p + nq] > 1e-7; p += nq; nn = min(3, int((e < -1e-6).sum())); V = np.hstack([Q[:, :nn], Q_[b][:, gut][:, :pool]]); Q_[b] = V[:, :pool]
            uu, sv, _ = np.linalg.svd(Y[b], full_matrices=False); g_ = sv > 3e-3; Yk.append((uu, sv, g_))
        for lim in (rmax, int(1.3 * rmax), int(1.7 * rmax), 3 * rmax):
            Yt = [uu[:, :lim][:, g_[:lim]] * sv[:lim][g_[:lim]] for uu, sv, g_ in Yk]; Kk, pk, fk_, ik = mini(Yt, w, t)
            if merit(pk, fk_) >= me - 0.1 * max(me - m0, 1e-7): Y, K, t, fe, inf = Yt, Kk, pk, fk_, ik; break
        else:
            if it % 5 == 0: Y, K, t, fe, inf = Yt, Kk, pk, fk_, ik
        print(f"S {it} t {t:.6f} (vorher {ph0:.6f}, linear {ph0 + nu:.6f}) erzw {fe:.0e} st {st} |dY| {dn:.1e} neu {de.sum():.1e} sigma {sig0:.1e} pen {pen[0]:.2f} | N {len(W)} inn {inn} aktiv {int((xn[p1] > 1e-6).sum())} mit del {(de2 > 1e-6).sum()} (alle: {inf}) SOC {sinfo} kl.EW {min(ewn):.1e} Rang {[y.shape[1] for y in Y]} | J {tj:.0f} QP {tq:.0f} ges {time.time()-t1:.0f}s, {time.time()-t0:.0f}s", flush=True)
        np.savez(datei + ".tmp.npz", Y=leer(Y), F=leer([a @ y for a, y in zip(s.U, Y)]), t=t, lam=l0, w=w, keys=W[p1], x=xn[p1], y=yq, m=s.m, ew=np.array(ewn), fe=fe); os.replace(datei + ".tmp.npz", datei)
        if ziel is not None and t > ziel and fe < 1e-6: break
        if abs(nu) < 1e-6 and min(ewn) > -1e-4 and fe < 1e-6: print("fertig"); break
        if st == 0 and sig0 > 50: print("kein Fortschritt"); break
    return Y, w, t
def laden(s, z, sch):
    if "F" in z: Y = [a.T @ (g @ np.array(f, float)) for a, g, f in zip(s.U, s.Gm, z["F"])]
    else: voll = Wl(s.m, float(z["lam"]), float(z["lam"])); Y = [a.T @ (g @ (v @ np.array(y, float))) for a, g, v, y in zip(s.U, s.Gm, voll.U, z["Y"])]
    Y2 = []
    for y in Y: uu, sv, _ = np.linalg.svd(y, full_matrices=False); g = sv > sch; Y2.append(uu[:, g] * sv[g])
    return Y2
if __name__ == "__main__":
    m = int(sys.argv[1]); s = FaceD(m, 7 / 3 if m == 8 else m * (m - 3) / 18); E = os.environ.get
    if sys.argv[4] == "-": rng = np.random.default_rng(0); Y = [0.05 * rng.normal(size=(n, 4)) for n in s.nb]; w = np.ones(len(s.bvert)); x0 = k0 = None
    else: z = np.load(sys.argv[4], allow_pickle=True); Y = laden(s, z, float(E("SCHW", 3e-3))); w = np.array(z["w"], float) if "w" in z and E("MITW") == "1" else np.ones(len(s.bvert)); x0, k0 = np.maximum(z["x"], 0), z["keys"]
    lauf_sqpd(s, sys.argv[2], float(sys.argv[3]), Y, w, x0, k0, ne=int(E("NE", 1600)), sigma=float(E("SIG", 0.3)), sigu=float(E("SIGU", 0.01)), rmax=int(E("RMAX", 40)), nmax=int(E("NMAX", 4200)), ohne=E("MITW") != "1", rho=float(E("RHO", 1e3)), ziel=float(E("ZIEL")) if E("ZIEL") else None, dd=E("OHNEDD") != "1")
