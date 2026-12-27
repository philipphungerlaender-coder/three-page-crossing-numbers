"""Zertifikat mit mehreren Diagonalbedingungen, m = 9. Freie Zahlen v = (mu_1, mu_2, eta, D_1, kap_1, D_2, kap_2, ...). Fassungen a = 1..na mit j_a:
  (A)   C_st - 3 - eta - Summe mu_i W_i(s,t) - P_st >= phi                            alle Paare
  (B_a) sig (D_a + 2 j_a l_min(s) - Summe mu_i wd_i(s) - P_ss - 2 h^a_s) >= phi       alle Typen, h^a = Summe alpha^a_k V_k
  (C_a) tau (kap_a - |alpha^a|^2) >= phi
  (E_a) rE (g_a(n) - bed_a(n)) >= phi,  g_a(n) = (eta n(n-1) + (6-D_a) n - kap_a)/2
Fassung mit j = 0: Listen ohne gutes Tripel selbst (n >= n*). Fassung mit j >= 1: Rest T0 nach Wegnahme von k >= j guten Tripeln, E(T) >= E(T0) + j l_min(T0) + (k - j).
Aufruf: datei sekunden start.npz n1 n2 n0 [rang]   Umgebung BOX = 2 oder 9, JJ = "0,1" """
import sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
os.environ.setdefault("OMP_NUM_THREADS", "2")
from sqp import *
import rel as relmod, boxw, typen9
U = os.environ.get; SIG_, TAU_, RE_ = float(U("SIGB", 0.1)), float(U("TAU", 0.02)), float(U("RE", 0.03)); NMIN, NMAXE = int(U("NMIN", 4)), int(U("NMAXE", 45)); RAND = float(U("RAND", 0.01)); BOX = int(U("BOX", 9)); JJ = [float(a) for a in U("JJ", "0,1").split(",")]; NA = len(JJ); GG = float(U("GG", 1))
NEUN = [f for f in range(19683) if (boxw.dig[f][1:8] == np.array([0, 0, 1, 1, 1, 2, 2])).all()]
if BOX == 4: NEUN = [f for f in NEUN if boxw.dig[f][0] != 1 and boxw.dig[f][8] != 1]
if BOX == 8: NEUN = [f for f in NEUN if not (boxw.dig[f][0] == 1 and boxw.dig[f][8] == 1)]
CAP = float(U("CAP", 99))
class RelW(relmod.Rel):
    def vorb(s, v, ziele):
        s.v = np.array(v, float); s.ziele = ziele; s.sig, s.tau, s.rE = SIG_, TAU_, RE_; s.K9 = boxw.Kasten(NEUN); al = np.arange(s.n3); s.WF = [None, lambda d, fs, ft: s.K9.paar(np.asarray(d), np.asarray(fs), np.asarray(ft))]; assert BOX == 8; s.l = np.minimum(typen9.lmin().astype(float), CAP); K2 = boxw.Kasten(typen9.ZWEI); s.WF[0] = lambda d, fs, ft: K2.paar(np.asarray(d), np.asarray(fs), np.asarray(ft))
        s.wd = [K2.mit.any(0) * 1.0, s.K9.mit.any(0) * 1.0]; s.opt = np.flatnonzero((s.wd[0] + s.wd[1]) > 0); st = {1: ziele[0], 2: ziele[1], 0: ziele[2]}; s.nE, s.bed = [], []
        for j in JJ:
            if j == 0: ns = np.array([n for n in range(3, NMAXE + 1) if n >= st[n % 3]]); be = np.array([2.0 if n % 3 else -1.0 for n in ns])
            else: ns = np.arange(NMIN, NMAXE + 1); be = np.array([(2.0 if n % 3 else -1.0) - GG * (max((st[n % 3] - n) / 3, max(1, int(np.ceil(j)))) - j) for n in ns])
            s.nE.append(ns); s.bed.append(be + RAND)
        s.idx = np.flatnonzero(np.isin(s.reps, s.opt)); s.Wt = [[[F(np.full(s.n3, d), np.full(s.n3, int(s.reps[i])), al).astype(np.float64) for F in s.WF] for i in s.idx] for d in range(s.nd)]; s.sp = [(s.nd + 3 * a, s.nd + 3 * a + 1, s.nd + 3 * a + 2) for a in range(NA)]
    mu = property(lambda s: s.v[:2]); eta = property(lambda s: s.v[2])
    def Df(s, a): return s.v[3 + 2 * a]
    def kf(s, a): return s.v[4 + 2 * a]
    def g(s, a, n): n = np.asarray(n, float); return (s.eta * n * (n - 1) + (6 - s.Df(a)) * n - s.kf(a)) / 2
    def dg(s, a, f): return s.Df(a) + 2 * JJ[a] * s.l[f] - sum(m_ * w[f] for m_, w in zip(s.mu, s.wd))
    def cwert(s, d, fs, ft):
        d, fs, ft = np.asarray(d), np.asarray(fs), np.asarray(ft); p = d < s.nd; c = np.empty(len(d)); c[p] = relmod.Rel.cwert(s, d[p], fs[p], ft[p]) - 3 - s.eta - sum(m_ * F(d[p], fs[p], ft[p]) for m_, F in zip(s.mu, s.WF))
        for a, (B, C, E) in enumerate(s.sp): q = d == B; c[q] = s.sig * s.dg(a, fs[q]); c[d == C] = s.tau * s.kf(a); e = d == E; c[e] = s.rE * (s.g(a, fs[e]) - s.bed[a][fs[e] - s.nE[a][0]] if len(np.unique(np.diff(s.nE[a]))) == 1 else s.g(a, fs[e]) - s.bed[a][np.searchsorted(s.nE[a], fs[e])])
        return c
    def wabl(s, d, fs, ft):
        d, fs, ft = np.asarray(d), np.asarray(fs), np.asarray(ft); A = np.zeros((len(d), 3 + 2 * NA)); p = d < s.nd; A[p, 2] = -1
        for i in range(2): A[p, i] = -s.WF[i](d[p], fs[p], ft[p])
        for a, (B, C, E) in enumerate(s.sp):
            q = d == B; A[q, 3 + 2 * a] = s.sig; A[d == C, 4 + 2 * a] = s.tau; e = d == E; n = fs[e].astype(float); A[e, 2] = s.rE * n * (n - 1) / 2; A[e, 3 + 2 * a] = -s.rE * n / 2; A[e, 4 + 2 * a] = -s.rE / 2
            for i in range(2): A[q, i] = -s.sig * s.wd[i][fs[q]]
        return A
    def pdiag(s, K, f): S = s.msk[f]; return sum(K[0][0][S[:, p], S[:, p]] for p in range(3)) + sum(K[1][0][S[:, p], S[:, q]] for p in range(3) for q in range(3) if p != q)
    def suche_k(s, K, lam, schw, mx=20_000_000):
        reps = s.reps; l0 = 3 + s.eta; n, a, b, c, v, mi, ar = relmod.Rel.suche(s, K[0], K[1], lam + l0, schw, mx, reps); nr = len(reps); weg = np.isin(b, s.opt); voll = n >= mx
        A, B_, C_, V = [a[~weg]], [b[~weg]], [c[~weg]], [v[~weg]]; mi = mi.copy(); ar = ar.copy()
        for d in range(s.nd):
            R = s.c[d] - K[0][d]; H = K[1][d]
            for ii, i in enumerate(s.idx):
                f = int(reps[i]); S = s.msk[f]; val = np.zeros(s.n3)
                for p in range(3): r = R[S[p]] - H[S[(p + 1) % 3]] - H[S[(p + 2) % 3]]; val += r[s.msk[:, p]]
                val = val - lam - l0 - sum(m_ * w for m_, w in zip(s.mu, s.Wt[d][ii])); z = d * nr + i; j = int(np.argmin(val)); mi[z] = val[j]; ar[z] = j; q = np.flatnonzero(val < schw)
                A.append(np.full(len(q), d, np.int32)); B_.append(np.full(len(q), f, np.int32)); C_.append(q.astype(np.int32)); V.append(val[q].astype(np.float32))
        S = s.msk[reps]; pd = s.pdiag(K, reps); s.teile = [float(mi.min())]
        for a, (B, C, E) in enumerate(s.sp):
            h = K[2][a]; vd = s.sig * (s.dg(a, reps) - pd - 2 * (h[S[:, 0]] + h[S[:, 1]] + h[S[:, 2]])) - lam; q = np.flatnonzero(vd < schw); A.append(np.full(len(q), B, np.int32)); B_.append(reps[q].astype(np.int32)); C_.append(reps[q].astype(np.int32)); V.append(vd[q].astype(np.float32))
            vk = s.tau * (s.kf(a) - K[3][a]) - lam; ve = s.rE * (s.g(a, s.nE[a]) - s.bed[a]) - lam; s.teile += [float(vd.min()), float(vk), float(ve.min())]
            if vk < schw: A.append(np.array([C], np.int32)); B_.append(np.zeros(1, np.int32)); C_.append(np.zeros(1, np.int32)); V.append(np.array([vk], np.float32))
            q = np.flatnonzero(ve < schw); A.append(np.full(len(q), E, np.int32)); B_.append(s.nE[a][q].astype(np.int32)); C_.append(np.zeros(len(q), np.int32)); V.append(ve[q].astype(np.float32))
        A, B_, C_, V = map(np.concatenate, (A, B_, C_, V)); return voll, A, B_, C_, V, mi, ar, min(s.teile)
    def kanon(s, d, fs, ft):
        d, fs, ft = np.asarray(d), np.asarray(fs), np.asarray(ft); o = np.empty(len(d), np.int64); e = (d >= s.nd) & ((d - s.nd) % 3 > 0); o[~e] = relmod.Rel.kanon(s, d[~e], fs[~e], ft[~e]); o[e] = d[e].astype(np.int64) * s.n3 ** 2 + fs[e].astype(np.int64) * s.n3 + ft[e]; return o
class SqpW(Sqp):
    def stern(s): s.b0 = [i for i, k in enumerate(s.kopf) if k[0] == "t" and k[1] == 0 and k[2] == "E"][0]; b = s.b0; s.E[b] = np.hstack([s.E[b], np.zeros((s.n2, NA))]); s.O[b] = np.hstack([s.O[b], np.zeros((s.n2, NA))]); s.nb[b] += NA; s.st = [s.nb[b] - NA + a for a in range(NA)]
    def tab4(s, Y, dY=None):
        K = s.tab(s.eo(Y), None if dY is None else s.eo(dY)); y = Y[s.b0]; e = s.E[s.b0]; ey = e @ y
        if dY is None: return K[0], K[1], np.array([ey @ y[t] for t in s.st]), np.array([float(y[t] @ y[t]) for t in s.st])
        z = dY[s.b0]; ez = e @ z; return K[0], K[1], np.array([ey @ z[t] + ez @ y[t] for t in s.st]), np.array([2 * float(y[t] @ z[t]) for t in s.st])
    def wert(s, k, K):
        d = k[0]; o = np.zeros(len(d)); p = np.flatnonzero(d < s.r.nd)
        if len(p): o[p] = Sqp.wert(s, tuple(np.ascontiguousarray(a[p], dtype=np.int32) for a in k), K[:2])
        for a, (B, C, E) in enumerate(s.r.sp):
            q = np.flatnonzero(d == B)
            if len(q): f = k[1][q]; S = s.r.msk[f]; h = K[2][a]; o[q] = s.r.sig * (s.r.pdiag(K, f) + 2 * (h[S[:, 0]] + h[S[:, 1]] + h[S[:, 2]]))
            o[d == C] = s.r.tau * K[3][a]
        return o
    def adjY(s, k, v, eo):
        d = k[0]; p = np.flatnonzero(d < s.r.nd); qs = [np.flatnonzero(d == B) for B, _, _ in s.r.sp]; qa = np.concatenate(qs); f = k[1][qa].astype(np.int32); kk = (np.concatenate([d[p], np.zeros(len(qa), np.int32)]).astype(np.int32), np.concatenate([k[1][p], f]).astype(np.int32), np.concatenate([k[2][p], f]).astype(np.int32)); w = np.concatenate([v[p], s.r.sig * v[qa]])
        aus = Sqp.adjY(s, kk, w, eo); E = s.E[s.b0]; y = s.Yakt[s.b0]; vbs, xks = [], []; A = aus[s.b0].copy()
        for a, q in enumerate(qs):
            g = np.zeros(s.n2); [np.add.at(g, s.r.msk[k[1][q], c], s.r.sig * v[q]) for c in range(3)]; vb = E.T @ g; xk = s.r.tau * v[d == s.r.sp[a][1]].sum(); vbs.append(vb); xks.append(xk); t = s.st[a]; A += np.outer(vb, y[t]); A[t] += vb @ y + xk * y[t]
        aus[s.b0] = A; s.GAB = (*s.GAB, vbs, xks); return aus
    def Mvoll(s, GA, GB, vbs, xks):
        M = Sqp.Mvoll(s, GA, GB); A = M[s.b0].copy()
        for t, vb, xk in zip(s.st, vbs, xks): A[:, t] += vb; A[t] += vb; A[t, t] += xk
        M[s.b0] = A; return M
    def jac(s, b, k, Y, T):
        d = k[0]; J = np.zeros((len(d), T.shape[1] * Y.shape[1]), np.float32); p = np.flatnonzero(d < s.r.nd)
        if len(p): J[p] = Sqp.jac(s, b, tuple(a[p] for a in k), Y, T)
        for a, (B, C, _) in enumerate(s.r.sp):
            q = np.flatnonzero(d == B); t = s.st[a]
            if len(q):
                f = k[1][q]; z = np.zeros(len(q), np.int32); D = Sqp.jac(s, b, (z, f, f), Y, T)
                if b == s.b0: S = s.r.msk[f]; E = s.E[b]; vT = sum((E @ T)[S[:, c]] for c in range(3)); vY = sum((E @ Y)[S[:, c]] for c in range(3)); D = D + (2 * (vT[:, :, None] * Y[t][None, None, :] + T[t][None, :, None] * vY[:, None, :])).reshape(len(q), -1).astype(np.float32)
                J[q] = np.float32(s.r.sig) * D
            r = np.flatnonzero(d == C)
            if len(r) and b == s.b0: J[r] = (2 * s.r.tau * np.outer(T[t], Y[t])).reshape(1, -1).astype(np.float32)
        return J
    def pform(s, b, k, V):
        d = k[0]; o = np.zeros((len(d), V.shape[1])); p = np.flatnonzero(d < s.r.nd)
        if len(p): o[p] = paarform(s, b, tuple(a[p] for a in k), V)
        for a, (B, C, _) in enumerate(s.r.sp):
            q = np.flatnonzero(d == B); t = s.st[a]
            if len(q):
                f = k[1][q]; z = np.zeros(len(q), np.int32); A = paarform(s, b, (z, f, f), V)
                if b == s.b0: S = s.r.msk[f]; v = sum((s.E[b] @ V)[S[:, c]] for c in range(3)); A = A + 2 * v * V[t]
                o[q] = s.r.sig * A
            if b == s.b0: o[d == C] = s.r.tau * V[t] ** 2
        return o
RHO = np.array([float(a) for a in U("RHO", "5,5,0.3,30,600").split(",")]); RHO = np.concatenate([RHO[:3]] + [RHO[3:]] * NA)
if BOX == 2: RHO[1] = 0
if BOX == 4: RHO[0] = 0
def lauf(s, datei, sek, Y, x0=None, k0=None, ne=2200, sigma=3e-1, rmax=36, tol=2e-6, pool=8, ziel=None, inner=8, neup=400, nmax=3300):
    r = s.r; t0 = time.time(); nr = len(r.reps); R_ = len(Y); add = lambda *Ks: tuple(sum(x) for x in zip(*Ks)); null = (0, 0, 0, 0); fest = np.concatenate([np.concatenate([[C * r.n3 ** 2], E * r.n3 ** 2 + r.nE[a].astype(np.int64) * r.n3]) for a, (B, C, E) in enumerate(r.sp)]).astype(np.int64); nv = 3 + 2 * NA
    def mini(Y): K = s.tab4(Y); return K, r.suche_k(K, 0.0, -1e9, mx=10)[7]
    def hole(K, lam, schw, hoechst):
        q = r.suche_k(K, lam, schw, mx=3_000_000)
        if q[0]: mi, ar = q[5], q[6]; z = np.flatnonzero(mi < schw); sp = q[1] >= r.nd; kn = np.concatenate([r.kanon((z // nr).astype(np.int32), r.reps[z % nr], ar[z]), r.kanon(q[1][sp], q[2][sp], q[3][sp])]); vv = np.concatenate([mi[z], q[4][sp]])
        else: kn, vv = r.kanon(q[1], q[2], q[3]), q[4]
        o = np.argsort(vv, kind="stable"); kn, vv = kn[o], vv[o]; _, i = np.unique(kn, return_index=True); i = np.sort(i); return kn[i][:hoechst], vv[i][:hoechst], len(i)
    K, phi = mini(Y); print(f"Start phi {phi:.6f} Teile {['%.4f' % a for a in r.teile]} v {np.round(r.v, 4)} Raenge {[y.shape[1] for y in Y]}", flush=True); xk = {} if x0 is None else dict(zip(k0.tolist(), x0.tolist())); it = 0; Q_ = [np.zeros((n, 0)) for n in s.nb]; leer = lambda L: np.array(L + [None], dtype=object)[:-1]; delta = 0.01
    while time.time() - t0 < sek:
        alt = np.array([a for _, a in sorted(((b, a) for a, b in xk.items() if b > (1e-7 if it else 3e-5)), reverse=True)[:int(1.4 * ne)]], np.int64); kn, vv, nz = hole(K, phi, delta, max(400, ne - len(alt))); delta = delta * (0.7 if nz > ne else 1.3); keys = np.union1d(np.union1d(kn, alt), fest); x = np.array([xk.get(int(a), 0.0) for a in keys]); s.Yakt = Y; eo = s.eo(Y)
        if x.sum() <= 0: k = r.aus_schluessel(keys); x = np.exp(-(r.cwert(*k) - s.wert(k, K) - phi) / 0.01)
        x /= x.sum(); s.adjY(r.aus_schluessel(keys), x, eo); M = [(a + a.T) / 2 for a in s.Mvoll(*s.GAB)]; T = []
        for b in range(R_): e, Q = np.linalg.eigh(M[b]); T.append(Q / np.sqrt(2 * np.maximum(e, 0) + sigma))
        Js = [None] * R_; S = np.zeros((0, 0)); B = np.zeros((sum(q.shape[1] for q in Q_), 0)); g = np.zeros(0); W = np.zeros(0, np.int64); dazu = keys; tj = tq = 0; v0 = r.v.copy(); wm = np.zeros((0, nv))
        for inn in range(inner):
            ta = time.time(); k = r.aus_schluessel(dazu); g = np.concatenate([g, r.cwert(*k).astype(float) - s.wert(k, K) - phi]); n0, n1 = len(W), len(dazu); Sn = np.zeros((n0 + n1, n0 + n1)); Sn[:n0, :n0] = S; S21 = np.zeros((n1, n0), np.float32); S22 = np.zeros((n1, n1), np.float32); wn = r.wabl(*k)
            for b in range(R_):
                if Y[b].shape[1] == 0: continue
                J = s.jac(b, k, Y[b], T[b]); S22 += J @ J.T
                if n0: S21 += J @ Js[b].T; Js[b] = np.vstack([Js[b], J])
                else: Js[b] = J
            S21 = S21 + (wn * RHO) @ wm.T; S22 = S22 + (wn * RHO) @ wn.T; wm = np.vstack([wm, wn]); Sn[n0:, :n0] = S21; Sn[:n0, n0:] = S21.T; Sn[n0:, n0:] = (S22 + S22.T) / 2; S = Sn; Bn = [s.pform(b, k, Q_[b]) for b in range(R_) if Q_[b].shape[1]]; B = np.hstack([B, np.hstack(Bn).T]) if Bn else np.zeros((0, n0 + n1)); W = np.concatenate([W, dazu]); tb = time.time()
            bs = np.maximum(np.abs(B).max(1, initial=0), 1e-12); xn, nu, de = nnqp2(S, g, B / bs[:, None], tol=1e-8, maxit=50); de = de / bs; tc = time.time(); kw = r.aus_schluessel(W); MY = s.adjY(kw, xn, eo); GABn = s.GAB; dY = [-(t @ (t.T @ (2 * a))) for t, a in zip(T, MY)]; p = 0; Zu = []
            for b in range(R_): nq = Q_[b].shape[1]; Zu.append(Q_[b] * np.sqrt(np.maximum(de[p:p + nq], 0))); p += nq
            Kl = add(K, s.tab4(Y, dY), s.tab4(Zu) if any(z.shape[1] for z in Zu) else null); dv = RHO * (xn @ wm); r.v = v0 + dv; kn, vv, nz = hole(Kl, phi + nu, -max(0.05 * nu, 1e-7), neup + len(W)); r.v = v0.copy(); kn = kn[~np.isin(kn, W)][:neup]; tj += tb - ta; tq += tc - tb
            if len(kn) == 0 or time.time() - t0 > sek or len(W) + len(kn) > nmax: break
            be = (xn > 1e-8) | ((kw[0] >= r.nd) & ((kw[0] - r.nd) % 3 > 0))
            if be.sum() < 0.9 * len(W):
                W, g, xn, wm = W[be], g[be], xn[be], wm[be]; S = S[np.ix_(be, be)]; B = B[:, be]
                for b in range(R_): Js[b] = None if Js[b] is None else Js[b][be]
            dazu = kn
        Js = None; J = None; best = (phi, 0.0, Y, K)
        for st in (1.0, 0.5, 0.25, 0.1, 0.03, 0.01):
            Yn = [np.hstack([a + st * b, np.sqrt(st) * z]) for a, b, z in zip(Y, dY, Zu)]; r.v = v0 + st * dv
            if U("HART"): Yn = [(lambda u, sv: u[:, :rmax] * sv[:rmax])(*np.linalg.svd(y, full_matrices=False)[:2]) for y in Yn]
            Kn, pn = mini(Yn)
            if pn > best[0]: best = (pn, st, Yn, Kn)
            if pn > phi + 0.5 * st * nu: break
            if best[1] > 0 and pn < best[0]: break
        ph0 = phi; phi, st, Y, K = best; r.v = v0 + st * dv; xk = dict(zip(W.tolist(), xn.tolist())); dn = np.sqrt(sum((a * a).sum() for a in dY)); it += 1; sig0 = sigma
        if st >= 0.99: sigma = max(sigma * 0.3, 1e-7)
        elif st >= 0.4: sigma = max(sigma * 0.8, 1e-7)
        elif st <= 0.03: sigma = min(sigma * 6, 100.0)
        elif st <= 0.1: sigma = min(sigma * 2.5, 100.0)
        else: sigma = min(sigma * 1.3, 100.0)
        Mn = [(a + a.T) / 2 for a in s.Mvoll(*GABn)]; ewn = []; p = 0; Yk = []
        for b in range(R_):
            e, Q = np.linalg.eigh(Mn[b]); ewn.append(e[0]); nq = Q_[b].shape[1]; gut = de[p:p + nq] > 1e-7; p += nq; nn = min(3, int((e < -1e-6).sum())); V = np.hstack([Q[:, :nn], Q_[b][:, gut][:, :pool]]); Q_[b] = V[:, :(0 if U("HART") else pool)]
            Yk.append(np.linalg.svd(Y[b], full_matrices=False)[:2])
        for gr, cap in (((0.0, rmax),) if U("HART") else ((2e-3, rmax), (1e-3, rmax + 4), (5e-4, rmax + 8), (2e-4, rmax + 12))):
            Yv = [u[:, (sv > gr) & (np.arange(len(sv)) < cap)] * sv[(sv > gr) & (np.arange(len(sv)) < cap)] for u, sv in Yk]; Kk, pk = mini(Yv)
            if pk >= phi - 3e-2 * max(phi - ph0, 1e-7) or gr == 2e-4 or U("HART"): Y, K, phi = Yv, Kk, pk; break
        mini(Y); kw = r.aus_schluessel(W); xs = [float(xn[kw[0] < r.nd].sum())] + [float(xn[kw[0] == r.nd + i].sum()) for i in range(3 * NA)]; ew_ = [sorted(((round(float(a), 3), int(n)) for a, n in zip(xn[kw[0] == E], kw[1][kw[0] == E]) if a > 1e-3), reverse=True)[:4] for _, _, E in r.sp]; gr_ = xn @ wm
        print(f"S {it} phi {phi:.6f} (vorher {ph0:.6f}, linear {ph0 + nu:.6f}) st {st} |dY| {dn:.1e} sigma {sig0:.1e} | N {len(W)} inn {inn} aktiv {int((xn > 1e-6).sum())} Gewichte {['%.3f' % a for a in xs]} E {ew_} v {np.round(r.v, 4).tolist()} grad {['%.1e' % a for a in gr_]} kl.EW {min(ewn):.1e} Rang {[y.shape[1] for y in Y]} | J {tj:.0f} QP {tq:.0f} ges {time.time() - t0:.0f}s", flush=True)
        np.savez(datei + ".tmp.npz", Y=leer(Y), lam=phi, keys=W, x=xn, m=s.m, ew=np.array(ewn), v=r.v, ziele=np.array(r.ziele), skal=np.array([r.sig, r.tau, r.rE]), JJ=np.array(JJ), box=BOX); os.replace(datei + ".tmp.npz", datei)
        if nu < tol and min(ewn) > -1e-3 and len(kn) == 0: print("fertig"); break
        if ziel is not None and phi > ziel: break
    return Y, phi
def lade(start, ziele, v=None, rang=None):
    m = 9; s = Sqp(m, 3.0); s.__class__ = SqpW; s.r.__class__ = RelW; z = np.load(start, allow_pickle=True); n3 = s.r.n3; nd = s.r.nd; gleich = "JJ" in z and [float(q) for q in z["JJ"]] == JJ
    if v is None:
        if gleich: v = z["v"]
        elif "JJ" in z: o = [float(q) for q in z["JJ"]]; i = [o.index(j) if j in o else len(o) - 1 for j in JJ]; v = np.concatenate([z["v"][:3]] + [z["v"][3 + 2 * a:5 + 2 * a] for a in i])
        elif "v" in z: v = np.concatenate([z["v"][:3]] + [z["v"][3:5]] * NA)
        else: mu, lam0, D0, sig, kap0, tau = z["par"]; phi = float(z["lam"]); v = [mu, 0.0, lam0 + phi - 3] + [D0 - phi / sig, kap0 - phi / tau] * NA
    s.r.vorb(v, ziele); Y, _ = ladeY(s, z); b = s.b0 = [i for i, k in enumerate(s.kopf) if k[0] == "t" and k[1] == 0 and k[2] == "E"][0]; alt = Y[b].shape[0] - s.nb[b]; s.stern()
    if alt == 1: Y[b] = np.vstack([Y[b]] + [Y[b][-1:]] * (NA - 1))
    elif alt == 0: Y[b] = np.vstack([Y[b], np.zeros((NA, Y[b].shape[1]))])
    elif "JJ" in z and not gleich: Y[b] = np.vstack([Y[b][:-alt]] + [Y[b][-alt + a][None] for a in i])
    if rang: Y = [(lambda u, sv: u[:, :rang] * sv[:rang])(*np.linalg.svd(y, full_matrices=False)[:2]) for y in Y]
    ks, x = z["keys"], np.maximum(z["x"], 0); dd, nn = ks // n3 ** 2, ks // n3 % n3; ok = (dd <= nd) | gleich
    for a, (_, _, E) in enumerate(s.r.sp): ok &= (dd != E) | np.isin(nn, s.r.nE[a])
    return s, Y, x[ok], ks[ok]
if __name__ == "__main__":
    datei, sek, start = sys.argv[1], float(sys.argv[2]), sys.argv[3]; ziele = tuple(int(a) for a in sys.argv[4:7]); s, Y, x, ks = lade(start, ziele, rang=int(sys.argv[7]) if len(sys.argv) > 7 else None)
    Y, phi = lauf(s, datei, sek, Y, x, ks, ne=int(U("NE", 2200)), sigma=float(U("SIG", 3e-1)), rmax=int(U("RMAX", 36)), ziel=float(U("ZIEL")) if U("ZIEL") else None)
    print("phi", phi, "v", s.r.v); [print(" g", JJ[a], {n: round(float(s.r.g(a, n)), 2) for n in (4, 5, 6, 7, 8, 10, 11, 13, 14, 16, 17, 19, 20, 22, 25, 30, 50)}) for a in range(NA)]
