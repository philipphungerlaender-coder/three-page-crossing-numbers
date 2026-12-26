"""Groesstes lam der vollen Relaxation: maximiere min_e (C_e - P_e(Y)), P = Summe von Quadraten weniger Funktionen, im vollen Funktionenraum.
Jeder Schritt loest ein quadratisches Programm (Linearisierung der fast scharfen Paare, Hessematrix 2 M(x) + sigma aus den Multiplikatoren).
Mit Gewichten (WMODE=1): (w_s+w_t)/2 (C_e - lam0) - P_e >= t, t wird maximiert, lam0 wird nachgezogen.
Aufruf: m datei sekunden schaetz start.npz   Umgebung: NE (Paare im QP), SIG, WMODE, LAM0, WMIN, WMAX"""
from bar import *
from wlam import Wl, lw
def nnqp(S, g, tol=1e-9, maxit=60):
    """min 1/2 x'Sx + g'x, sum x = 1, x >= 0 (innere Punkte); Rueckgabe x, Multiplikator nu mit Sx + g - nu >= 0"""
    n = len(g); x = np.full(n, 1.0 / n); Sx = S @ x; nu = float((Sx + g).min()) - 0.1 * (np.ptp(g) + 1e-3); z = Sx + g - nu; di = np.arange(n)
    for it in range(maxit):
        mu = x @ z / n; rd = Sx + g - nu - z
        if mu * n < tol * (1 + abs(nu)) and np.abs(rd).max() < 1e-9: break
        M = S.copy(); M[di, di] += z / x; L, info = lapack.dpotrf(M, lower=1, overwrite_a=1)
        if info: M = S.copy(); M[di, di] += z / x + 1e-9 * np.trace(S) / n; L, info = lapack.dpotrf(M, lower=1, overwrite_a=1)
        lo = lambda r: lapack.dpotrs(L, r, lower=1)[0]; e1 = lo(np.ones(n)); s1 = e1.sum()
        def ri(m_, k):
            r = -(rd) + (m_ - k) / x - z; a = lo(r); dnu = ((1 - x.sum()) - a.sum()) / s1; dx = a + dnu * e1; dz = (m_ - k) / x - z - z / x * dx; return dx, dz, dnu
        dx, dz, dnu = ri(0.0, 0.0); st = lambda v, d: min(1.0, 0.995 / max(1e-300, float((-d / v).max()))); ap, ad = st(x, dx), st(z, dz); mua = (x + ap * dx) @ (z + ad * dz) / n; sig = (mua / mu) ** 3; dx, dz, dnu = ri(sig * mu, dx * dz); a = min(st(x, dx), st(z, dz)); x = x + a * dx; z = z + a * dz; nu += a * dnu; Sx = S @ x
    return x, nu
class Sqp(Alm):
    def merk2(s, b, S_f):
        """Funktionswerte (gewichtet ueber die Seiten) der Typen mit Masken S_f (n x 3): Liste ueber Partner von (alpha, beta)"""
        e = np.array([[1, -1, 0], [1, 1, -2]]) / np.sqrt([[2], [6]]); ko = [np.ones(3)] if s.kopf[b][0] == "t" else [e[0], e[1]]; return ko
    def jac(s, b, k, Y, T):
        """Zeilen der Ableitung von P nach Y_b, transformiert: Funktionswerte mal T (n_b x n_b'); Rueckgabe n_e x (n_b' r)"""
        d, fs, ft = k; ms, mt = s.r.msk[fs], s.r.msk[ft]; E, O = s.E[b], s.O[b]; c, si = s.co[b][d][:, None], s.si[b][d][:, None]; ET, OT = (E @ T).astype(np.float32), (O @ T).astype(np.float32); EY, OY = (E @ Y).astype(np.float32), (O @ Y).astype(np.float32); n, r_, nT = len(d), Y.shape[1], T.shape[1]; J = np.zeros((n, nT, r_), np.float32); c = c.astype(np.float32); si = si.astype(np.float32); art = s.kopf[b][2]
        for w in s.merk2(b, None):
            w = w.astype(np.float32); su = lambda M, ma: sum(w[p] * M[ma[:, p]] for p in range(3))
            aT, aY, tT, tY = su(ET, ms), su(EY, ms), su(ET, mt), su(EY, mt); bT, bY, uT, uY = su(OT, ms), su(OY, ms), su(OT, mt), su(OY, mt)
            gT, gY, hT, hY = c * tT - si * uT, c * tY - si * uY, c * uT + si * tT, c * uY + si * tY
            if art != "O": J += aT[:, :, None] * gY[:, None, :]; J += gT[:, :, None] * aY[:, None, :]
            if art != "E": J += bT[:, :, None] * hY[:, None, :]; J += hT[:, :, None] * bY[:, None, :]
        return J.reshape(n, -1)
def nnqp2(S, g, B, tol=1e-9, maxit=80):
    """min 1/2 x'Sx + g'x, sum x = 1, x >= 0, B x >= 0; Rueckgabe x, nu, delta (Multiplikatoren zu Bx >= 0)"""
    n = len(g); nb = len(B); x = np.full(n, 1.0 / n); s_ = np.maximum(B @ x, 1e-2 / max(1, nb)); de = np.full(nb, 1e-3 / max(1, nb)); r0 = S @ x + g - B.T @ de; nu = float(r0.min()) - 0.1 * (np.ptp(g) + 1e-3); z = r0 - nu; di = np.arange(n)
    for it in range(maxit):
        mu = (x @ z + s_ @ de) / (n + nb); rd = S @ x + g - nu - B.T @ de - z; rs = B @ x - s_; rp = 1 - x.sum()
        if mu * (n + nb) < tol * (1 + abs(nu)) and np.abs(rd).max() < 1e-7 and np.abs(rs).max(initial=0) < 1e-8: break
        M = S.copy(); M[di, di] += z / x
        if nb: M += (B * (de / s_)[:, None]).T @ B
        L, info = lapack.dpotrf(M, lower=1, overwrite_a=1)
        if info: M = S.copy(); M += (B * (de / s_)[:, None]).T @ B; M[di, di] += z / x + 1e-9 * np.trace(S) / n; L, info = lapack.dpotrf(M, lower=1, overwrite_a=1)
        lo = lambda r: lapack.dpotrs(L, r, lower=1)[0]; e1 = lo(np.ones(n)); s1 = e1.sum()
        def ri(m_, k, ks):
            r = -rd + (m_ - k) / x - z + B.T @ ((m_ - ks) / s_ - de - de / s_ * rs); a = lo(r); dnu = (rp - a.sum()) / s1; dx = a + dnu * e1; dz = (m_ - k) / x - z - z / x * dx; ds = B @ dx + rs; dd = (m_ - ks) / s_ - de - de / s_ * ds; return dx, dz, dnu, ds, dd
        o = ri(0.0, 0.0, 0.0); st = lambda v, d: 1.0 if len(v) == 0 else min(1.0, 0.995 / max(1e-300, float((-d / v).max()))); ap, ad = min(st(x, o[0]), st(s_, o[3])), min(st(z, o[1]), st(de, o[4])); mua = ((x + ap * o[0]) @ (z + ad * o[1]) + (s_ + ap * o[3]) @ (de + ad * o[4])) / (n + nb); sig = (mua / mu) ** 3
        o = ri(sig * mu, o[0] * o[1], o[3] * o[4]); a = min(st(x, o[0]), st(z, o[1]), st(s_, o[3]), st(de, o[4])); x = x + a * o[0]; z = z + a * o[1]; nu += a * o[2]; s_ = s_ + a * o[3]; de = de + a * o[4]
    return x, nu, de
def paarform(s, b, k, V):
    """q' A_e q fuer die Spalten q von V (weisse Basis des Blocks b): Anteil der neuen Quadrate an P_e; Rueckgabe n_e x Spalten"""
    d, fs, ft = k; ms, mt = s.r.msk[fs], s.r.msk[ft]; E, O = s.E[b] @ V, s.O[b] @ V; c, si = s.co[b][d][:, None], s.si[b][d][:, None]; aus = 0
    for w in s.merk2(b, None): su = lambda M, ma: sum(w[p] * M[ma[:, p]] for p in range(3)); a, be, ta, tb = su(E, ms), su(O, ms), su(E, mt), su(O, mt); aus = aus + a * (c * ta - si * tb) + be * (c * tb + si * ta)
    return aus
def lauf_sqp(s, datei, sek, Y, lam, x0=None, k0=None, ne=2500, sigma=1e-2, rmax=26, tol=2e-6, pool=8, ziel=None, inner=8, neup=400, nmax=3600):
    """Aeussere Schritte: quadratisches Programm um Y; innere Schritte: verletzte Paare der LINEARISIERUNG (ueber alle Paare gesucht) werden nachgeladen"""
    r = s.r; t0 = time.time(); nr = len(r.reps); s.reps_ = r.reps; R_ = len(Y)
    def mini(Y): K = s.tab(s.eo(Y)); return K, float(r.suche(K[0], K[1], 0.0, -1e9, mx=10)[5].min())
    def hole(K, lam, schw, hoechst):
        """hoechstens so viele Paare mit C - P - lam < schw, die kleinsten, hoechstens drei je Zeile"""
        q = r.suche(K[0], K[1], lam, schw, mx=3_000_000)
        if q[0] >= 3_000_000: mi, ar = q[5], q[6]; z = np.flatnonzero(mi < schw); kn, vv = r.kanon((z // nr).astype(np.int32), r.reps[z % nr], ar[z]), mi[z]
        else: kn, vv = r.kanon(q[1], q[2], q[3]), q[4]
        o = np.argsort(vv, kind="stable"); kn, vv = kn[o], vv[o]; _, i = np.unique(kn, return_index=True); i = np.sort(i); return kn[i][:hoechst], vv[i][:hoechst], len(i)
    K, phi = mini(Y); print(f"Start phi {phi:.6f} Raenge {[y.shape[1] for y in Y]}", flush=True); xk = {} if x0 is None else dict(zip(k0.tolist(), x0.tolist())); it = 0; Q_ = [np.zeros((n, 0)) for n in s.nb]; leer = lambda L: np.array(L + [None], dtype=object)[:-1]; delta = 0.01
    while time.time() - t0 < sek:
        t1 = time.time(); alt = np.array([a for _, a in sorted(((b, a) for a, b in xk.items() if b > (1e-7 if it else 3e-5)), reverse=True)[:int(1.5 * ne)]], np.int64); kn, vv, nz = hole(K, phi, delta, max(400, ne - len(alt))); delta = delta * (0.7 if nz > ne else 1.3); keys = np.union1d(kn, alt); x = np.array([xk.get(int(a), 0.0) for a in keys]); eo = s.eo(Y)
        if x.sum() <= 0: k = r.aus_schluessel(keys); x = np.exp(-(r.cwert(*k) - s.wert(k, K) - phi) / 0.01)
        x /= x.sum(); s.adjY(r.aus_schluessel(keys), x, eo); M = [(a + a.T) / 2 for a in s.Mvoll(*s.GAB)]; T = []
        for b in range(R_): e, Q = np.linalg.eigh(M[b]); T.append(Q / np.sqrt(2 * np.maximum(e, 0) + sigma))
        Js = [None] * R_; S = np.zeros((0, 0)); B = np.zeros((sum(q.shape[1] for q in Q_), 0)); g = np.zeros(0); W = np.zeros(0, np.int64); dazu = keys; tj = tq = 0
        for inn in range(inner):
            ta = time.time(); k = r.aus_schluessel(dazu); g = np.concatenate([g, r.cwert(*k).astype(float) - s.wert(k, K) - phi]); n0, n1 = len(W), len(dazu); Sn = np.zeros((n0 + n1, n0 + n1)); Sn[:n0, :n0] = S; S21 = np.zeros((n1, n0), np.float32); S22 = np.zeros((n1, n1), np.float32)
            for b in range(R_):
                if Y[b].shape[1] == 0: continue
                J = s.jac(b, k, Y[b], T[b]); S22 += J @ J.T
                if n0: S21 += J @ Js[b].T; Js[b] = np.vstack([Js[b], J])
                else: Js[b] = J
            Sn[n0:, :n0] = S21; Sn[:n0, n0:] = S21.T; Sn[n0:, n0:] = (S22 + S22.T) / 2; S = Sn; Bn = [paarform(s, b, k, Q_[b]) for b in range(R_) if Q_[b].shape[1]]; B = np.hstack([B, np.hstack(Bn).T]) if Bn else np.zeros((0, n0 + n1)); W = np.concatenate([W, dazu]); tb = time.time()
            bs = np.maximum(np.abs(B).max(1, initial=0), 1e-12); xn, nu, de = nnqp2(S, g, B / bs[:, None], tol=1e-8, maxit=50); de = de / bs; tc = time.time(); kw = r.aus_schluessel(W); MY = s.adjY(kw, xn, eo); GABn = s.GAB; dY = [-(t @ (t.T @ (2 * a))) for t, a in zip(T, MY)]; p = 0; Zu = []
            for b in range(R_): nq = Q_[b].shape[1]; Zu.append(Q_[b] * np.sqrt(np.maximum(de[p:p + nq], 0))); p += nq
            dK = s.tab(eo, s.eo(dY)); zK = s.tab(s.eo(Zu)) if any(z.shape[1] for z in Zu) else (0, 0); Kl = (K[0] + dK[0] + zK[0], K[1] + dK[1] + zK[1]); kn, vv, nz = hole(Kl, phi + nu, -max(0.05 * nu, 1e-7), neup + len(W)); kn = kn[~np.isin(kn, W)][:neup]; tj += tb - ta; tq += tc - tb
            if os.environ.get('LAUT'): print(f'    inn {inn} N {len(W)} linear {phi+nu:.6f} neu {len(kn)} J {tb-ta:.1f} QP {tc-tb:.1f} Rest {time.time()-tc:.1f}', flush=True)
            if len(kn) == 0 or time.time() - t0 > sek or len(W) + len(kn) > nmax: break
            # Paare ohne Gewicht aus dem Programm nehmen
            be = (xn > 1e-8); 
            if be.sum() < 0.9 * len(W): W, g, xn = W[be], g[be], xn[be]; S = S[np.ix_(be, be)]; B = B[:, be]; Js = [None if a is None else a[be] for a in Js]
            dazu = kn
        best = (phi, 0.0, Y, K)
        for st in (1.0, 0.5, 0.25, 0.1, 0.03, 0.01):
            Yn = [np.hstack([a + st * b, np.sqrt(st) * z]) for a, b, z in zip(Y, dY, Zu)]; Kn, pn = mini(Yn)
            if pn > best[0]: best = (pn, st, Yn, Kn)
            if pn > phi + 0.5 * st * nu: break
            if best[1] > 0 and pn < best[0]: break
        ph0 = phi; phi, st, Y, K = best; xk = dict(zip(W.tolist(), xn.tolist())); dn = np.sqrt(sum((a * a).sum() for a in dY)); it += 1; sig0 = sigma
        if st >= 0.99: sigma = max(sigma * 0.3, 1e-7)
        elif st >= 0.4: sigma = max(sigma * 0.8, 1e-7)
        elif st <= 0.03: sigma = min(sigma * 6, 100.0)
        elif st <= 0.1: sigma = min(sigma * 2.5, 100.0)
        else: sigma = min(sigma * 1.3, 100.0)
        Mn = [(a + a.T) / 2 for a in s.Mvoll(*GABn)]; ewn = []; p = 0; Yk = []
        for b in range(R_):
            e, Q = np.linalg.eigh(Mn[b]); ewn.append(e[0]); nq = Q_[b].shape[1]; gut = de[p:p + nq] > 1e-7; p += nq; nn = min(3, int((e < -1e-6).sum())); V = np.hstack([Q[:, :nn], Q_[b][:, gut][:, :pool]]); Q_[b] = V[:, :pool]
            u, sv, _ = np.linalg.svd(Y[b], full_matrices=False); g_ = sv > 1e-3; g_[rmax:] = False; Yk.append(u[:, g_] * sv[g_])
        Kk, pk = mini(Yk)
        if pk >= phi - 1e-2 * max(phi - ph0, 1e-7): Y, K, phi = Yk, Kk, pk
        print(f"S {it} phi {phi:.6f} (vorher {ph0:.6f}, linear {ph0 + nu:.6f}) st {st} |dY| {dn:.1e} neu {de.sum():.1e} sigma {sig0:.1e} | N {len(W)} inn {inn} aktiv {int((xn > 1e-6).sum())} kl.EW {min(ewn):.1e} Rang {[y.shape[1] for y in Y]} pool {sum(q.shape[1] for q in Q_)} delta {delta:.2g} | J {tj:.0f} QP {tq:.0f} ges {time.time()-t1:.0f}s, {time.time()-t0:.0f}s", flush=True)
        np.savez(datei + ".tmp.npz", Y=leer(Y), lam=phi, keys=W, x=xn, m=s.m, ew=np.array(ewn)); os.replace(datei + ".tmp.npz", datei)
        if nu < tol and min(ewn) > -1e-4 and len(kn) == 0: print("fertig"); break
        if ziel is not None and phi > ziel: break
    return Y, phi
if __name__ == "__main__":
    m = int(sys.argv[1]); s = Sqp(m, float(sys.argv[4])); z = np.load(sys.argv[5], allow_pickle=True); Y, lam = ladeY(s, z); lauf_sqp(s, sys.argv[2], float(sys.argv[3]), Y, lam, np.maximum(z["x"], 0) if "x" in z else None, z["keys"] if "keys" in z else None, ne=int(os.environ.get("NE", 3000)), sigma=float(os.environ.get("SIG", 1e-2)))
