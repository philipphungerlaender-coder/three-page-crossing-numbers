"""Zweite Stufe fuer durch 3 teilbares m: Zielwert lam0 = m(m-3)/18 genau. Alle Funktionen verschwinden auf den optimalen Verteilungen (Seite der Kegelflaeche),
an den erzwungenen Paaren gilt Gleichheit, an allen uebrigen C - lam0 - P >= t; t wird maximiert.
Aufruf: m gradT gradS runden neue_Paare datei"""
from rel import *
from scipy.linalg import blas, lapack, solve_triangular, qr
import ipm as ip
def optimal(s):
    """optimale Tripel als Listen (Luecke, Folge relativ), Muster I = a^k b^k c^k und II (erste und letzte Stelle getauscht)"""
    m = s.m; k = m // 3; pot = 3 ** np.arange(m); I = np.repeat([2, 1, 0], k); T = []
    for mu in itertools.product((0, 1), repeat=3):
        t = []
        for i in range(3):
            f = (I + i) % 3                                                                     # Farben in relativer Lage: Luecke i k beginnt mit Farbe 2 + i
            if mu[i]: f = f.copy(); f[0], f[-1] = f[-1], f[0]
            t.append((i * k, int(f @ pot)))
        T.append(t)
    return T
def pruefe_opt(s, T):
    m = s.m
    for t in T:
        W = 0
        for g, f in t:
            for h, e in t:
                d = (h - g) % m; a, b = (f, e) if d <= m // 2 else (e, f); d = min(d, m - d); x = s.cwert(np.array([d]), np.array([a]), np.array([b]))[0]
                if d == 0: x = min(x, s.cwert(np.array([0]), np.array([b]), np.array([a]))[0])
                W += x
        assert W * 18 == 9 * m * (m - 3), (t, W)
def erzwungen(s, T, lam):
    """Paare (d, f, h) mit f aus einem optimalen Tripel, an denen C - lam = P gelten muss: h mit Summe der Kosten = 3 lam"""
    m = s.m; keys = []; alle = np.arange(s.n3, dtype=np.int32); n = s.n3
    def ko(g, f, h):                                                                            # Kosten zwischen (g,f) und (h, alle Folgen); beide Reihenfolgen in derselben Luecke
        d = (h - g) % m; F = np.full(n, f, np.int32)
        if d == 0: return [(np.zeros(n, np.int32), F, alle), (np.zeros(n, np.int32), alle, F)]
        return [(np.full(n, d, np.int32), F, alle)] if d <= m // 2 else [(np.full(n, m - d, np.int32), alle, F)]
    for t in T:
        for h in range(m):
            L = [ko(g, f, h) for g, f in t]; c = [np.min([s.cwert(*x) for x in l], 0) for l in L]; S = sum(c); assert S.min() >= 3 * lam - 1e-9, S.min(); z = np.flatnonzero(S < 3 * lam + 1e-9)
            for l, ci in zip(L, c):
                for x in l: w = s.cwert(*x); y = z[w[z] == ci[z]]; keys.append(s.kanon(*[a[y] for a in x]))
    return np.unique(np.concatenate(keys))
def kernbed(s, T):
    """je Block die linearen Bedingungen an die Koeffizienten (Zeilen) aus sum_i psi(s_i) = 0"""
    aus = []; e = np.array([[1, -1, 0], [1, 1, -2]]) / np.sqrt([[2], [6]])
    for teil, j, art, n in s.bl:
        E, O = s.F[teil]; th = 2 * np.pi * j / s.m; Z = []
        for t in T:
            for dg in range(s.m // 3):
                for w in ([np.ones(3)] if teil == "t" else [e[0], e[1]]):
                    c1 = c2 = 0
                    for g, f in t:
                        g_ = g + dg - 0.5; ue = sum(w[p] * E[s.msk[f, p]] for p in range(3)); uo = sum(w[p] * O[s.msk[f, p]] for p in range(3))
                        if art == "E": c1 = c1 + np.cos(th * g_) * ue; c2 = c2 + np.sin(th * g_) * ue
                        elif art == "O": c1 = c1 + np.cos(th * g_) * uo; c2 = c2 + np.sin(th * g_) * uo
                        else: c1 = c1 + np.concatenate([np.cos(th * g_) * ue, -np.sin(th * g_) * uo]); c2 = c2 + np.concatenate([np.sin(th * g_) * ue, np.cos(th * g_) * uo])
                    Z += [c1, c2]
        Z = np.array(Z); u, sv, vt = np.linalg.svd(Z, full_matrices=True); r = int((sv > 1e-9).sum()); aus.append((vt[:r], vt[r:]))
    return aus
def ipm_eq(s, A, c, w, Aq, cq, tol=1e-7, maxit=80, laut=False, zst=0.1, tmin=None):
    """max t: c - w t - A z >= 0, Aq z = cq, Z psd"""
    E, D = A.shape; q = len(cq); bl = [b[3] for b in s.bl]; so = np.cumsum([0] + s.dim); Z = [np.eye(n) * zst for n in bl]; zv = svec(s, Z); t = float(((c - A @ zv) / w).min()) - 0.5; x = np.full(E, 1.0 / E / w.mean()); X = [np.eye(n) * 0.1 for n in bl]; y = np.zeros(q); n_ = c - w * t - A @ zv; N = E + sum(bl); t0 = time.time(); B = A.T; stat = ""
    for it in range(maxit):
        rp = c - w * t - A @ zv - n_; rq = cq - Aq @ zv; Rd = [a - b for a, b in zip(smat(s, A.T @ x + Aq.T @ y), X)]; rl = 1 - w @ x; mu = (n_ @ x + sum((a * b).sum() for a, b in zip(X, Z))) / N; dinf = max(np.abs(r).max() for r in Rd if r.size); dual = c @ x + cq @ y
        if laut: print(f"   {it:3d} t {t:.7f} dual {dual:.7f} mu {mu:.1e} rp {np.abs(rp).max():.1e} rq {np.abs(rq).max(initial=0):.1e} Rd {dinf:.1e} rl {abs(rl):.1e} {time.time()-t0:.0f}s", flush=True)
        if mu * N < tol and max(np.abs(rp).max(), np.abs(rq).max(initial=0)) < 1e-7 and dinf < 1e-5: stat = "ok"; break
        if tmin is not None and t > tmin and mu * N < 1e-3 and max(np.abs(rp).max(), np.abs(rq).max(initial=0)) < 1e-8: stat = "genug"; break
        W = x / n_; M = blas.dsyrk(1.0, (A * np.sqrt(W)[:, None]).T, trans=0, lower=1); Zi = [np.linalg.inv(z) if len(z) else z for z in Z]; Zi = [(a + a.T) / 2 for a in Zi]
        for b, (n, a) in enumerate(zip(bl, so)):
            if n: ip.hs.hess(n, np.ascontiguousarray(X[b]), np.ascontiguousarray(Zi[b]), M, D, int(a))
        M[np.arange(D), np.arange(D)] *= 1 + 1e-13; L, info = lapack.dpotrf(M, lower=1, overwrite_a=1)
        if info: stat = f"Cholesky {info}"; break
        lo = lambda r: lapack.dpotrs(L, r, lower=1)[0]; U = np.hstack([(A.T @ (W * w))[:, None], Aq.T]); MU = lo(U); S = -U.T @ MU; S[0, 0] += (W * w * w).sum()
        def richtung(sig, k=None):
            m_ = sig * mu; ko = 0 if k is None else k[2] * k[3]; r1 = (m_ - ko - x * rp) / n_ - x; Rb = [m_ * zi - xx - r for zi, xx, r in zip(Zi, X, Rd)]
            if k is not None:
                for b in range(len(bl)): T = k[5][b] @ k[4][b] @ Zi[b]; Rb[b] = Rb[b] - (T + T.T) / 2
            g = svec(s, Rb) - A.T @ r1; h = np.linalg.solve(S, np.concatenate([[rl - w @ r1], rq]) - MU.T @ g); dz = lo(g) - MU @ h; dt = h[0]; dy = h[1:]; dn = rp - w * dt - A @ dz; dx = r1 + W * (A @ dz + w * dt); dZ = smat(s, dz); dX = []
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
class Flaeche:
    """Rel mit eingeschraenkten Basen (nur Funktionen, die auf den optimalen Verteilungen verschwinden)"""
    def __init__(s, r, N):
        s.r = r; s.m, s.nd, s.n2, s.n3 = r.m, r.nd, r.n2, r.n3; s.N = N; s.bl = [(t, j, a, len(v)) for (t, j, a, _), v in zip(r.bl, N)]; s.dim = [b[3] * (b[3] + 1) // 2 for b in s.bl]; s.D = sum(s.dim)
    def hoch(s, Z): return [v.T @ z @ v for v, z in zip(s.N, Z)]
    def k12(s, Z): return s.r.k12(s.hoch(Z))
    def zeilen(s, d, fs, ft):
        A = np.empty((len(d), s.D))
        for a in range(0, len(d), 2000):
            B = s.r.zeilen(d[a:a + 2000], fs[a:a + 2000], ft[a:a + 2000]); p = q = 0
            for (_, _, _, n), dm, v, dn in zip(s.r.bl, s.r.dim, s.N, s.dim):
                iu = np.triu_indices(n); M = np.zeros((len(B), n, n)); x = B[:, p:p + dm] / np.where(iu[0] == iu[1], 1, np.sqrt(2)); M[:, iu[0], iu[1]] = x; M[:, iu[1], iu[0]] = x; k = len(v); ju = np.triu_indices(k); R = v @ M @ v.T; A[a:a + 2000, q:q + dn] = R[:, ju[0], ju[1]] * np.where(ju[0] == ju[1], 1, np.sqrt(2)); p += dm; q += dn
        return A
def unabh(Aq, cq, tol=1e-8):
    """linear unabhaengige Gleichungen, Widerspruch wird gemeldet"""
    Q, R, p = qr(Aq.T, mode="economic", pivoting=True); d = np.abs(np.diag(R)); r = int((d > tol * d[0]).sum()); i = np.sort(p[:r]); x = np.linalg.lstsq(Aq[i], cq[i], rcond=None)[0]; return i, float(np.abs(Aq @ x - cq).max())
if __name__ == "__main__":
    m, gt, gs, rd, neup = [int(a) for a in sys.argv[1:6]]; r = Rel(m, gt, gs); lam = m * (m - 3) / 18; T = optimal(r); pruefe_opt(r, T); nk = erzwungen(r, T, lam); print("Zielwert", lam, "erzwungene Paare (Bahnen)", len(nk), flush=True); kb = kernbed(r, T); s = Flaeche(r, [b[1] for b in kb]); print("Bedingungen je Block", [len(b[0]) for b in kb], "Variablen", s.D, flush=True)
    kq = r.aus_schluessel(nk); Aq = s.zeilen(*kq); cq = r.cwert(*kq) - lam; iq, wid = unabh(Aq, cq); print("unabhaengige Gleichungen", len(iq), "Widerspruch", wid, flush=True); Aq, cq = Aq[iq], cq[iq]
    nr = len(r.reps); diag = np.unique(r.kanon(np.zeros(nr, np.int32), r.reps, r.reps)); diag = diag[~np.isin(diag, nk)]; K0 = np.zeros((r.nd, r.n2, r.n2)); q = r.suche(K0, K0, 0.0, -1.0); d = np.repeat(np.arange(r.nd), nr).astype(np.int32); k = np.unique(r.kanon(d, np.tile(r.reps, r.nd), q[6])); k = k[~np.isin(k, nk)]; rng = np.random.default_rng(0); keys = np.unique(np.concatenate([diag, rng.choice(k, min(len(k), neup), replace=False)])); t0 = time.time()
    for rr in range(rd):
        kk = r.aus_schluessel(keys); A = s.zeilen(*kk) if rr == 0 else A; c = r.cwert(*kk) - lam; t, Z, x, n_, y, du, stat, it = ipm_eq(s, A, c, np.ones(len(c)), Aq, cq, laut=len(sys.argv) > 7); K1, K2 = s.k12(Z); q = r.suche(K1, K2, lam, min(t, 0.0) + 1e-6 if t < 0 else 1e-6 + 0.5 * t, mx=5_000_000); mi, ar = q[5], q[6]
        # verletzte Paare ohne die erzwungenen
        kn = r.kanon(q[1], q[2], q[3]); w = ~np.isin(kn, nk) & (q[4] < t - 1e-5); kn, vv = kn[w], q[4][w]; o = np.argsort(vv); kn, vv = kn[o], vv[o]; _, i = np.unique(kn, return_index=True); i = np.sort(i); kn, vv = kn[i], vv[i]; f = ~np.isin(kn, keys); kn, vv = kn[f], vv[f]
        print(f"R {rr} Paare {len(c)} t {t:.6f} dual {du:.6f} {stat} {it} | Suche {q[0]} verletzt {len(kn)} kleinste {vv.min() if len(vv) else 0:.2e} | erzwungen max {np.abs(r.cwert(*kq)-lam-(lambda o: (lb.werte(len(o), *kq, np.ascontiguousarray(K1), np.ascontiguousarray(K2), o), o)[1])(np.empty(len(nk)))).max():.1e} aktiv {(x > 1e-7).sum()} Raenge {[int((np.linalg.eigvalsh(z) > 1e-4).sum()) if len(z) else 0 for z in Z]} spur {sum(np.trace(z) for z in Z):.1f} {time.time()-t0:.0f}s", flush=True)
        np.savez(sys.argv[6], keys=keys, x=x, t=t, Z=np.array(s.hoch(Z) + [None], dtype=object)[:-1])
        if len(kn) == 0: break
        # je Zeile hoechstens einige: gleichmaessig ueber f verteilen
        kn = kn[:neup]; weg = (n_ > 1.0) & (x < 1e-7) & ~np.isin(keys, diag); A = np.vstack([A[~weg], s.zeilen(*r.aus_schluessel(kn))]); keys = np.concatenate([keys[~weg], kn])
