"""Lokale Zertifikate fuer kurze Listen mit einer Wurzel x. T' hat n1 = n - 1 Elemente aus der Liste L, Summe w_s (s in T') <= theta, dazu Bedingungen "mindestens k_j Elemente in der Menge A_j".
Gesucht sind U (N x r), u0, Schnitte (a, k) mit Gewichten nu = p^2, kap = g^2 und Lam = mu^2 >= 0 mit
   C_st >= F_st + h_s + h_t fuer alle Paare (auch s = t),   F = U U' + Summe nu a a' + Summe_j (A_j Lam_j' + Lam_j A_j'),
   h_s = (beta + u0.u_s - 1/2 Summe nu (2k + 1) a(s) + 1/2 (F_ss ohne die Produkte) - C0_s - kap w_s + Summe_j (A_j(s) - k_j) Lam_j(s)) / (n1 - 1),
   beta = (1/2 |u0|^2 + 1/2 Summe nu k (k + 1) + v + kap theta) / n1.
Dann ist die Kreuzungszahl jeder solchen Liste mindestens v. Gesucht wird mit L-BFGS auf der Summe der Quadrate aller Verletzungen (lokp.cpp), mit Multiplikatoren je Paar.
Die Schnitte (z - k)(z - k - 1) >= 0 fuer z = Summe a(t) werden laufend aus den Momenten der Multiplikatoren erzeugt: zuerst aus Mengen {s: C(r, s) >= t} und ihren Summen, dann mit Gitterreduktion (lll.cpp)."""
import ctypes, os, time
import numpy as np
hier = os.path.dirname(os.path.abspath(__file__)); PD, PI, CD, CI, CL = ctypes.POINTER(ctypes.c_double), ctypes.POINTER(ctypes.c_int), ctypes.c_double, ctypes.c_int, ctypes.POINTER(ctypes.c_long)
lib = ctypes.CDLL(os.path.join(hier, "lokp.so")); lib.lokn.restype = CI; lib.lokn.argtypes = [CI, CI, CI, CI, CI, PD, PD, CD, PD, CD, CD, PD, PD, PD, PD, ctypes.c_long, PI, PI, PD, PD, PD, PD, PD, CI, CI, CI, CD, PD]
llib = ctypes.CDLL(os.path.join(hier, "lll.so")); llib.lll.argtypes = [CI, PD, CL, CD]
pd = lambda a: a.ctypes.data_as(PD); pi = lambda a: a.ctypes.data_as(PI); kont = lambda a: np.ascontiguousarray(a, np.float64)
def lll(G, delta=0.99):
    d = len(G); G = kont(G).copy(); T = np.zeros((d, d), np.int64); llib.lll(d, pd(G), T.ctypes.data_as(CL), delta); return T, G
def wert(q, l):
    """Wert von E[(z - k)(z - k - 1)] fuer das beste k, wenn E[z^2] = q und E[z] = l"""
    k = np.floor(l + 1e-9); return q - (2 * k + 1) * l + k * (k + 1), k
class Loeser:
    MENGEN = 40; SCHRITTE = 12; DMAX = 70; XMIN = 0.02; EPS = 2e-4
    def __init__(s, C, C0, w, theta, n, pr=(), r=8, seed=0, kap=1.0):
        """pr: Liste von (Anzeiger der Menge A, k): mindestens k Elemente in A"""
        s.C, s.C0, s.n, s.n1, s.N, s.r = C.astype(float), C0.astype(float), n, n - 1, len(C), r; s.w = w / theta if theta > 0 else w; s.WL = kont(s.w[:, None]); s.TH = np.array([1.0 if theta > 0 else 0.0]); g = np.random.default_rng(seed); s.U = g.normal(size=(s.N, r)) * 0.5
        s.u0 = np.zeros(r); s.g = np.array([float(kap)]); s.A = np.zeros((0, s.N)); s.k = np.zeros(0); s.p = np.zeros(0); s.PA = kont(np.stack([a for a, _ in pr], 1)) if len(pr) else np.zeros((s.N, 0)); s.Pk = np.array([k for _, k in pr], float); s.mu = np.full(s.PA.shape, 0.3)
    def teile(s, U, u0, g, p, v):
        nu = p * p; F = U @ U.T; d = 0.0; e = 0.0; kap = g * g
        if len(nu): F = F + (s.A.T * nu) @ s.A; d = (nu * (2 * s.k + 1)) @ s.A; e = float(nu @ (s.k * (s.k + 1)))
        be = (0.5 * float(u0 @ u0) + 0.5 * e + v + float(kap @ s.TH)) / s.n1; h = (be + U @ u0 - 0.5 * d + 0.5 * np.diag(F) - s.C0 - s.WL @ kap) / (s.n1 - 1); La = s.mu ** 2; h = h + (La * (s.PA - s.Pk)).sum(1) / (s.n1 - 1); P = s.PA @ La.T; F = F + P + P.T; return F, h, s.C - F - h[:, None] - h[None]
    # ---------- Schnitte ----------
    def basis(s, x, rmin=0.1):
        """Mengen {s: C(r, s) >= t} und einzelne Typen, fuer Typen r mit grossem Moment"""
        rr = np.argsort(-x)[:45]; rr = rr[x[rr] > rmin]; B = []; ges = set(); sup = x > 0.02
        for r in rr:
            for t in range(1, 10):
                a = s.C[r] >= t; a[r] = True; key = a[sup].tobytes()
                if key not in ges: ges.add(key); B.append(a.astype(float))
        for r in rr:
            a = np.zeros(s.N); a[r] = 1; key = (a[sup] > 0).tobytes()
            if key not in ges: ges.add(key); B.append(a)
        return np.array(B)
    def kand_summen(s, X, x, anz, tol=0.02):
        Q = X + np.diag(x); B = s.basis(x, 0.05); M = len(B); BQ = B @ Q; G = BQ @ B.T; l = B @ x; d = np.diag(G).copy(); v, k = wert(d, l); o = np.argsort(v)[:s.MENGEN]; start = [(float(v[i]), B[i]) for i in o]; iu = np.triu_indices(M, 1)
        for sg in (1, -1):
            w, _ = wert(d[iu[0]] + d[iu[1]] + 2 * sg * G[iu], l[iu[0]] + sg * l[iu[1]]); o = np.argpartition(w, min(s.MENGEN, len(w) - 1))[:s.MENGEN]; start += [(float(w[i]), B[iu[0][i]] + sg * B[iu[1][i]]) for i in o]
        start.sort(key=lambda z: z[0]); ges = set(); aus = []; sup = np.flatnonzero(x > 0.01); E = np.zeros((len(sup), s.N)); E[np.arange(len(sup)), sup] = 1; B2 = np.vstack([B, E]); BQ2 = np.vstack([BQ, Q[sup]]); d2 = np.concatenate([d, Q[sup, sup]]); l2 = np.concatenate([l, x[sup]])
        for w0, a in start[:s.MENGEN]:
            a = a.copy(); qa = float(a @ Q @ a); la = float(a @ x); cur = wert(qa, la)[0] + 2e-4 * np.abs(a).sum()
            for _ in range(s.SCHRITTE):
                g = BQ2 @ a; best = None
                for sg in (1, -1): w, _ = wert(qa + d2 + 2 * sg * g, la + sg * l2); i = int(np.argmin(w)); best = (float(w[i]), i, sg) if best is None or w[i] < best[0] else best
                neu = a + best[2] * B2[best[1]]; c = best[0] + 2e-4 * np.abs(neu).sum()
                if c > cur - 1e-3 or np.abs(neu).max() > 3: break
                a = neu; qa = float(a @ Q @ a); la = float(a @ x); cur = c
            if la < 0: a = -a; la = -la
            key = a.tobytes()
            if key in ges: continue
            ges.add(key); w, kk = wert(qa, la)
            if w < -tol: aus.append((float(w), a, float(kk)))
        aus.sort(key=lambda z: z[0]); return aus[:anz]
    def erweitern(s, a, S, Q, x):
        """Werte fuer Typen ausserhalb von S: kleinstes Ergebnis bei kleiner Masse, sonst wie der aehnlichste Typ"""
        v = np.zeros(s.N); v[S] = a; l = float(v @ x); k = np.floor(l + 1e-9); rest = np.ones(s.N, bool); rest[S] = False; q = Q @ v; hat = rest & (x > 1e-7); c = np.rint((k + 0.5 - q[hat] / x[hat]) * x[hat] / np.maximum(np.diag(Q)[hat], 1e-12)); v[hat] = np.clip(c, -3, 3); leer = np.flatnonzero(rest & ~hat)
        if len(leer): V = np.hstack([s.U, s.C[:, S] * 0.3]); bek = np.flatnonzero(~(rest & ~hat)); D = ((V[leer][:, None] - V[bek][None]) ** 2).sum(2) if len(leer) * len(bek) < 4e5 else None; v[leer] = v[bek[D.argmin(1)]] if D is not None else 0
        return v
    def kand(s, X, x, anz=12, tol=0.02):
        alt = s.kand_summen(X, x, anz, tol)
        if len(alt) >= 4 and alt[3][0] < -0.05: return alt
        Q = X + np.diag(x); S = np.argsort(-x)[:s.DMAX]; S = np.sort(S[x[S] > s.XMIN]); xs = x[S]; Qs = Q[np.ix_(S, S)]; K = Qs - np.outer(xs, xs); T, G = lll(K + s.EPS * np.eye(len(S))); T = T.astype(float); T = T[np.argsort(np.diag(G))]; d = len(S)
        q = np.einsum("ij,jk,ik->i", T, Qs, T); l = T @ xs; k = min(d, 45); TT = T[:k]; P = TT @ Qs @ TT.T; L = l[:k]; dd = np.diag(P); w, _ = wert(q, l); C = [(float(w[i]), T[i]) for i in np.argsort(w)[:15]]; iu = np.triu_indices(k, 1)
        for sg in (1, -1): w, _ = wert(dd[iu[0]] + dd[iu[1]] + 2 * sg * P[iu], L[iu[0]] + sg * L[iu[1]]); oo = np.argpartition(w, min(25, len(w) - 1))[:25]; C += [(float(w[i]), TT[iu[0][i]] + sg * TT[iu[1][i]]) for i in oo]
        C.sort(key=lambda z: z[0]); ges = set(); aus = []; QT = TT @ Qs
        for w0, a in C[:40]:
            a = a.copy(); qa = float(a @ Qs @ a); la = float(a @ xs); cur = float(wert(qa, la)[0])
            for _ in range(12):
                g = QT @ a; best = (1e9, 0, 1)
                for sg in (1, -1): w, _ = wert(qa + dd + 2 * sg * g, la + sg * L); i = int(np.argmin(w)); best = min(best, (float(w[i]), i, sg))
                if best[0] > cur - 1e-3: break
                a = a + best[2] * TT[best[1]]; qa = float(a @ Qs @ a); la = float(a @ xs); cur = best[0]
            if la < 0: a = -a
            if np.abs(a).max() > 6: continue
            key = a.tobytes()
            if key in ges: continue
            ges.add(key); v = s.erweitern(a, S, Q, x); w0, kk = wert(float(v @ Q @ v), float(v @ x))
            if w0 < -tol: aus.append((float(w0), v, float(kk)))
        aus.sort(key=lambda z: z[0]); return sorted(alt + aus, key=lambda z: z[0])[:anz]
    # ---------- Loesen ----------
    def puffer(s): s.At = kont(s.A.T) if len(s.p) else np.zeros((s.N, 0))
    def paare(s, S, rand, breit):
        """neue Liste: alle Paare mit Schlupf < breit, dazu solche mit Multiplikator"""
        M = S < breit; M[s.I, s.J] |= s.b > 0; i, j = np.nonzero(np.triu(M)); b = np.zeros((s.N, s.N)); b[s.I, s.J] = s.b; s.I, s.J = i.astype(np.int32), j.astype(np.int32); s.b = b[i, j]; s.c = s.C[i, j].copy(); s.Gk = np.zeros(len(i))
    def moment(s):
        """Momente aus den Multiplikatoren: X[s,t] = E[x_s x_t - delta x_s], x = E[x], normiert auf n1 Elemente"""
        X = np.zeros((s.N, s.N)); X[s.I, s.J] = s.Gk; X = X + X.T - np.diag(np.diag(X)); X *= s.n1 * (s.n1 - 1) / max(X.sum(), 1e-300); return X, X.sum(1) / (s.n1 - 1)
    def innen(s, v, rand, it, mm, gut):
        z = kont(np.concatenate([s.U.ravel(), s.u0, s.g, s.p, s.mu.ravel()])); aus = np.zeros(5); C0, k = kont(s.C0), kont(s.k); s.qs = np.zeros(s.N)
        n = lib.lokn(s.N, s.r, len(s.p), len(s.TH), s.PA.shape[1], pd(s.PA), pd(s.Pk), s.n1, pd(s.TH), v, rand, pd(C0), pd(s.WL), pd(s.At), pd(k), len(s.I), pi(s.I), pi(s.J), pd(s.c), pd(s.b), pd(s.Gk), pd(s.qs), pd(z), it, 30, mm, gut, pd(aus)); return z, (aus[1], aus[0], n, aus[4])
    def zustand(s): return {a: getattr(s, a).copy() for a in ("U", "u0", "g", "p", "mu", "A", "k", "I", "J", "b", "Gk", "qs")}
    def lade(s, z, g2=0.6):
        for a, b in z.items():
            if a != "mu": setattr(s, a, b.copy())
        q = z.get("mu", np.zeros((s.N, 0))); s.mu = np.hstack([q, np.full((s.N, s.PA.shape[1]), g2)])[:, :s.PA.shape[1]]; s.c = s.C[s.I, s.J].copy()
    def lauf(s, v, rand=2.5e-4, innen=100, zeit=60, maxcut=16, neu_=4, cutab=3, gut=1.2e-4, voll=2, breit=0.15, mm=4, null=(3, 10, 30), warm=False, gutmin=4.5e-5, dauer=60.0):
        t0 = time.time(); N, r = s.N, s.r; nl = len(s.TH); best = (-9.0, None); au = 0
        if not warm: s.I = np.zeros(0, np.int32); s.J = np.zeros(0, np.int32); s.b = np.zeros(0)
        s.puffer(); F, h, S = s.teile(s.U, s.u0, s.g, s.p, v)
        if warm: s.Gk = np.zeros(len(s.I))
        s.paare(S, rand, breit if warm else 9e9)
        def nimm(): s.mi, (s.U, s.u0, s.g, s.p, s.A, s.k, s.mu) = best; s.zeit = time.time() - t0
        while True:
            z, hi = s.innen(v, rand, innen, mm if au >= voll else 1, gut); s.U = z[:N * r].reshape(N, r).copy(); s.u0 = z[N * r:N * r + r].copy(); s.g = z[N * r + r:N * r + r + nl].copy(); s.p = z[N * r + r + nl:N * r + r + nl + len(s.p)].copy(); s.mu = z[len(z) - s.mu.size:].reshape(s.mu.shape).copy(); F, h, S = s.teile(s.U, s.u0, s.g, s.p, v); s.mi = float(S.min())
            if s.mi > best[0]: best = (s.mi, (s.U.copy(), s.u0.copy(), s.g.copy(), s.p.copy(), s.A.copy(), s.k.copy(), s.mu.copy()))
            t = time.time() - t0
            if best[0] > rand / 2 or best[0] > (gut if t < dauer else max(gutmin, gut * dauer / t)): nimm(); return True
            if t > zeit: s.letzt = s.zustand(); nimm(); return best[0] > gutmin * 0.9
            ab = float(s.qs.sum()) / s.n1 * s.TH - s.qs @ s.WL; s.g = np.where((s.g ** 2 < 0.03) & (ab < 0), 0.35, s.g)
            if au >= cutab:
                X, x = s.moment(); ak = s.p ** 2 > 1e-6 if len(s.p) > maxcut else np.ones(len(s.p), bool); s.A, s.k, s.p = s.A[ak], s.k[ak], s.p[ak]; neu = 0
                for w, a, k in (s.kand(X, x, 3 * neu_) if np.isfinite(x).all() and (x > 0.1).sum() > 3 else []):
                    if neu >= neu_: break
                    if len(s.A) and ((s.A == a).all(1) & (s.k == k)).any(): continue
                    if len(s.A) and ((s.A == a).mean(1) > 0.98).any() and neu: continue
                    s.A = np.vstack([s.A, a]); s.k = np.append(s.k, k); s.p = np.append(s.p, 0.2); neu += 1
                s.puffer()
            Sk = S[s.I, s.J]; s.b = np.maximum(rand + s.b - Sk, 0); s.paare(S, rand, breit if au >= voll else 9e9)
            if au in null: s.b[:] = 0
            au += 1
