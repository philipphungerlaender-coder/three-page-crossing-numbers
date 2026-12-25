"""K_{7,n}, Fall 2: Aufbau (Typen, Kostencode gepackt, Einseitenraum) und ADMM mit Spurstrafe. Benutzt zeile.so."""
from basis import *
import ctypes, scipy.linalg as sl, scipy.sparse as ss, time, os, sys
from scipy.sparse.linalg import eigsh
HIER = os.path.dirname(os.path.abspath(__file__)); lib = ctypes.CDLL(os.path.join(HIER, "zeile.so")); fp = np.ctypeslib.ndpointer
f32, f64, i32, u8 = fp(np.float32, flags="C"), fp(np.float64, flags="C"), fp(np.int32, flags="C"), fp(np.uint8, flags="C"); F_, I_ = ctypes.c_float, ctypes.c_int
lib.lauf.argtypes = [I_, I_, u8, f32, i32, i32, i32, f32, f32, f32, F_, f32, F_, I_, f64, f32, f64]; lam = LAM
class Fall:
    def __init__(s, ts="2:2001112", anz=10 ** 9, liste=None):
        s.t = t = nr(ts); ct = kosten([t], range(N))[0]; T2 = np.flatnonzero(2 * ct <= selbst + selbst[t]); s.BX = BX = bilder(t); I = np.flatnonzero(BX.any(0)); CI = kosten(T2, I); rr = np.array([CI @ b[I] / 982 - lam for b in BX])
        S_ = np.sort(np.array(liste)) if liste is not None else np.sort(T2[np.argsort(rr.min(0), kind="stable")[:anz]]); assert np.isin(I, S_).all(); s.S_ = S_; n = s.n = len(S_); k2 = np.searchsorted(T2, S_); s.rr = rr = rr[:, k2]; s.X = X = BX[:, S_] / 982; sb = selbst[S_]
        s.v = (ct[S_] - lam).astype(np.float64); s.vv = float(s.v @ s.v); s.vf = s.v.astype(np.float32); s.Kn = np.empty(n * (n + 1) // 2, np.uint8); s.anf = np.array([i * n - i * (i - 1) // 2 for i in range(n + 1)])
        nul = [(np.flatnonzero(X[j] > 0), None) for j in range(len(X))]; Z = kosten(S_, S_[np.flatnonzero(X.any(0))]); vtr = 2 * Z <= sb[:, None] + sb[np.flatnonzero(X.any(0))][None, :]; tr = np.flatnonzero(X.any(0)); s.tr = tr; s.null = []
        for j in range(len(X)): a = X[j] > 0; z = (np.abs(rr[j]) < 1e-5) & vtr[:, a[tr]].all(1); s.null.append((np.flatnonzero(a), np.flatnonzero(z)))
        for a in range(0, n, 512):
            b = min(n, a + 512); Zb = kosten(S_[a:b], S_[a:]); M = np.rint(Zb).astype(np.uint8) | ((2 * Zb > sb[a:b, None] + sb[None, a:]).astype(np.uint8) << 6)
            for i in range(a, b): s.Kn[s.anf[i]:s.anf[i + 1]] = M[i - a, i - a:]
        paare = set()
        for q1, q2 in s.null:
            for i in q1:
                for j in q2: paare.add((min(i, j), max(i, j)))
        s.paare = np.array(sorted(paare)); s.Kn[s.anf[s.paare[:, 0]] + s.paare[:, 1] - s.paare[:, 0]] |= 128
        sp = np.stack([gq[S_] * 128 + ((FF[S_] == p) << np.arange(7)).sum(1) + 896 * p for p in range(3)], 1); s.ben, sp = np.unique(sp, return_inverse=True); s.sp = sp = sp.reshape(n, 3).astype(np.int32); s.q = q = len(s.ben); s.s = [np.ascontiguousarray(sp[:, p]) for p in range(3)]
        s.Phi = ss.csr_matrix((np.ones(3 * n), (np.repeat(np.arange(n), 3), sp.reshape(-1))), (n, q)); s.G = G = np.asarray((s.Phi.T @ s.Phi).todense()); w, Q = np.linalg.eigh(G); g = w > 1e-9 * w.max(); K = Q[:, g] / np.sqrt(w[g]); H = K.T @ (s.Phi.T @ X.T); uu, sv, _ = np.linalg.svd(H, full_matrices=True); s.K = K @ uu[:, int((sv > 1e-9).sum()):]
        s.Pk = np.linalg.pinv(X); s.fr = float((s.Kn >> 6 & 1).mean()); print("n", n, "q", q, "Raum", s.K.shape[1], "Nullpaare", len(s.paare), "unvertraeglich", round(s.fr, 4), flush=True)
    def fest(s, u):
        for _ in range(2): u = u - s.Pk @ (s.X @ u); u = np.clip(u, -0.9, 1.5)
        return u
    def lauf(s, S, u, L, rand, tau, modus):
        ev = np.zeros(s.n); H = np.zeros((s.q, s.q), np.float32) if modus else np.zeros((1, 1), np.float32); kn = np.zeros(4); r = np.full(s.n, rand ** 0.5, np.float32) if np.isscalar(rand) else rand
        lib.lauf(s.n, s.q, s.Kn, L, *s.s, S, u.astype(np.float32), s.vf, lam, r, tau, modus, ev, H, kn); return ev, H, kn
def oben(op, d, Q0, cut, grad=10):
    """groesste Eigenpaare des Operators op (Block -> Block) oberhalb cut, Tschebyschow-Filter, warm gestartet mit Q0"""
    x = np.random.default_rng(1).standard_normal((d, 1)).astype(np.float32); x /= np.linalg.norm(x); al, be, xa, b = [], [], np.zeros_like(x), 0.0
    for _ in range(14):                                                                        # Lanczos fuer das untere Ende
        y = op(x) - np.float32(b) * xa; a = float((x * y).sum()); y -= np.float32(a) * x; al.append(a); b = float(np.linalg.norm(y)); be.append(b); xa, x = x, y / np.float32(max(b, 1e-20))
    lo = float(sl.eigh_tridiagonal(al, be[:-1], eigvals_only=True)[0]) - be[-1] * 0.5 - 1e-3; X = Q0; e, c = (cut - lo) / 2, (cut + lo) / 2; Y = (op(X) - np.float32(c) * X) * np.float32(1 / e)
    for i in range(2, grad + 1):
        Yn = (op(Y) - np.float32(c) * Y) * np.float32(2 / e) - X; X, Y = Y, Yn
        if i % 4 == 0: sc = np.float32(1) / np.maximum(np.abs(Y).max(0), 1e-20); X = X * sc; Y = Y * sc
    X, _ = sl.qr(Y, mode="economic", check_finite=False, overwrite_a=True); T = X.T @ op(X); w, Z = sl.eigh((T + T.T) / 2, check_finite=False); return w[::-1], X @ Z[:, ::-1]
class Zustand:
    """u, P = Phi K (Q diag(w) Q') K' Phi', L' gepackt"""
    def __init__(z, f, datei=None, K=None):
        z.f = f; z.K = (f.K if K is None else K).astype(np.float32); d = z.K.shape[1]; z.u = np.zeros(f.n); z.w = np.zeros(0, np.float32); z.Q = np.zeros((d, 0), np.float32); z.S = np.zeros((f.q, f.q), np.float32); z.L = np.zeros(f.n * (f.n + 1) // 2, np.float32); z.it = 0; z.zeit = np.zeros(4); z.Kr = None; z.B = None; z.rang = 0
        if datei: z.laden(datei)
    def laden(z, datei):
        a = np.load(datei); assert (a["S_"] == z.f.S_).all(); z.u, z.L = a["u"], a["L"]; z.K, z.Q, z.w = a["K"], a["Q"], a["w"]; z.setzeS()
    def setzeS(z): A = z.K @ (z.Q * np.sqrt(np.maximum(z.w, 0))); z.S = np.ascontiguousarray(A @ A.T) if A.shape[1] else np.zeros((z.f.q, z.f.q), np.float32)
    def schritt(z, mu, rand, tau=1.6, innen=1, takt=15, puffer=0.6):
        f = z.f; t0 = time.time()
        for _ in range(innen): ev, _, _ = f.lauf(z.S, z.u, z.L, rand, tau, 0); z.u = f.fest(z.u + ev / f.vv)
        ev, H, kn = f.lauf(z.S, z.u, z.L, rand, tau, 1); t1 = time.time(); z.zeit[0] += t1 - t0; M = H + H.T; d = z.K.shape[1]
        voll = z.it % takt == 0 or z.Kr is None
        if voll:                                                                               # voller Raum
            W = -(z.K.T @ M @ z.K); C = z.B if z.B is not None else None
            if z.w.size: QW = z.Q * z.w; W += QW @ z.Q.T
            w, Q = sl.eigh((W + W.T) / 2, driver="evd", check_finite=False, overwrite_a=True); w, Q = w[::-1], Q[:, ::-1]; k = int((w > mu).sum()); r = min(d, max(60, int(k * (1 + puffer)) + 40)); z.wall = w
            z.Qr = np.ascontiguousarray(Q[:, :r]); z.Kr = np.ascontiguousarray(z.K @ z.Qr); z.w = (w[:k] - mu).astype(np.float32); z.Q = z.Qr[:, :k]; z.q = np.eye(r, k, dtype=np.float32)
        else:                                                                                  # nur im Unterraum: Koordinaten bezueglich Qr
            W = -(z.Kr.T @ (M @ z.Kr)); qw = z.q * z.w; W += qw @ z.q.T; w, Q = sl.eigh((W + W.T) / 2, driver="evd", check_finite=False, overwrite_a=True); w, Q = w[::-1], Q[:, ::-1]; k = int((w > mu).sum())
            z.w = (w[:k] - mu).astype(np.float32); z.q = np.ascontiguousarray(Q[:, :k]); z.Q = z.Qr @ z.q
        A = z.Kr @ (z.q * np.sqrt(z.w)); z.S = np.ascontiguousarray(A @ A.T) if k else np.zeros_like(z.S); z.it += 1; z.zeit[2 if voll else 1] += time.time() - t1; z.kn = kn; z.rang = k; return kn
    def sichern(z, datei): np.savez(datei + ".tmp.npz", u=z.u, Kw=z.K @ (z.Q * np.sqrt(np.maximum(z.w, 0))), L=z.L, S_=z.f.S_, ben=z.f.ben, K=z.K, Q=z.Q, w=z.w); os.replace(datei + ".tmp.npz", datei)
    def zeile(z, t0): n = max(z.it, 1); return f"it {z.it} {time.time()-t0:.0f}s ({z.zeit[0]/n:.2f}+{z.zeit[1]/n:.2f}+{z.zeit[2]/n:.2f}) kl.N {z.kn[0]:.2e} Null {z.kn[1]:.1e} Rang {z.rang}/{z.Kr.shape[1]}/{z.K.shape[1]} Spur {float(z.w.sum()):.0f} Y {z.kn[2]/len(z.L):.4f} |Y| {z.kn[3]**.5:.2e} u [{z.u.min():.3f},{z.u.max():.3f}]"
