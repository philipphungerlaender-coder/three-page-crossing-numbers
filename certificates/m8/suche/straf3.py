"""Zertifikat fuer alle n zugleich, mehrere Stuetzstellen t_j = 1/(n_j - 1).  a(x,y) = C - L0 - P - mu Omega,  q_x = P(x,x) + mu Omega(x,x).
S_j(x,y) = a - ((q_x+q_y)/2 - LIN) t_j - w_j >= rand mit w_j = 2 E_j/(n_j (n_j - 1)), dazu t = 0, w = kappa. Dann gilt fuer jede Liste ohne gutes Tripel 2E >= w(t) n(n-1), t = 1/(n-1), w stueckweise linear.
Aufruf: straf3.py start.pkl "48:-0.7,24:-8,12:-12" kappa rand Kb ziel.pkl aeussere innere     Umgebung: MM, GRENZE, HOECHST"""
import pickle, sys, os, time, ctypes
from basis import *
NT = m * n3; GG_, FF_ = np.divmod(np.arange(NT), n3); BILDER = []
for p in range(6):
    for r in (0, 1):
        f = BILD[p]; f = REV[f] if r else f
        for t in range(m): BILDER.append((((-GG_ if r else GG_) + t) % m) * n3 + f[FF_])
BILDER = np.array(BILDER, np.int32); REPS = np.flatnonzero(kan == np.arange(n3)); NR = len(REPS); H = len(BILDER); BT = np.ascontiguousarray(BILDER.T); ORB = np.searchsorted(REPS, kan); YO = np.tile(ORB, m)
lp = ctypes.CDLL(os.path.join(os.path.dirname(os.path.abspath(__file__)), "paarp.so")); ptr = lambda a: a.ctypes.data_as(ctypes.c_void_p)
from straf_lb import lbfgs
class St:
    def __init__(s, st, kap, Kb):
        """st: Liste (n_j, E_j)"""
        s.st, s.kap, s.Kb = st, kap, Kb; s.t = np.array([0.0] + [1 / (n - 1) for n, _ in st]); s.w_ = np.array([kap] + [2 * E / (n * (n - 1)) for n, E in st]); al = np.arange(n3); s.C0 = np.empty((m, NR, n3), np.int8); s.Om = [np.zeros((m, NR, n3), np.int8) for _ in WL]; s.Od = [I[REPS] * 1.0 for I in IST]
        for d in range(m):
            for k, i in enumerate(REPS):
                s.C0[d, k] = kost(d, np.full(n3, i), al)
                for w, F, I in zip(s.Om, WL, IST):
                    if I[i]: w[d, k] = F(np.full(n3, d), np.full(n3, i), al)
        s.rx = REPS.astype(np.int32)
    def P_(s, U, x, y): o = np.empty(len(x)); lp.pwertd(ctypes.c_long(len(x)), ptr(x), ptr(y), H, ptr(BT), ctypes.c_long(NT), s.Kb, ptr(U), ptr(o)); return o
    def q(s, U, mu): return s.P_(U, s.rx, s.rx) + sum(a * o for a, o in zip(mu, s.Od))
    def g(s, z):
        """max_j ((z - LIN) t_j + w_j)"""
        return np.max([(z - LIN) * t + w for t, w in zip(s.t, s.w_)], 0)
    def bloecke(s, U, mu):
        """a - g je Abstand d: [NR, n3]"""
        Uf = U.astype(np.float32); X = Uf[BILDER[:, REPS]].transpose(1, 0, 2).reshape(NR, -1); qh = (s.q(U, mu) / 2).astype(np.float32); qy = qh[ORB]; Z = qh[:, None] + qy[None] - np.float32(LIN); G = np.full((NR, n3), -9, np.float32)
        for t, w in zip(s.t, s.w_): np.maximum(G, Z * np.float32(t) + np.float32(w), out=G)
        G += np.float32(L0); del Z
        for d in range(m):
            V = Uf[BILDER[:, d * n3:(d + 1) * n3]].transpose(1, 0, 2).reshape(n3, -1); S = s.C0[d].astype(np.float32); S -= X @ V.T; S -= G
            for a, w in zip(mu, s.Om): S -= np.float32(a) * w[d]
            yield d, S
    def lade(s, i, y): s.b = [np.zeros(len(i)) for _ in s.t]; s.i, s.y = i.astype(np.int32), y.astype(np.int32); s.x = REPS[i].astype(np.int32); s.oy = YO[y]; d, f = np.divmod(y, n3); s.c = s.C0[d, i, f].astype(np.float64) - L0; s.w = np.stack([w[d, i, f] for w in s.Om], 1).astype(np.float64)
    def f(s, U, mu, rand):
        P = s.P_(U, s.x, s.y); q = s.q(U, mu); z = (q[s.i] + q[s.oy]) / 2; a = s.c - s.w @ mu - P; f = 0.0; G = 0; Gq = 0; s.mi = 9.0; s.Sj = [None] * len(s.t)
        for j_, (t, w) in enumerate(zip(s.t, s.w_)): S = a - (z - LIN) * t - w; s.Sj[j_] = S; d = np.maximum(rand + s.b[j_] - S, 0); f += float(d @ d); G = G + 2 * d; Gq = Gq + d * t; s.mi = min(s.mi, float(S.min()))
        wo = np.bincount(s.i, Gq, NR) + np.bincount(s.oy, Gq, NR); gm = G @ s.w + np.array([float(wo @ o) for o in s.Od]); dU = np.empty_like(U)
        lp.pgradd(ctypes.c_long(len(s.x) + NR), ptr(np.concatenate([s.x, s.rx])), ptr(np.concatenate([s.y, s.rx])), ptr(np.concatenate([G, wo])), H, ptr(BT), ctypes.c_long(NT), s.Kb, ptr(U), ptr(dU)); return f, dU, gm
    def menge(s, U, mu, rand, grenze, hoechst):
        I, Y, V = [], [], []; mi = 9.0; vl = vr = 0; f0 = 0.0; s.mt = np.full(NR, 9.0)
        for d, S in s.bloecke(U, mu):
            mi = min(mi, float(S.min())); s.mt = np.minimum(s.mt, S.min(1)); vl += int((S < 0).sum()); vr += int((S < rand).sum()); a, b = np.nonzero(S < grenze); w = S[a, b]; f0 += float((np.maximum(rand - w, 0).astype(float) ** 2).sum())
            if len(w) > hoechst: o = np.argpartition(w, hoechst)[:hoechst]; a, b, w = a[o], b[o], w[o]
            I.append(a); Y.append(b + d * n3); V.append(w)
        I, Y, V = map(np.concatenate, (I, Y, V)); g = grenze
        if len(V) > hoechst: o = np.argpartition(V, hoechst)[:hoechst]; g = float(V[o].max()); I, Y = I[o], Y[o]
        return I, Y, g, mi, vl, vr, f0
def lauf(s, U, mu, rand, aussen, innen, datei=None, hoechst=400000, grenze=0.25, laut=True):
    t0 = time.time(); mu = np.array(mu, float); W = len(mu); n1 = s.st[0][0]; alm = bool(int(os.environ.get('ALM', 1))); eta = float(os.environ.get('ETA', 1.0)); off = [(np.zeros(0, np.int64), np.zeros(0)) for _ in s.t]
    for au in range(aussen):
        i, y, g, mi, vl, vr, f0 = s.menge(U, mu, rand, grenze, hoechst); s.lade(i, y); key = i.astype(np.int64) * NT + y
        if alm:
            s.f(U, mu, rand); neu = []
            for j_ in range(len(s.t)):
                bk, bv = off[j_]; p_ = np.searchsorted(bk, key); p_ = np.minimum(p_, len(bk) - 1) if len(bk) else p_ * 0; alt = np.where(bk[p_] == key, bv[p_], 0.0) if len(bk) else np.zeros(len(key)); b = np.maximum(alt + eta * (rand - s.Sj[j_]), 0) if au else alt; s.b[j_] = b; o = np.flatnonzero(b > 0); o = o[np.argsort(key[o])]; off[j_] = (key[o], b[o])
        if laut: print("%3d kleinster Schlupf %.5f (in E bei n1: %.2f) verletzt %d, unter Rand %d, Strafe %.3g, Menge %d (bis %.2f) mu %s |U| %.2f %.0f s" % (au, mi, mi * n1 * (n1 - 1) / 2, vl, vr, f0, len(i), g, np.round(mu, 4).tolist(), float(np.abs(U).max()), time.time() - t0), flush=True)
        if datei: pickle.dump(dict(U=U.astype(np.float64), mu=mu, st=s.st, kap=s.kap, n=n1, mi=mi, rand=rand, m=m), open(datei + ".tmp", "wb")); os.replace(datei + ".tmp", datei)
        if vr == 0: break
        def fun(z): u = np.ascontiguousarray(z[:-W].reshape(NT, s.Kb)); f, dU, dm = s.f(u, z[-W:], rand); return f, np.concatenate([dU.ravel(), dm])
        z, hi = lbfgs(fun, np.concatenate([U.ravel(), mu]), innen); U = np.ascontiguousarray(z[:-W].reshape(NT, s.Kb)); mu = np.maximum(z[-W:], 0)
        if laut: print("      innen %d Schritte, Strafe %.3g -> %.3g" % (len(hi) - 1, hi[0], hi[-1]), flush=True)
    return U, mu
if __name__ == "__main__":
    start, st, kap, rand, Kb, ziel, au, inn = sys.argv[1], [tuple(float(x) for x in q.split(":")) for q in sys.argv[2].split(",")], float(sys.argv[3]), float(sys.argv[4]), int(sys.argv[5]), sys.argv[6], int(sys.argv[7]), int(sys.argv[8]); e = pickle.load(open(start, "rb")); s = St(st, kap, Kb); X = e["U"]
    X = np.ascontiguousarray(np.hstack([X, np.random.default_rng(0).normal(size=(NT, Kb - X.shape[1])) * 1e-2]) if X.shape[1] < Kb else X).astype(np.float64)
    lauf(s, X, e["mu"], rand, au, inn, datei=ziel, hoechst=int(os.environ.get("HOECHST", 400000)), grenze=float(os.environ.get("GRENZE", 0.25)))
