"""gruppe.py start.pkl "n:E,n:E,..." ziel.pkl: ein Zertifikat auf allen Typen fuer mehrere Laengen; danach werden die Schlupfwerte der Paare unter der Listengrenze angehoben, damit die Listen der Wurzeln kurz werden"""
import os, sys, pickle, time
hier = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, os.path.join(hier, "..", "listen"))
from zert import *
VV = {4: 4, 5: 11, 6: 20, 7: 32, 8: 46, 9: 62, 10: 80, 11: 101, 12: 124, 13: 150, 14: 178, 15: 209}
_d = {16: 5, 17: 5, 18: 2, 19: 3, 20: 3, 21: 2, 22: 4, 23: 4}
VV.update({n: 7 * ((n - 1) * (n - 2) // 6) - _d.get(n, (1, 3, 2)[n % 3]) for n in range(16, 47)})
EB = lambda n: VV[n] - 1 - 7 / 6 * n * (n - 3)
class G(Zert):
    lam = 0.0; soft = None
    def f(s, U, mu, rand):
        q = s.q(U, mu); z = (q[s.i] + q[s.oy]) / 2; a = s.c - s.w * mu - s.P(U, s.x, s.y); f = 0.0; G = 0; Gq = 0; s.Sj = []
        for j, (b, t, w) in enumerate(zip(s.b, s.t, s.w_)):
            S = a - (z - 14 / 3) * t - w; s.Sj.append(S); d = np.maximum(rand + b - S, 0); f += float(d @ d); g = 2 * d
            if s.lam: e = np.maximum(s.soft[j] - S, 0); f += s.lam * float(e @ e); g = g + 2 * s.lam * e
            G = G + g; Gq = Gq + g * (t / 2)
        wo = np.bincount(s.i, Gq, NR) + np.bincount(s.oy, Gq, NR); dU = np.empty_like(U); s.G = G; lib.pgradd(lang(len(s.x) + NR), ptr(np.concatenate([s.x, s.rx])), ptr(np.concatenate([s.y, s.rx])), ptr(np.concatenate([G, wo])), H, ptr(BT), lang(NT), s.Kb, ptr(U), ptr(dU)); return f, dU, float(G @ s.w) + float(wo @ s.Od)
    def summeN(s, U, mu):
        """Summe der Listenlaengen je n"""
        R = REPS; X = U[BILDER[:, R]].transpose(1, 0, 2).reshape(NR, -1); q = s.q(U, mu); aus = []; al = np.arange(n3); cnt = np.zeros((len(s.t), NR), int); mi = np.full((len(s.t), NR), 9.0)
        for d in range(m):
            B = s.C0[d] - X @ U[BILDER[:, d * n3 + al]].transpose(1, 0, 2).reshape(n3, -1).T - 7 / 3 - mu * s.Om[d]
            for j, (n, E, _) in enumerate(s.st): S = B - ((q[:, None] + q[ORB][None]) / 2 - 14 / 3) * s.t[j] - s.w_[j]; th = 2 * (EB(n) - E) / n; cnt[j] += (S <= th).sum(1); mi[j] = np.minimum(mi[j], S.min(1))
        for j, (n, E, _) in enumerate(s.st): th = 2 * (EB(n) - E) / n; ok = mi[j] * (n - 1) <= th; aus.append((n, int(ok.sum()), int(cnt[j][ok].sum()), int(cnt[j][ok].max()), round(float(mi[j].min()), 5)))
        return aus
    def weich(s, U, mu, rand, au, inn, lam, grenze, hoechst, ziel, t0):
        s.soft = [2 * (EB(n) - E) / n for n, E, _ in s.st]; s.lam = lam; off = [(np.zeros(0, np.int64), np.zeros(0)) for _ in s.t]
        for k in range(au):
            i, y, mi, vl, vr = s.menge(U, mu, rand, grenze, hoechst); s.lade(i, y); key = i.astype(np.int64) * NT + y; s.f(U, mu, rand)
            for j in range(len(s.t)):
                bk, bv = off[j]; p = np.minimum(np.searchsorted(bk, key), max(len(bk) - 1, 0)); alt = np.where(bk[p] == key, bv[p], 0.0) if len(bk) else np.zeros(len(key)); b = np.maximum(alt + rand - s.Sj[j], 0) if k else alt; s.b[j] = b; o = np.flatnonzero(b > 0); o = o[np.argsort(key[o])]; off[j] = (key[o], b[o])
            print("  weich %d kleinster Schlupf %.5f verletzt %d Menge %d mu %.4f, %.0f s" % (k, mi, vl, len(i), mu, time.time() - t0), s.summeN(U, mu), flush=True)
            pickle.dump(dict(U=U, mu=mu, st=s.st, mi=mi, D=sorted(s.D), A0=sorted(s.A0)), open(ziel + ".w%d" % k, "wb"))
            def fun(z): f, dU, dm = s.f(np.ascontiguousarray(z[:-1].reshape(NT, s.Kb)), z[-1], rand); return f, np.append(dU.ravel(), dm)
            z, _ = lbfgs(fun, np.append(U.ravel(), mu), inn); U = np.ascontiguousarray(z[:-1].reshape(NT, s.Kb)); mu = max(z[-1], 0)
        return U, mu
if __name__ == "__main__":
    e = pickle.load(open(sys.argv[1], "rb")); st = [(int(a), float(b), float(b)) for a, b in (z.split(":") for z in sys.argv[2].split(","))]; al = folgen("alle"); U = np.ascontiguousarray(e["U"]).astype(np.float64); Kb = int(os.environ.get("KB", U.shape[1]))
    if Kb < U.shape[1]: w_, Q_ = np.linalg.eigh(U.T @ U); print("Anteile", np.round(w_[::-1] / w_.sum(), 4)); U = np.ascontiguousarray(U @ Q_[:, ::-1][:, :Kb])
    s = G(st, Kb, al, al); mu = float(np.ravel(e["mu"])[0]); t0 = time.time(); E_ = os.environ.get
    U, mu, mi = s.lauf(U, mu, 2e-4, int(E_("AU", 25)), int(E_("IN", 80)), sys.argv[3], grenze=0.12, hoechst=300000)
    print("hart fertig", mi, s.summeN(U, mu), "%.0f s" % (time.time() - t0), flush=True)
    if int(E_("WAU", 5)): s.weich(U, mu, 4e-4, int(E_("WAU", 5)), int(E_("WIN", 60)), float(E_("LAM", 0.01)), float(E_("WG", 0.45)), 900000, sys.argv[3], t0)
