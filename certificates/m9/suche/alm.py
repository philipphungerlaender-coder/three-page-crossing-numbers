"""Groesstes lam der vollen Relaxation: erweiterte Lagrange-Funktion fuer P = Summe von Quadraten weniger Funktionen (Z_b = Y_b Y_b'), Newton-Schritte mit CG.
Alle Paare werden bei jedem Schritt geprueft (sep.so), Multiplikatoren auf einer Liste von Paaren.
Aufruf: m datei sekunden schaetz [start.npz]   Umgebung: RHO, RANG0"""
from maxlam import *
class Alm(Max):
    def __init__(s, m, schaetz, gt=None, gs=None):
        super().__init__(m, schaetz, gt, gs); s.metrik(); s.K = [u.copy() for u in s.U]; s.W = [s.funk(b, k) for b, k in enumerate(s.K)]; s.setz(); s.nb = [u.shape[1] for u in s.U]; s.th = [2 * np.pi * j / m for _, j, _ in s.kopf]; s.co = [np.cos(t * np.arange(s.nd)) for t in s.th]; s.si = [np.sin(t * np.arange(s.nd)) for t in s.th]
    def eo(s, Y): return [(E @ y, O @ y) for E, O, y in zip(s.E, s.O, Y)]
    def tab(s, eo, deo=None):
        """K1, K2 (nd x n2 x n2) aus Funktionstafeln; mit deo die Ableitung"""
        A = np.zeros((s.nd, s.n2, s.n2)); B = np.zeros_like(A)
        for tl, T in (("t", A), ("s", B)):
            bs = [b for b in range(len(s.kopf)) if s.kopf[b][0] == tl and eo[b][0].shape[1]]
            for d in range(s.nd):
                L, R = [], []
                for b in bs:
                    c, si = s.co[b][d], s.si[b][d]; e, o = eo[b]
                    if deo is None: L += [e, o]; R += [c * e - si * o, c * o + si * e]
                    else: de, do = deo[b]; L += [de, do, e, o]; R += [c * e - si * o, c * o + si * e, c * de - si * do, c * do + si * de]
                if L: T[d] = np.hstack(L) @ np.hstack(R).T
        return A + 2 / 3 * B, A - B / 3
    def wert(s, k, K): o = np.empty(len(k[0])); lb.werte(len(o), *k, K[0], K[1], o); return o
    def adjY(s, k, v, eo):
        """M(v) Y je Block (Gradient von sum v P ist 2 M Y), M in der weissen Basis"""
        G1 = np.zeros((s.nd, s.n2, s.n2)); G2 = np.zeros_like(G1); lb.adj(len(v), s.nd, *k, np.ascontiguousarray(v), G1, G2); GA, GB = G1 + G2, (2 * G1 - G2) / 3; aus = []; s.GAB = (GA, GB)
        return s.MY(GA, GB, eo)
    def MY(s, GA, GB, eo):
        aus = []
        for b, (tl, j, a) in enumerate(s.kopf):
            G = GA if tl == "t" else GB; Xc = np.tensordot(s.co[b], G, 1); Xs = np.tensordot(s.si[b], G, 1); e, o = eo[b]; E, O = s.E[b], s.O[b]; Xc = Xc + Xc.T; aus.append(0.5 * (E.T @ (Xc @ e - Xs @ o + Xs.T @ o) + O.T @ (Xc @ o + Xs @ e - Xs.T @ e)))
        return aus
    def Mvoll(s, GA, GB): return s.MY(GA, GB, [(E, O) for E, O in zip(s.E, s.O)])
def lauf(s, datei, sek, start=None, rho=20.0, r0=4, tolv=2e-4):
    r = s.r; t0 = time.time(); rng = np.random.default_rng(0); nr = len(r.reps)
    if start:
        z = np.load(start, allow_pickle=True)
        if "Y" in z: Y = [np.array(y, float) for y in z["Y"]]; lam = float(z["lam"]); keys = z["keys"]; y_ = z["y"]
        else:
            Y = []; lam = float(z["t"]); K = [np.array(a, float) for a in z["K"]]; Z = [np.array(a, float) for a in z["Z"]]
            for b in range(len(s.kopf)): e, Q = np.linalg.eigh(Z[b]); g = e > 1e-5; Y.append(s.U[b].T @ (s.Gm[b] @ (K[b] @ (Q[:, g] * np.sqrt(e[g])))))
            keys = z["keys"]; y_ = np.maximum(z["x"], 0); y_ /= y_.sum()
    else: Y = [rng.normal(size=(n, r0)) * 0.05 for n in s.nb]; lam = 0.0; keys = s.diag.copy(); y_ = np.full(len(keys), 1.0 / len(keys))
    k = r.aus_schluessel(keys); c = r.cwert(*k).astype(float); rho_ = rho; auss = 0
    def scan(K, lam, schw):
        q = r.suche(K[0], K[1], lam, schw, mx=3_000_000)
        if q[0] >= 3_000_000: mi, ar = q[5], q[6]; z = np.flatnonzero(mi < schw); return np.unique(r.kanon((z // nr).astype(np.int32), r.reps[z % nr], ar[z])), float(mi.min())
        return np.unique(r.kanon(q[1], q[2], q[3])), float(q[5].min())
    while time.time() - t0 < sek:
        # innere Minimierung
        for inn in range(40):
            eo = s.eo(Y); K = s.tab(eo); neu, mi = scan(K, lam, 0.0); neu = np.setdiff1d(neu, keys)
            if len(neu): keys = np.concatenate([keys, neu]); y_ = np.concatenate([y_, np.zeros(len(neu))]); k = r.aus_schluessel(keys); c = r.cwert(*k).astype(float)
            re = c - s.wert(k, K); v = np.maximum(0, y_ + rho_ * (lam - re)); f = -lam + ((v ** 2 - y_ ** 2) / (2 * rho_)).sum(); g = [2 * a for a in s.adjY(k, v, eo)]; GAB = s.GAB; gl = v.sum() - 1; gn = np.sqrt(sum((a * a).sum() for a in g) + gl * gl)
            if gn < tolv: break
            akt = v > 0; ka = tuple(a[akt] for a in k); sh = max(1e-6, min(1e-2, gn * 0.1))
            def H(D, dl):
                de = s.eo(D); dK = s.tab(eo, de); dp = s.wert(ka, dK) + dl; h1 = s.adjY(ka, rho_ * dp, eo); h2 = s.MY(*GAB, de); return [2 * a + 2 * b + sh * d for a, b, d in zip(h1, h2, D)], rho_ * dp.sum() + sh * dl
            ip = lambda A, a, B, b: sum((x * y).sum() for x, y in zip(A, B)) + a * b
            D = [np.zeros_like(y) for y in Y]; dl = 0.0; R = [-a for a in g]; rl = -gl; P = [a.copy() for a in R]; pl = rl; rr = ip(R, rl, R, rl); rr0 = rr; ncg = 0; eta = min(0.3, gn ** 0.5) ** 2
            for ncg in range(1, 201):
                Hp, hl = H(P, pl); q = ip(P, pl, Hp, hl)
                if q <= 1e-12 * ip(P, pl, P, pl):
                    if ncg == 1: D, dl = P, pl
                    break
                al = rr / q; D = [a + al * b for a, b in zip(D, P)]; dl += al * pl; R = [a - al * b for a, b in zip(R, Hp)]; rl -= al * hl; rn = ip(R, rl, R, rl)
                if rn < eta * rr0: break
                P = [a + rn / rr * b for a, b in zip(R, P)]; pl = rl + rn / rr * pl; rr = rn
            sl = ip(g, gl, D, dl)
            if sl >= 0: D = [-a for a in g]; dl = -gl; sl = -gn * gn
            # Schrittweite: f laengs der Geraden (P ist quadratisch in der Schrittweite)
            de = s.eo(D); K1 = s.tab(eo, de); K2 = s.tab(de); a1 = s.wert(k, K1); a2 = s.wert(k, K2); st = 1.0
            for _ in range(30):
                vn = np.maximum(0, y_ + rho_ * (lam + st * dl - re + st * a1 + st * st * a2)); fn = -(lam + st * dl) + ((vn ** 2 - y_ ** 2) / (2 * rho_)).sum()
                if fn <= f + 1e-4 * st * sl: break
                st *= 0.5
            Y = [a + st * b for a, b in zip(Y, D)]; lam += st * dl
            if os.environ.get("LAUT"): print(f"    {inn} f {f:.6f} lam {lam:.6f} |g| {gn:.1e} akt {akt.sum()} cg {ncg} st {st:.2g} neu {len(neu)}", flush=True)
        # Multiplikatoren
        viol = float(np.maximum(0, lam - re).max()); dy = np.abs(v - y_).sum(); y_ = v; auss += 1
        M = s.Mvoll(*GAB); ew = []; 
        for b in range(len(M)):
            m_ = (M[b] + M[b].T) / 2; e, Q = np.linalg.eigh(m_); ew.append(e[0])
            # Rang kuerzen und Richtungen mit negativem Eigenwert anhaengen
            u, sv, _ = np.linalg.svd(Y[b], full_matrices=False); g_ = sv > 1e-3; Yb = u[:, g_] * sv[g_]; nn = int((e < -1e-3).sum()); nn = min(nn, 3)
            if nn: Yb = np.hstack([Yb, 0.03 * Q[:, :nn]])
            Y[b] = Yb
        # sichere Schranken: unten lam - groesste Verletzung (alle Paare), oben <C,X> nach Korrektur mit der Diagonale
        weg = (y_ <= 0) & (re - lam > 0.5) & ~np.isin(keys, s.diag); keys = keys[~weg]; y_ = y_[~weg]; k = r.aus_schluessel(keys); c = r.cwert(*k).astype(float); oben = float(c @ y_)
        print(f"A {auss} rho {rho_:.0f} lam {lam:.6f} unten {lam + min(mi, 0):.6f} <C,X> {oben:.6f} | Verl {viol:.1e} alle {mi:.1e} dy {dy:.1e} kl.EW {min(ew):.1e} | Paare {len(keys)} aktiv {int((y_ > 1e-7).sum())} Raenge {[a.shape[1] for a in Y]} inn {inn} |g| {gn:.1e} {time.time() - t0:.0f}s", flush=True)
        leer = lambda L: np.array(L + [None], dtype=object)[:-1]; np.savez(datei + ".tmp.npz", Y=leer(Y), lam=lam, keys=keys, y=y_, m=s.m, U=leer(s.U)); os.replace(datei + ".tmp.npz", datei)
        if viol > 0.3 * getattr(s, "vv", 1e9): rho_ = min(rho_ * 2, 1e5)
        s.vv = viol
        if viol < 1e-5 and min(ew) > -1e-4 and dy < 1e-3: print("fertig"); break
if __name__ == "__main__":
    m = int(sys.argv[1]); s = Alm(m, float(sys.argv[4])); lauf(s, sys.argv[2], float(sys.argv[3]), sys.argv[5] if len(sys.argv) > 5 else None, rho=float(os.environ.get("RHO", 20)), r0=int(os.environ.get("RANG0", 4)))
