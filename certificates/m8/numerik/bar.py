"""Groesstes lam der vollen Relaxation: Logarithmus-Barriere fuer P = Summe von Quadraten weniger Funktionen (Z_b = Y_b Y_b', weisse Basis aus alm.py), Newton mit vorkonditioniertem CG.
Jeder Punkt ist fuer ALLE Paare streng zulaessig (sep.so), lam ist also immer eine numerisch gueltige untere Schranke. Obere Schranke aus den dualen Gewichten x = mu/s.
Aufruf: m datei sekunden schaetz start.npz [mu0]   Umgebung: MAXP (Paare in der Liste), RMAX (Rang je Block), MUEND"""
from alm import *
def ladeY(s, z):
    if "Y" in z: return [np.array(y, float) for y in z["Y"]], float(z["lam"])
    Y = []; K = [np.array(a, float) for a in z["K"]]; Z = [np.array(a, float) for a in z["Z"]]
    for b in range(len(s.kopf)):
        if len(Z[b]) == 0: Y.append(np.zeros((s.nb[b], 0))); continue
        e, Q = np.linalg.eigh(Z[b]); g = e > 1e-6; Y.append(np.linalg.lstsq(s.U[b], K[b] @ (Q[:, g] * np.sqrt(e[g])), rcond=None)[0])
    return Y, float(z["t"])
def barriere(s, datei, sek, Y, lam, mu, rmax=30, maxp=60000, muend=1e-8, laut=True, ziel=None):
    r = s.r; t0 = time.time(); rng = np.random.default_rng(0); nr = len(r.reps)
    def scan(K, lam, schw):
        q = r.suche(K[0], K[1], lam, schw, mx=4_000_000, reps=s.reps_)
        if q[0] >= 4_000_000: return None, float(q[5].min())
        k = r.kanon(q[1], q[2], q[3]); 
        if s.aus.any(): k = k[~(s.aus[(k // s.n3) % s.n3] | s.aus[k % s.n3])]
        k, i = np.unique(k, return_index=True); return k, float(q[5].min())
    s.reps_ = r.reps[~s.aus[r.reps]]
    Y = [np.hstack([y, 0.01 * rng.normal(size=(n, max(0, 3 - y.shape[1])))]) for y, n in zip(Y, s.nb)]; eo = s.eo(Y); K = s.tab(eo); _, mi = scan(K, lam, -1e9); lam = lam + mi - 1e-3; delta = 0.2; keys = s.diag.copy(); st_n = 0; best = None; ob = 1e9; schr = 0
    while time.time() - t0 < sek and mu > muend:
        for inn in range(12):
            eo = s.eo(Y); K = s.tab(eo); neu, mi = scan(K, lam, delta)
            while neu is None or len(neu) > maxp: delta *= 0.7; neu, mi = scan(K, lam, delta)
            keys = np.union1d(neu, s.diag); k = r.aus_schluessel(keys); c = r.cwert(*k).astype(float); sl = c - s.wert(k, K) - lam; assert sl.min() > 0, sl.min(); x = mu / sl; f = -lam - mu * np.log(sl).sum(); MY = s.adjY(k, x, eo); GAB = s.GAB; g = [2 * a for a in MY]; gl = x.sum() - 1
            # Vorkonditionierer: 2 (M(x) + sigma)
            if inn == 0 or schr % 3 == 0:
                M = s.Mvoll(*GAB); EQ = [np.linalg.eigh((a + a.T) / 2) for a in M]
            sig = max(1e-4, 3 * mu ** 0.5 * 0.1); pre = lambda R: [Q @ ((Q.T @ a) / (2 * (np.maximum(e, 0) + sig))[:, None]) for (e, Q), a in zip(EQ, R)]; w = x * x / mu; sl_ = max(1e-3, w.sum())
            ip = lambda A, a, B, b: sum((p * q).sum() for p, q in zip(A, B)) + a * b
            z = pre(g); gn = np.sqrt(max(0, ip(g, gl, z, gl / sl_)))
            if gn < 0.1 * np.sqrt(mu) * 3: break
            sh = 1e-7
            def H(D, dl):
                de = s.eo(D); dp = s.wert(k, s.tab(eo, de)) + dl; h1 = s.adjY(k, w * dp, eo); h2 = s.MY(*GAB, de); return [2 * a + 2 * b + sh * d for a, b, d in zip(h1, h2, D)], (w * dp).sum()
            D = [np.zeros_like(y) for y in Y]; dl = 0.0; R = [-a for a in g]; rl = -gl; Zr = pre(R); zl = rl / sl_; P = [a.copy() for a in Zr]; pl = zl; rz = ip(R, rl, Zr, zl); rz0 = rz
            for ncg in range(1, 151):
                Hp, hl = H(P, pl); q = ip(P, pl, Hp, hl)
                if q <= 1e-10 * ip(P, pl, P, pl):
                    if ncg == 1: D, dl = P, pl
                    break
                al = rz / q; D = [a + al * b for a, b in zip(D, P)]; dl += al * pl; R = [a - al * b for a, b in zip(R, Hp)]; rl -= al * hl; Zr = pre(R); zl = rl / sl_; rn = ip(R, rl, Zr, zl)
                if rn < 0.01 * rz0: break
                P = [a + rn / rz * b for a, b in zip(Zr, P)]; pl = zl + rn / rz * pl; rz = rn
            slp = ip(g, gl, D, dl)
            if slp >= 0: D = [-a for a in pre(g)]; dl = -gl / sl_; slp = ip(g, gl, D, dl)
            de = s.eo(D); a1 = s.wert(k, s.tab(eo, de)) + dl; a2 = s.wert(k, s.tab(de)); st = 1.0
            # Rand: sl - st a1 - st^2 a2 > 0
            for _ in range(60):
                sn = sl - st * a1 - st * st * a2
                if sn.min() > 0.02 * sl[np.argmin(sn)] and (sn > 0).all():
                    fn = -(lam + st * dl) - mu * np.log(sn).sum()
                    if fn <= f + 1e-4 * st * slp + 1e-13:
                        Yn = [a + st * b for a, b in zip(Y, D)]; Kn = s.tab(s.eo(Yn)); _, mi = scan(Kn, lam + st * dl, -1.0) if False else (None, float(r.suche(Kn[0], Kn[1], lam + st * dl, -1e9, mx=10, reps=s.reps_)[5].min()) if not s.aus.any() else scan(Kn, lam + st * dl, 0.0)[1])
                        if mi > 1e-7: break
                st *= 0.6
            else: st = 0.0
            if st == 0.0: break
            Y = Yn; lam += st * dl; schr += 1
            if os.environ.get("LAUT"): print(f"     {inn} lam {lam:.6f} gn {gn:.1e} cg {ncg} st {st:.2g} Paare {len(k[0])} delta {delta:.2g} Verl.Liste {time.time()-t0:.0f}s", flush=True)
        # duale Schranke: x auf Summe 1, Gram-Matrix durch Diagonalpaare auffuellen
        xs = x / x.sum(); M = s.Mvoll(*[a / x.sum() for a in GAB]); EQ = [np.linalg.eigh((a + a.T) / 2) for a in M]; mn = min(e[0] for e, _ in EQ)
        if not hasattr(s, "D0"): kd = r.aus_schluessel(s.diag); xd = np.full(len(s.diag), 1.0 / len(s.diag)); s.adjY(kd, xd, eo); s.MD = [(a + a.T) / 2 for a in s.Mvoll(*s.GAB)]; s.cD = float(r.cwert(*kd).astype(float) @ xd); s.D0 = min(np.linalg.eigvalsh(a)[0] for a in s.MD)
        lo, hi = 0.0, 1e3
        for _ in range(40):
            ka = (lo + hi) / 2; ok = all(np.linalg.eigvalsh((a + a.T) / 2 + ka * d)[0] >= 0 for a, d in zip(M, s.MD)) if ka * s.D0 < -mn else True
            if ok: hi = ka
            else: lo = ka
            if hi - lo < 1e-3 * hi: break
        oben = (float(c @ xs) + hi * s.cD) / (1 + hi); ob = min(ob, oben)
        # Raenge
        for b in range(len(Y)):
            u, sv, _ = np.linalg.svd(Y[b], full_matrices=False); g_ = sv > 1e-4; Yb = u[:, g_] * sv[g_]; e, Q = EQ[b]; nn = min(2, int((e < -1e-9).sum()), rmax - Yb.shape[1]); 
            if nn > 0: Yb = np.hstack([Yb, 0.3 * np.sqrt(mu) * Q[:, :nn] * rng.choice([-1, 1], nn)])
            Y[b] = Yb
        eo = s.eo(Y); K = s.tab(eo); mi = float(r.suche(K[0], K[1], lam, -1e9, mx=10, reps=s.reps_)[5].min()) if not s.aus.any() else scan(K, lam, 0.0)[1]
        if mi < 1e-7: lam += mi - 0.1 * mu ** 0.5
        if laut: print(f"mu {mu:.1e} lam {lam:.6f} <C,X> {float(c @ xs):.6f} oben {oben:.6f} (beste {ob:.6f}) | kl.EW {mn:.1e} | Paare {len(k[0])} delta {delta:.2g} x>1e-5: {int((xs > 1e-5).sum())} Raenge {[a.shape[1] for a in Y]} inn {inn} gn {gn:.1e} cg {ncg} {time.time() - t0:.0f}s", flush=True)
        leer = lambda L: np.array(L + [None], dtype=object)[:-1]; np.savez(datei + ".tmp.npz", Y=leer(Y), lam=lam, keys=keys, x=xs, m=s.m, U=leer(s.U), mu=mu, oben=ob); os.replace(datei + ".tmp.npz", datei)
        if ziel is not None and lam > ziel: break
        mu *= float(os.environ.get("FAK", 0.5)); delta = min(0.5, delta * 1.1)
    return Y, lam, ob
if __name__ == "__main__":
    m = int(sys.argv[1]); s = Alm(m, float(sys.argv[4])); z = np.load(sys.argv[5], allow_pickle=True); Y, lam = ladeY(s, z); mu = float(sys.argv[6]) if len(sys.argv) > 6 else 1e-3; barriere(s, sys.argv[2], float(sys.argv[3]), Y, lam, mu, rmax=int(os.environ.get("RMAX", 30)), maxp=int(os.environ.get("MAXP", 60000)), muend=float(os.environ.get("MUEND", 1e-8)))
