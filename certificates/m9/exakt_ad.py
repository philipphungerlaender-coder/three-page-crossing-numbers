"""Wie exakt.py, aber mit nachgeladenen Funktionen: jeder Block hat eine kleine Basis W (Funktionen auf Teilmengen), die auf den optimalen Verteilungen verschwinden.
Neue Funktionen: Eigenvektoren zu negativen Eigenwerten der Gram-Matrix der dualen Loesung im vollen Raum.
Aufruf: m gradT0 gradS0 runden neue_Paare neue_Funktionen datei [start]   (Umgebung: GT, GS = groesster Grad der nachgeladenen Funktionen)"""
from exakt import *
from fractions import Fraction as Fr_
class ExAd:
    def __init__(s, m, gt=None, gs=None, laut=True):
        s.r = r = Rel(m, gt, gs, laut=laut); s.m, s.nd, s.n2, s.n3 = m, r.nd, r.n2, r.n3; s.lam = m * (m - 3) / 18; s.T = optimal(r); pruefe_opt(r, s.T); s.nk = erzwungen(r, s.T, s.lam); s.kq = r.aus_schluessel(s.nk); s.cq = r.cwert(*s.kq) - s.lam
        s.kb = [b[1] for b in kernbed(r, s.T)]; s.kopf = [(t, j, a) for t, j, a, _ in r.bl]; s.W = [np.zeros((s.n2, 0)) for _ in s.kopf]; s.rv = r.rev; s.setz()
        nr = len(r.reps); s.diag = np.setdiff1d(np.unique(r.kanon(np.zeros(nr, np.int32), r.reps, r.reps)), s.nk)
        if os.environ.get("GRAM"): s.vorgabe({k: float(v) for k, v in eval(os.environ["GRAM"], {"Fr": Fr_}).items()})
        if laut: print("Zielwert", s.lam, "erzwungene Paare", len(s.nk), "Bedingungen", [b[3] - len(v) for b, v in zip(r.bl, s.kb)], flush=True)
    def vorgabe(s, h):
        """h: (Abstand, Permutation) -> Wert von P(e_{0,id}, e_{d,pi}); alle Paare der Typen I und II"""
        m, r = s.m, s.r; pot = 3 ** np.arange(m); I = np.repeat([2, 1, 0], m // 3); J = I.copy(); J[0], J[-1] = I[-1], I[0]; ks = []; vs = []
        for (d, p), v in h.items():
            for a in (I, J):
                for b in (np.array(p)[I], np.array(p)[J]):
                    k = int(r.kanon(np.array([d], np.int32), np.array([int(a @ pot)]), np.array([int(b @ pot)]))[0]); ks.append(k); vs.append(v)
                    if d == 0: ks.append(int(r.kanon(np.array([0], np.int32), np.array([int(b @ pot)]), np.array([int(a @ pot)]))[0])); vs.append(v)
        k, i = np.unique(ks, return_index=True); v = np.array(vs)[i]; assert all(abs(vs[j] - v[np.searchsorted(k, ks[j])]) < 1e-9 for j in range(len(ks))), "Vorgabe widerspruechlich"
        neu = ~np.isin(k, s.nk); alt = {int(a): b for a, b in zip(s.nk, s.cq)}
        for a, b in zip(k[~neu], v[~neu]): assert abs(alt[int(a)] - b) < 1e-9, ("erzwungen anders", a, b, alt[int(a)])
        kk = r.aus_schluessel(k[neu]); ab = r.cwert(*kk) - s.lam - v[neu]; print("Vorgaben", int(neu.sum()), "kleinster Abstand dort", ab.min()); s.nk = np.concatenate([s.nk, k[neu]]); s.cq = np.concatenate([s.cq, v[neu]]); o = np.argsort(s.nk); s.nk, s.cq = s.nk[o], s.cq[o]; s.kq = r.aus_schluessel(s.nk)
    def setz(s):
        s.E = [(w + w[s.rv]) / 2 for w in s.W]; s.O = [(w - w[s.rv]) / 2 for w in s.W]; s.bl = [(t, j, a, w.shape[1]) for (t, j, a), w in zip(s.kopf, s.W)]; s.dim = [b[3] * (b[3] + 1) // 2 for b in s.bl]; s.D = sum(s.dim)
    def koef(s, b, w):
        """Koeffizienten einer Funktion in der orthonormalen Basis des Blocks (Skalarprodukt: gleichverteilte Folgen)"""
        teil, j, art = s.kopf[b]; E, O = s.r.F[teil]; a = s.r.merk(teil, w); aus = []
        if not hasattr(s, "MF"): s.MF = {}
        if teil not in s.MF: s.MF[teil] = (s.r.merk(teil, E), s.r.merk(teil, O))
        if art != "O": aus.append(sum(x.T @ y for x, y in zip(s.MF[teil][0], a)) / s.n3)
        if art != "E": aus.append(sum(x.T @ y for x, y in zip(s.MF[teil][1], a)) / s.n3)
        return np.vstack(aus)
    def funk(s, b, k): teil, j, art = s.kopf[b]; E, O = s.r.F[teil]; return E @ k if art == "E" else O @ k if art == "O" else np.hstack([E, O]) @ k
    def anfang(s, gt, gs):
        """Funktionen bis zu den angegebenen Graden, auf die Seite projiziert"""
        q = Rel(s.m, gt, gs, laut=False); s.K = []
        for b, (t, j, a) in enumerate(s.kopf): E, O = q.F[t]; w = E if a == "E" else O if a == "O" else np.hstack([E, O]); s.K.append(s.koef(b, w) if w.shape[1] else np.zeros((s.r.bl[b][3], 0)))
        s.ortho()
    def metrik(s):
        """Skalarprodukt auf den Funktionen: je Groesse k der Teilmenge gleiches Gewicht, geteilt durch den kleinsten Wert C_ss - lam0 der Typen mit dieser Teilmenge; Eichfunktionen herausprojiziert"""
        m = s.m; gr = s.r.B.sum(1); bi = lambda a: a * (a - 1) // 2; ak = [bi(k) + bi((m - k) // 2) + bi((m - k + 1) // 2) - s.lam for k in range(m + 1)]; rho = np.array([1 / ak[k] / max(1, (gr == k).sum()) for k in gr]); q = np.sqrt(rho)[:, None]; s.U = []; s.Gm = []
        ei = {"t": q * np.hstack([s.r.B - 1 / 3]), "s": q * np.ones((s.n2, 1))}; ei = {k: np.linalg.qr(v)[0] for k, v in ei.items()}
        for b, (teil, j, art) in enumerate(s.kopf):
            F = s.funk(b, np.eye(s.r.bl[b][3])); f = q * F; f -= ei[teil] @ (ei[teil].T @ f); G = f.T @ f; v = s.kb[b]; L = np.linalg.cholesky(v @ G @ v.T); s.U.append(np.linalg.solve(L, v).T); s.Gm.append(G)
    def ortho(s, tol=1e-6):
        """Koeffizienten K auf die Seite projizieren, in der Metrik orthonormieren, W bilden"""
        if not hasattr(s, "U"): s.metrik()
        for b in range(len(s.K)):
            k = s.U[b].T @ (s.Gm[b] @ s.K[b])
            if k.shape[1]: nrm = np.linalg.norm(k, axis=0); k = k[:, nrm > 1e-12] / nrm[nrm > 1e-12]; u, sv, _ = np.linalg.svd(k, full_matrices=False); k = u[:, sv > tol]
            s.K[b] = s.U[b] @ k; s.ka = getattr(s, "ka", {}); s.ka[b] = k
        s.W = [s.funk(b, k) for b, k in enumerate(s.K)]; s.setz()
    def tabellen(s, Z):
        T = {"t": np.zeros((s.nd, s.n2, s.n2)), "s": np.zeros((s.nd, s.n2, s.n2))}
        for (teil, j, art, n), z, E, O in zip(s.bl, Z, s.E, s.O):
            if n == 0: continue
            th = 2 * np.pi * j / s.m; K = (E @ z) @ E.T + (O @ z) @ O.T; H = None
            if art == "EO": H = (E @ z) @ O.T; H = H - H.T
            for d in range(s.nd):
                T[teil][d] += np.cos(th * d) * K
                if H is not None and d > 0: T[teil][d] -= np.sin(th * d) * H
        return T["t"], T["s"]
    def k12(s, Z): A, B = s.tabellen(Z); return A + 2 / 3 * B, A - B / 3
    def zeilen(s, d, fs, ft):
        n = len(d); A = np.empty((n, s.D)); sp = 0; ms, mt = s.r.msk[fs], s.r.msk[ft]; e = np.array([[1, -1, 0], [1, 1, -2]]) / np.sqrt([[2], [6]])
        for (teil, j, art, nb), dm, E, O in zip(s.bl, s.dim, s.E, s.O):
            if nb == 0: continue
            th = 2 * np.pi * j / s.m; co, si = np.cos(th * d), np.sin(th * d); iu = np.triu_indices(nb); f = np.where(iu[0] == iu[1], 1, np.sqrt(2)) / 2; ko = [np.ones(3)] if teil == "t" else [e[0], e[1]]
            for a in range(0, n, 3000):
                sl = slice(a, min(n, a + 3000)); Q = np.zeros((sl.stop - a, nb, nb)); c_, s_ = co[sl, None], si[sl, None]
                for w in ko:
                    f_ = lambda M, ma: sum(w[p] * M[ma[sl, p]] for p in range(3))
                    if art == "EO": ue, uo, ve, vo = f_(E, ms), f_(O, ms), f_(E, mt), f_(O, mt); Q += np.einsum("ni,nj->nij", ue, c_ * ve - s_ * vo) + np.einsum("ni,nj->nij", uo, c_ * vo + s_ * ve)
                    else: M = E if art == "E" else O; Q += np.einsum("ni,nj->nij", f_(M, ms), c_ * f_(M, mt))
                A[sl, sp:sp + dm] = (Q[:, iu[0], iu[1]] + Q[:, iu[1], iu[0]]) * f
            sp += dm
        return A
    def neue(s, kk, x, y, k, tol):
        d = [np.concatenate([a, b]) for a, b in zip(kk, s.kq)]; M = s.r.adjungiert(*d, np.concatenate([x, y])); mi = []; F = []
        for G, u in zip(M, s.U):
            e, Q = np.linalg.eigh(u.T @ G @ u); mi.append(e[0] if len(e) else 0.0); z = min(k, int((e < -tol).sum())); F.append(u @ Q[:, :z])
        return np.array(mi), F
    def werte(s, k, K1, K2): o = np.empty(len(k[0])); lb.werte(len(o), *k, np.ascontiguousarray(K1), np.ascontiguousarray(K2), o); return o
def lauf(s, runden, neup, neuf, datei, grad0=(2, 2), start=None, tolz=1e-6, tolf=1e-7, halten=1.0, tolip=1e-6, stopp=True, fest=0):
    r = s.r; nr = len(r.reps); t0 = time.time(); rng = np.random.default_rng(0)
    if start: z = np.load(start, allow_pickle=True); s.K = [np.array(a, float) for a in z["K"]]; s.ortho(1e-9); keys = np.unique(np.concatenate([z["keys"], s.diag]))
    else:
        s.anfang(*grad0); K0 = np.zeros((s.nd, s.n2, s.n2)); q = r.suche(K0, K0, 0.0, -1.0); d = np.repeat(np.arange(s.nd), nr).astype(np.int32); k = np.unique(r.kanon(d, np.tile(r.reps, s.nd), q[6])); k = k[~np.isin(k, s.nk)]; keys = np.unique(np.concatenate([s.diag, rng.choice(k, min(len(k), neup), replace=False)]))
    for rd in range(runden):
        t1 = time.time(); kk = r.aus_schluessel(keys); A = s.zeilen(*kk); c = r.cwert(*kk) - s.lam; Aq = s.zeilen(*s.kq); iq, wid = unabh(Aq, s.cq); t2 = time.time()
        t, Z, x, n_, y_, du, stat, it = ipm_eq(s, A, c, np.ones(len(c)), Aq[iq], s.cq[iq], tol=tolip, zst=0.1); t3 = time.time(); y = np.zeros(len(s.nk)); y[iq] = y_; K1, K2 = s.k12(Z); sw = t - 1e-5; q = r.suche(K1, K2, s.lam, max(sw, 1e-6) if t > 0 else 1e-6, mx=8_000_000); mi, ar = q[5], q[6]
        ew, F = s.neue(kk, x, y, neuf, tolf); kn = r.kanon(q[1], q[2], q[3]) if q[0] < 3_000_000 else None; nr_ = nr
        if kn is None: z = np.flatnonzero(mi < sw); kn = r.kanon((z // nr).astype(np.int32), r.reps[z % nr], ar[z]); vv = mi[z]
        else: vv = q[4]
        w = ~np.isin(kn, s.nk) & (vv < sw); kn, vv = kn[w], vv[w]; o = np.argsort(vv, kind="stable"); kn, vv = kn[o], vv[o]; _, i = np.unique(kn, return_index=True); i = np.sort(i); kn, vv = kn[i], vv[i]; f = ~np.isin(kn, keys); kn, vv = kn[f], vv[f]; fehl = np.abs(s.cq - s.werte(s.kq, K1, K2)).max(); evs = [np.linalg.eigvalsh(z) if len(z) else np.zeros(0) for z in Z]
        print(f"R {rd} Paare {len(c)} D {s.D} Gl {len(iq)} ({wid:.0e}) t {t:.6f} dual {du:.6f} {stat} {it} | Suche {q[0]} verletzt {len(kn)} kl {vv.min() if len(vv) else 0:.2e} | kl.EW {ew.min():.1e} neue Fkt {sum(f.shape[1] for f in F)} | erzw {fehl:.0e} aktiv {(x > 1e-6).sum()} Raenge {[int((e > 1e-4).sum()) for e in evs]} n {[b[3] for b in s.bl]} spur {sum(e.sum() for e in evs):.1f} | {t2-t1:.0f}+{t3-t2:.0f}+{time.time()-t3:.0f}s, ges {time.time()-t0:.0f}s", flush=True)
        leer = lambda L: np.array(L + [None], dtype=object)[:-1]
        np.savez(datei + ".tmp.npz", K=leer([a for a in s.K]), Z=leer(Z), keys=keys, x=x, y=y, t=t, m=s.m, ew=ew, verletzt=len(kn)); os.replace(datei + ".tmp.npz", datei)
        if len(kn) == 0 and (ew.min() > -tolf * 3 or (stopp and t > 0)): print("fertig", t); return True
        # gleichmaessig: hoechstens zwei neue Paare je Zeile (d, f)
        zl = kn // s.n3; pos = np.zeros(len(kn), int)
        if len(kn) > neup:
            od = np.argsort(zl, kind="stable"); a = zl[od]; an = np.r_[0, np.flatnonzero(a[1:] != a[:-1]) + 1]; rk = np.arange(len(a)) - np.repeat(an, np.diff(np.r_[an, len(a)])); pos[od] = rk; g = np.flatnonzero(pos < 3); kn = kn[g][:neup]
        weg = (n_ - t > halten) & (x < 1e-7) & ~np.isin(keys, s.diag); keys = np.concatenate([keys[~weg], kn]); neuK = []
        for b, (k, z) in enumerate(zip(s.K, Z)):
            if len(z): e, Q = np.linalg.eigh(z); g = e > tolz; neuK.append(np.hstack([k @ (Q[:, g]), F[b]]))
            else: neuK.append(F[b])
        if rd >= fest: s.K = neuK; s.ortho()
    return False
if __name__ == "__main__":
    m, g1, g2, rd, np_, nf_ = [int(a) for a in sys.argv[1:7]]; gt = os.environ.get("GT"); gs = os.environ.get("GS"); s = ExAd(m, None if gt is None else int(gt), None if gs is None else int(gs)); lauf(s, rd, np_, nf_, sys.argv[7], (g1, g2), sys.argv[8] if len(sys.argv) > 8 else None, fest=int(os.environ.get('FEST', 0)), tolip=float(os.environ.get('TOLIP', 1e-6)), tolz=float(os.environ.get('TOLZ', 1e-6)), halten=float(os.environ.get('HALTEN', 1.0)))
