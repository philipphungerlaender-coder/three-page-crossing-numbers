"""Zielwert genau (m = 8: 7/3, m = 3k: m(m-3)/18). Bedingungen erster und zweiter Ordnung an ein Minimum x (Wert q):
(Cx)_s = q fuer x_s > 0 (Gewichte w) und die Matrix x_s x_t (C_st - q) ist positiv semidefinit (Quadrate G). Gesucht sind Paargewichte
W_st = (w_s+w_t)/2 - G_st > 0, G = Summe von Quadraten von Funktionen auf den Typbahnen, mit W_st (C_st - lam0) - P(s,t) >= t, P = Quadrate von Einseitenfunktionen,
Gleichheit an den erzwungenen Paaren, w = 1 und G = 0 auf den Typen der optimalen Loesungen. Dann ist (q - lam0) sum x_s x_t W_st >= 0, also q >= lam0.
Aufruf: m datei sekunden start.npz   Umgebung: NE, SIG, SIGU, SIGG, RMAX, NMAX, SCHW, WMIN, WMAX, SOC, ZIEL, LAUT"""
import os
os.environ["OPTFREI"] = "0"; os.environ["MITW"] = "1"
from sqpd import *
lg = ctypes.CDLL(os.path.join(HIER, "sepg.so")); lg.initg.argtypes = [I_]; lg.paareg.argtypes = [I_, fl, fl, fl, I_, il, fl, I_, fl, fl, F_, F_, L_, il, il, il, fl, fl, il]; lg.paareg.restype = L_
class FaceG(FaceW):
    def __init__(s, m, lam):
        super().__init__(m, lam); lg.initg(m); opt = np.unique([s.bnr[g] for t in s.T for _, g in t]); s.gi = np.setdiff1d(np.arange(len(s.bvert)), opt); s.gp = np.full(len(s.bvert), -1); s.gp[s.gi] = np.arange(len(s.gi)); s.gf = s.gp[s.bnr]      # Folge -> Zeile von Gamma (-1: optimaler Typ)
    def suchg(s, K1, K2, w, L, Rr, schw, mx=3_000_000):
        """L, Rr: Faktoren (Bahnen x k) mit G = L Rr'"""
        r = s.r; nz = s.nd * len(r.reps); mi = np.empty(nz, np.float32); ar = np.empty(nz, np.int32); a, b, c, v = np.empty(mx, np.int32), np.empty(mx, np.int32), np.empty(mx, np.int32), np.empty(mx, np.float32); ng = L.shape[1]
        voll = lambda G: np.ascontiguousarray(np.vstack([G, np.zeros((1, max(1, ng)))])[s.gf].T, np.float32) if ng else np.zeros((1, 1), np.float32)
        n = lg.paareg(s.nd, s.cf, np.ascontiguousarray(K1, np.float32), np.ascontiguousarray(K2, np.float32), len(r.reps), r.reps, w[s.bnr].astype(np.float32), ng, voll(L), voll(Rr), s.l0, schw, mx, a, b, c, v, mi, ar); q = min(n, mx); return n, a[:q].copy(), b[:q].copy(), c[:q].copy(), v[:q].copy(), mi, ar
RF = {('t', 0, 'E'): 0.6, ('t', 0, 'O'): 0.5, ('t', 4, 'E'): 0.6, ('t', 4, 'O'): 0.5, ('s', 0, 'E'): 0.65, ('s', 0, 'O'): 0.5, ('s', 4, 'E'): 0.6, ('s', 4, 'O'): 0.55, ('t', 1, 'EO'): 0.9, ('t', 2, 'EO'): 0.9, ('t', 3, 'EO'): 0.9, 'G': float(os.environ.get('RG', 0.6))}   # Rangschranken je Block (Anteil von rmax)
def lauf_sqpg(s, datei, sek, Y, w, Gam, x0=None, k0=None, ne=1600, sigma=1.0, sigu=0.002, sigg=0.003, rmax=60, pool=8, inner=6, neup=500, nmax=4000, wmin=0.2, wmax=4.0, rho=1e6, ziel=None, soc=3):
    r = s.r; t0 = time.time(); nr = len(r.reps); RP = len(Y); R_ = RP + 1; Y = list(Y) + [Gam]; nk = s.nk; kq = s.kq; Cq = r.cwert(*kq).astype(float); leer = lambda L: np.array(L + [None], dtype=object)[:-1]; l0 = s.l0; nw = s.nw; ngz = len(s.gi); dim = list(s.nb) + [ngz]; laut = os.environ.get("LAUT", "0")
    pad = lambda G: np.vstack([G, np.zeros((1, G.shape[1]))]); ab = lambda k: (s.gf[k[1]], s.gf[k[2]])
    gw = lambda k, G, H=None: (pad(G)[s.gf[k[1]]] * pad(G if H is None else H)[s.gf[k[2]]]).sum(1); ws = lambda w, k: (w[s.bnr[k[1]]] + w[s.bnr[k[2]]]) / 2
    n2w = lambda G: np.bincount(s.gi, weights=(G * G).sum(1), minlength=len(s.bvert))
    def ju(k, C):
        A = np.zeros((len(C), nw)); i = np.arange(len(C))
        for f in (k[1], k[2]): p = s.wpos[s.bnr[f]]; g = p >= 0; np.add.at(A, (i[g], p[g]), (C[g] - l0) / 2)
        return A
    def jacG(k, C, G, T): a, b = ab(k); TP, GP = pad(T), pad(G); return ((C - l0)[:, None, None] * (TP[a][:, :, None] * GP[b][:, None, :] + TP[b][:, :, None] * GP[a][:, None, :])).reshape(len(C), -1).astype(np.float32)
    def Nmat(k, C, x): a, b = ab(k); N = np.zeros((ngz + 1, ngz + 1)); np.add.at(N, (a, b), x * (C - l0) / 2); np.add.at(N, (b, a), x * (C - l0) / 2); return N[:-1, :-1]
    def hole(K, w, L, Rr, schw, hoechst):
        q = s.suchg(K[0], K[1], w, L, Rr, schw)
        if q[0] >= 3_000_000: mi, ar = q[5], q[6]; z = np.flatnonzero(mi < schw); kn, vv = r.kanon((z // nr).astype(np.int32), r.reps[z % nr], ar[z]), mi[z]
        else: kn, vv = r.kanon(q[1], q[2], q[3]), q[4]
        g = ~np.isin(kn, nk); kn, vv = kn[g], vv[g]; o = np.argsort(vv, kind="stable"); kn, vv = kn[o], vv[o]; _, i = np.unique(kn, return_index=True); i = np.sort(i); return kn[i][:hoechst], vv[i][:hoechst], len(i)
    def mini(Y, w, _=0):
        K = s.tab(s.eo(Y[:RP])); fe = float(np.abs(ws(w, kq) * (Cq - l0) - s.wert(kq, K)).max()); mi = float(s.suchg(K[0], K[1], w, Y[RP], Y[RP], -1e8, mx=10)[5].min())
        if mi < -(fe + 1e-5): return K, mi, fe
        schw = 0.002
        while True:
            kn, vv, nz = hole(K, w, Y[RP], Y[RP], schw, 1)
            if nz: return K, float(vv[0]), fe
            schw = schw * 1.6
    pen = [5.0]; merit = lambda t, fe: t - pen[0] * max(fe - 1e-7, 0); w = np.maximum(w, wmin + n2w(Y[RP]))
    K, t, fe = mini(Y, w); print(f"Start t {t:.6f} Abweichung erzw {fe:.1e} Raenge {[y.shape[1] for y in Y]}", flush=True); xk = {} if x0 is None else dict(zip(k0.tolist(), x0.tolist())); yq = np.zeros(len(s.unab)); kqu = tuple(a[s.unab] for a in kq); it = 0; Q_ = [np.zeros((n, 0)) for n in dim]; delta = 0.01
    while time.time() - t0 < sek:
        t1 = time.time(); alt = np.array([a for _, a in sorted(((b, a) for a, b in xk.items() if b > (1e-7 if it else 3e-5)), reverse=True)[:int(1.5 * ne)]], np.int64); kn, vv, nz = hole(K, w, Y[RP], Y[RP], t + delta, max(400, ne - len(alt))); delta = delta * (0.7 if nz > ne else 1.3); keys = np.union1d(kn, alt); keys = keys[~np.isin(keys, nk)]; x = np.array([xk.get(int(a), 0.0) for a in keys]); eo = s.eo(Y[:RP])
        if x.sum() <= 0: x = np.ones(len(keys))
        x = x / x.sum(); km = [np.concatenate([a, b]) for a, b in zip(r.aus_schluessel(keys), kqu)]; s.adjY(km, np.concatenate([x, yq]), eo); M = [(a + a.T) / 2 for a in s.Mvoll(*s.GAB)] + [Nmat(km, r.cwert(*km), np.concatenate([x, yq]))]; T = []
        for b in range(R_): e, Q = np.linalg.eigh(M[b]); T.append(Q / np.sqrt(2 * np.maximum(e, 0) + (sigma if b < RP else sigma * sigg)))
        Js = [None] * R_; W = np.zeros(0, np.int64); art = np.zeros(0, int); S = np.zeros((0, 0)); g = np.zeros(0); Ju = np.zeros((0, nw)); nB = sum(q.shape[1] for q in Q_); B = np.zeros((nB, 0)); dazu = [(0, nk[s.unab]), (1, keys)]; tj = tq = 0; B2 = None
        def loese(g):
            """QP mit rechter Seite g; Rueckgabe x, nu, Multiplikatoren der neuen Richtungen, Schritt, neue Spalten, Gewichtsaenderung"""
            bs = np.maximum(np.abs(B).max(1, initial=0), 1e-12); xn, nu, de, _, zz = nnqp5(S, g, (art == 1) * 1.0, art == 0, B / bs[:, None], sp.csr_matrix((0, len(W)))); de = de / bs; pw = art < 2; kw = r.aus_schluessel(W[pw]); MY = s.adjY(kw, xn[pw], eo); GABn = s.GAB; N = Nmat(kw, r.cwert(*kw), xn[pw]); MY = MY + [N @ Y[RP]]; dY = [-(t_ @ (t_.T @ (2 * a))) for t_, a in zip(T, MY)]; dw = np.zeros(len(w)); dw[s.frei] = Ju.T @ xn / sigu; p = 0; Zu = []
            for b in range(R_): nq = Q_[b].shape[1]; Zu.append(Q_[b] * np.sqrt(np.maximum(de[p:p + nq], 0))); p += nq
            return xn, nu, de, dY, Zu, dw, GABn, N
        for inn in range(inner):
            ta = time.time()
            for ar, kn_ in dazu:
                n0, n1 = len(W), len(kn_)
                if n1 == 0: continue
                if ar < 2: k = r.aus_schluessel(kn_); C = r.cwert(*k).astype(float); gn = (ws(w, k) - gw(k, Y[RP])) * (C - l0) - s.wert(k, K) - (t if ar == 1 else 0.0); J1 = ju(k, C)
                else: j_ = kn_ // 2; J1 = np.zeros((n1, nw)); J1[np.arange(n1), j_] = np.where(kn_ % 2 == 0, 1.0, -1.0); ww = w[s.frei][j_]; gn = np.where(kn_ % 2 == 0, ww - (wmin + n2w(Y[RP])[s.frei][j_]), wmax - ww)
                S21 = np.zeros((n1, n0)); S22 = np.zeros((n1, n1))
                for b in range(R_):
                    if Y[b].shape[1] == 0: continue
                    J = (s.jac(b, k, Y[b], T[b]) if b < RP else jacG(k, C, Y[b], T[b])) if ar < 2 else np.zeros((n1, T[b].shape[1] * Y[b].shape[1]), np.float32); S22 += prod(J)
                    if n0: S21 += prod(J, Js[b]); Js[b] = np.vstack([Js[b], J])
                    else: Js[b] = J
                S22 += J1 @ J1.T / sigu; S21 += J1 @ Ju.T / sigu
                if ar == 0: S22[np.arange(n1), np.arange(n1)] += 1 / rho
                Sn = np.zeros((n0 + n1, n0 + n1)); Sn[:n0, :n0] = S; Sn[n0:, :n0] = S21; Sn[:n0, n0:] = S21.T; Sn[n0:, n0:] = (S22 + S22.T) / 2; S = Sn; g = np.concatenate([g, gn]); Ju = np.vstack([Ju, J1])
                if ar < 2: Bn = [paarform(s, b, k, Q_[b]) for b in range(RP) if Q_[b].shape[1]] + ([(C - l0)[:, None] * pad(Q_[RP])[s.gf[k[1]]] * pad(Q_[RP])[s.gf[k[2]]]] if Q_[RP].shape[1] else []); Bn = np.hstack(Bn).T if nB else np.zeros((0, n1))
                else: Bn = np.zeros((nB, n1))
                B = np.hstack([B, Bn]); W = np.concatenate([W, kn_]); art = np.concatenate([art, np.full(n1, ar)])
            tb = time.time(); xn, nu, de, dY, Zu, dw, GABn, Nn = loese(g); tc = time.time()
            dK = s.tab(eo, s.eo(dY[:RP])); zK = s.tab(s.eo(Zu[:RP])) if any(z.shape[1] for z in Zu[:RP]) else (0, 0); Kl = (K[0] + dK[0] + zK[0], K[1] + dK[1] + zK[1]); GL = Y[RP] + dY[RP]; kn, vv, nz = hole(Kl, np.maximum(w + dw, 1e-3), np.hstack([GL, -dY[RP], Zu[RP]]), np.hstack([GL, dY[RP], Zu[RP]]), t + nu - max(0.02 * abs(nu), 2e-6), 1300 + len(W)); kn = kn[~np.isin(kn, W[art == 1])]; nneu = len(kn); kn = kn[:1300 if inn == 0 else 800 if inn == 1 else neup]
            wn = (w + dw)[s.frei]; un = wmin + n2w(np.hstack([GL, Zu[RP]]))[s.frei]; sb = np.concatenate([2 * np.flatnonzero(wn < un - 1e-6), 2 * np.flatnonzero(wn > wmax + 1e-6) + 1]); sb = sb[~np.isin(sb, W[art == 2])]; tj += tb - ta; tq += tc - tb
            if laut != "0": print(f"    inn {inn} N {len(W)} linear {t+nu:.6f} neu {nneu}+{len(sb)} J {tb-ta:.1f} QP {tc-tb:.1f} Rest {time.time()-tc:.1f}", flush=True)
            if len(kn) + len(sb) == 0 or time.time() - t0 > sek or len(W) + len(kn) > nmax or inn == inner - 1: break
            be = (xn > 1e-8) | (art == 0)
            if be.sum() < 0.9 * len(W): W, g, art = W[be], g[be], art[be]; Ju = Ju[be]; S = S[np.ix_(be, be)]; B = B[:, be]; Js = [None if a is None else a[be] for a in Js]
            dazu = [(1, kn), (2, sb)]
        pen[0] = max(0.3, 2 * float(np.abs(xn[art == 0]).sum())); m00 = merit(t, fe); best = (m00, 0.0, Y, K, w, t, fe); ph0 = t; pwk = art < 2; kwk = r.aus_schluessel(W[pwk]); Ckw = r.cwert(*kwk).astype(float); sinfo = []; erste = (dY, Zu, dw); erw = nu + pen[0] * fe
        def probe(st, dY, Zu, dw):
            Yn = [np.hstack([a + st * b, np.sqrt(st) * z]) for a, b, z in zip(Y, dY, Zu)]; wn = w.copy(); wn[s.frei] = (w + st * dw)[s.frei]; wn = np.where(np.isin(np.arange(len(w)), s.frei), np.clip(wn, wmin + n2w(Yn[RP]), wmax), wn); Kn, pn, fn = mini(Yn, wn); return merit(pn, fn), st, Yn, Kn, wn, pn, fn
        for so in range(soc + 1):
            o = probe(1.0, dY, Zu, dw); sinfo.append(f"{o[5]:.6f}/{o[6]:.0e}")
            if o[0] > best[0]: best = o
            if so == soc or best[0] > m00 + 0.9 * erw or (so and o[0] < best[0] - 1e-9) or time.time() - t0 > sek: break
            g2 = g.copy(); g2[pwk] = ((ws(o[4], kwk) - gw(kwk, o[2][RP])) * (Ckw - l0) - s.wert(kwk, o[3]) - np.where(art[pwk] == 1, t, 0.0)) - (S @ xn - B.T @ de)[pwk]; xn, nu2, de, dY, Zu, dw, GABn, Nn = loese(g2)
        if best[0] - m00 < 0.3 * erw:
            dY, Zu, dw = erste
            for st in (0.5, 0.25, 0.1, 0.03, 0.01):
                o = probe(st, dY, Zu, dw)
                if laut == "2": print(f"      st {st} t {o[5]:.6f} erzw {o[6]:.1e}", flush=True)
                if o[0] > best[0]: best = o
                if o[0] > m00 + 0.5 * st * erw or (best[1] > 0 and o[0] < best[0]): break
        me, st, Y, K, w, t, fe = best; p1 = art == 1; xk = dict(zip(W[p1].tolist(), xn[p1].tolist())); yq = xn[art == 0]; dn = np.sqrt(sum((a * a).sum() for a in dY[:RP])); dg = np.sqrt((dY[RP] ** 2).sum()); it += 1; sig0 = sigma
        voll_ = nneu > 0 and inn < inner - 1; fk = (0.7 if nneu > 50 else 0.45) if st >= 0.99 else 0.9 if st >= 0.4 else 3.0 if st <= 0.03 else 2.0 if st <= 0.1 else 1.3
        sigma = float(np.clip(sigma * fk, 1e-7, 100)); Mn = [(a + a.T) / 2 for a in s.Mvoll(*GABn)] + [Nn]; ewn = []; p = 0; Yk = []
        for b in range(R_):
            e, Q = np.linalg.eigh(Mn[b]); ewn.append(e[0]); nq = Q_[b].shape[1]; gut = de[p:p + nq] > 1e-7; p += nq; nn = min(3, int((e < -1e-6).sum())); V = np.hstack([Q[:, :nn], Q_[b][:, gut][:, :pool]]); Q_[b] = V[:, :pool]
            uu, sv, _ = np.linalg.svd(Y[b], full_matrices=False); g_ = sv > 3e-3; Yk.append((uu, sv, g_))
        for lim in (rmax, int(1.2 * rmax), int(1.4 * rmax), int(1.7 * rmax), 3 * rmax):
            li = [int(lim * RF.get(s.kopf[b][:3], 1.0)) if b < RP else int(lim * RF['G']) for b in range(R_)]; Yt = [uu[:, :l_][:, g_[:l_]] * sv[:l_][g_[:l_]] for l_, (uu, sv, g_) in zip(li, Yk)]; Kk, pk, fk_ = mini(Yt, w)
            if merit(pk, fk_) >= me - 0.35 * max(me - m00, 1e-7): Y, K, t, fe = Yt, Kk, pk, fk_; break
        print(f"S {it} t {t:.6f} (vorher {ph0:.6f}, linear {ph0 + nu:.6f}) erzw {fe:.0e} st {st} |dY| {dn:.1e} |dG| {dg:.1e} neu {de.sum():.1e} sigma {sig0:.1e} pen {pen[0]:.2f} | N {len(W)} inn {inn} aktiv {int((xn[p1] > 1e-6).sum())} SOC {sinfo} kl.EW {min(ewn[:RP]):.1e} G {ewn[RP]:.1e} w {np.quantile(w[s.frei], [0, .1, .5, .9, 1]).round(2).tolist()} |G| max {np.sqrt((Y[RP] ** 2).sum(1).max(initial=0)):.2f} Rang {[y.shape[1] for y in Y]} | J {tj:.0f} QP {tq:.0f} ges {time.time()-t1:.0f}s, {time.time()-t0:.0f}s", flush=True)
        np.savez(datei + ".tmp.npz", Y=leer(Y[:RP]), F=leer([a @ y for a, y in zip(s.U, Y[:RP])]), Gam=Y[RP], gi=s.gi, t=t, lam=l0, w=w, keys=W[p1], x=xn[p1], y=yq, m=s.m, ew=np.array(ewn), fe=fe); os.replace(datei + ".tmp.npz", datei)
        if ziel is not None and t > ziel and fe < 1e-4: break
        if st == 0 and sig0 > 50: print("kein Fortschritt"); break
    return Y, w, t
if __name__ == "__main__":
    m = int(sys.argv[1]); s = FaceG(m, 7 / 3 if m == 8 else m * (m - 3) / 18); E = os.environ.get
    if sys.argv[4] == "-": rng = np.random.default_rng(0); Y = [0.05 * rng.normal(size=(n, 4)) for n in s.nb]; w = np.ones(len(s.bvert)); x0 = k0 = None; Gam = np.zeros((len(s.gi), 0))
    else: z = np.load(sys.argv[4], allow_pickle=True); Y = laden(s, z, float(E("SCHW", 3e-3))); w = np.array(z["w"], float) if "w" in z and E("EINS") != "1" else np.ones(len(s.bvert)); w[np.setdiff1d(np.arange(len(w)), s.gi)] = 1.0; x0, k0 = np.maximum(z["x"], 0), z["keys"]; Gam = np.array(z["Gam"], float) if "Gam" in z else np.zeros((len(s.gi), 0))
    lauf_sqpg(s, sys.argv[2], float(sys.argv[3]), Y, w, Gam, x0, k0, ne=int(E("NE", 1600)), sigma=float(E("SIG", 1.0)), sigu=float(E("SIGU", 0.002)), sigg=float(E("SIGG", 0.003)), rmax=int(E("RMAX", 60)), nmax=int(E("NMAX", 4000)), wmin=float(E("WMIN", 0.2)), wmax=float(E("WMAX", 4.0)), rho=float(E("RHO", 1e6)), ziel=float(E("ZIEL")) if E("ZIEL") else None, soc=int(E("SOC", 3)))
