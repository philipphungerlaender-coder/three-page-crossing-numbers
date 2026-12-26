"""Rest mit moeglichst wenigen Funktionen: Spur mit Gewichten (Z_alt + delta)^-1 minimieren (mehrere Durchlaeufe), fester Abstand; am Ende Basis festhalten und Abstand maximieren.
Aufruf: q.npz start.npz aus.npz t0 "[delta1, delta2, ...]" neue_Paare neue_Funktionen"""
from rest import *
def runde(s, keys, zielt, Wf, neup, neuf, tolip, tolz, t0, name, maxrd=12, fest=False, halten=1.0):
    """loest zu den Gewichten Wf (Liste: Matrix in der Metrik-Basis oder None = Einheit); zielt None: Abstand maximieren"""
    r = s.r; reps = r.reps[~s.istopt[r.reps]]; nr = len(reps); leer = lambda L: np.array(L + [None], dtype=object)[:-1]
    def ohneopt(k): _, f, h = r.aus_schluessel(k); return ~(s.istopt[f] | s.istopt[h])
    A = None
    for rd in range(maxrd):
        kk = r.aus_schluessel(keys); A = s.zeilen(*kk); c = s.cost(kk)
        if zielt is None: t, Z, x, n_, _, du, stat, it = ipm_eq(s, A, c, np.ones(len(c)), np.zeros((0, s.D)), np.zeros(0), tol=tolip); wert = tt = t; nl = n_
        else:
            W = [s.ka[b].T @ (s.ka[b] if Wf is None else Wf[b] @ s.ka[b]) for b in range(len(s.K))]; W = [(w + w.T) / 2 for w in W]; wert, Z, x, n_, du, stat, it = ipm_spur(s, A, c, zielt, W, tol=tolip); tt = zielt; nl = n_
        K1, K2 = s.k12(Z); q = r.suche(K1 + s.P1, K2 + s.P2, s.lam, tt - 1e-5, mx=8_000_000, reps=reps); kn, vv = (r.kanon(q[1], q[2], q[3]), q[4]) if q[0] < 3_000_000 else (r.kanon((np.arange(len(q[5])) // nr).astype(np.int32), reps[np.arange(len(q[5])) % nr], q[6]), q[5])
        w = ohneopt(kn) & (vv < tt - 1e-5); kn, vv = kn[w], vv[w]; o = np.argsort(vv, kind="stable"); kn, vv = kn[o], vv[o]; _, i = np.unique(kn, return_index=True); i = np.sort(i); kn, vv = kn[i], vv[i]; f = ~np.isin(kn, keys); kn, vv = kn[f], vv[f]; evs = [np.linalg.eigvalsh(z)[::-1] if len(z) else np.zeros(0) for z in Z]
        mi_e, F = 0.0, [np.zeros((s.r.bl[b][3], 0)) for b in range(len(s.K))]
        if not fest:
            M = r.adjungiert(*kk, x); mi_e = 0; F = []
            for b, (G, u) in enumerate(zip(M, s.U)):
                G = u.T @ G @ u + (0 if zielt is None else np.eye(u.shape[1]) if Wf is None else Wf[b]); e, Q = np.linalg.eigh((G + G.T) / 2); mi_e = min(mi_e, e[0]); z = min(neuf, int((e < -1e-4).sum())); F.append(u @ Q[:, :z])
        rg = [int((e > 1e-3 * max(1e-9, max(e_.max(initial=0) for e_ in evs))).sum()) for e in evs]; schaetz = sum(a * (1 if b[1] == 0 else 9 if b[2] == "EO" else 1) for a, b in zip(rg, s.bl))
        print(f"{name} R {rd} Paare {len(c)} D {s.D} {'t' if zielt is None else 'Spur'} {wert:.6f} dual {du:.6f} {stat} {it} | verletzt {len(kn)} kl {vv.min() if len(vv) else 0:.2e} kl.EW {mi_e:.1e} neu {sum(f.shape[1] for f in F)} | Raenge {rg} Summe {sum(rg)} | {time.time()-t0:.0f}s", flush=True)
        np.savez(name + ".tmp.npz", K=leer(list(s.K)), Z=leer(Z), keys=keys, x=x, t=tt, wert=wert, m=s.m, verletzt=len(kn), kl=vv.min() if len(vv) else 0.0); os.replace(name + ".tmp.npz", name + ".npz")
        fertig = len(kn) == 0 or vv.min() > tt - 2e-4 * (1 if zielt is None else 1)
        if fertig and (fest or mi_e > -1e-2): break
        if len(kn) > neup: zl = kn // s.n3; pos = np.zeros(len(kn), int); od = np.argsort(zl, kind="stable"); a = zl[od]; an = np.r_[0, np.flatnonzero(a[1:] != a[:-1]) + 1]; rk = np.arange(len(a)) - np.repeat(an, np.diff(np.r_[an, len(a)])); pos[od] = rk; g = np.flatnonzero(pos < 3); kn = kn[g][:neup]
        weg = (nl - (tt if zielt is None else 0) > halten) & (x < 1e-7) & ~np.isin(keys, s.diag); keys = np.concatenate([keys[~weg], kn])
        if not fest:
            neuK = []
            for b, (k, z) in enumerate(zip(s.K, Z)):
                if len(z): e, Q = np.linalg.eigh(z); g = e > tolz; neuK.append(np.hstack([k @ Q[:, g], F[b]]))
                else: neuK.append(F[b])
            s.K = neuK; s.ortho()
    return Z, keys, tt
def gewichte(s, Z, delta):
    W = []
    for b, z in enumerate(Z):
        n = s.U[b].shape[1]; e, Q = np.linalg.eigh(z) if len(z) else (np.zeros(0), np.zeros((0, 0))); e = np.maximum(e, 0); q = s.ka[b] @ Q if len(z) else np.zeros((n, 0)); ko = 1.0 if s.kopf[b][1] == 0 else 2.0; W.append(ko * (np.eye(n) - (q * (e / (e + delta))) @ q.T))   # mal delta gerechnet
    return W
if __name__ == "__main__":
    qd, start, aus, tz, dl, neup, neuf = sys.argv[1], sys.argv[2], sys.argv[3], float(sys.argv[4]), eval(sys.argv[5]), int(sys.argv[6]), int(sys.argv[7]); z = np.load(qd); m, N = int(z["m"]), int(z["N"]); par = [Fr(os.environ.get(a, b)) for a, b in (("AL", "3"), ("E0", "3/2"), ("O0", "1/2"), ("N1", "1"))]; s = RestAd(m, Teil(m, z["qi"], N, *par)); t0 = time.time(); q = np.load(start, allow_pickle=True); s.K = [np.array(a, float) for a in q["K"]]; s.ortho(1e-7); keys = np.unique(np.concatenate([q["keys"], s.diag])); _, f, h = s.r.aus_schluessel(keys); keys = keys[~(s.istopt[f] | s.istopt[h])]
    if os.environ.get("ERST"): Z, keys, t = runde(s, keys, None, None, neup, neuf, 1e-4, 1e-4, t0, aus + "_0", int(os.environ["ERST"])); print("groesster Abstand bisher", t); 
    Z, keys, _ = runde(s, keys, tz, None, neup, neuf, 1e-4, 1e-5, t0, aus + "_1", 25)
    for i, d in enumerate(dl): Wf = gewichte(s, Z, d); Z, keys, _ = runde(s, keys, tz, Wf, neup, neuf, 1e-4, 1e-5, t0, aus + f"_{i+2}", 15)
