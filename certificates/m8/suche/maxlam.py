"""groesstes lam fuer beliebiges m: C - lam >= P auf allen Paaren, Funktionen und Paare werden nachgeladen (Metrik wie in exakt_ad.py).
Aufruf: m gradT0 gradS0 runden neue_Paare neue_Funktionen datei lam_schaetz [start]   Umgebung: FEST, TOLIP, TOLZ, HALTEN, GT, GS, RAUS (ausgeschlossene Typen g:f relativ, durch Komma)"""
from exakt_ad import *
class Max(ExAd):
    def __init__(s, m, schaetz, gt=None, gs=None, laut=True):
        s.r = r = Rel(m, gt, gs, laut=laut); s.m, s.nd, s.n2, s.n3 = m, r.nd, r.n2, r.n3; s.lam = 0.0; s.schaetz = schaetz; s.nk = np.zeros(0, np.int64); s.kq = tuple(np.zeros(0, np.int32) for _ in range(3)); s.cq = np.zeros(0); s.kb = [np.eye(b[3]) for b in r.bl]; s.kopf = [(t, j, a) for t, j, a, _ in r.bl]; s.W = [np.zeros((s.n2, 0)) for _ in s.kopf]; s.rv = r.rev; s.setz(); nr = len(r.reps); s.diag = np.unique(r.kanon(np.zeros(nr, np.int32), r.reps, r.reps)); s.aus = np.zeros(s.n3, bool)
        for x in os.environ.get("RAUS", "").split(","):
            if x: f = int(np.array([int(c) for c in x]) @ 3 ** np.arange(m)); k = {int(r.kl[f]), int(r.kl[r.revf[f]])}; s.aus |= np.isin(r.kl, list(k))
        if s.aus.any(): print("ausgeschlossen", int(s.aus.sum()), "Folgen je Luecke"); s.diag = s.diag[~s.aus[(s.diag // s.n3) % s.n3]]
    def metrik(s): l = s.lam; s.lam = s.schaetz; super().metrik(); s.lam = l
def lauf_max(s, runden, neup, neuf, datei, grad0, start=None, tolz=1e-4, tolip=1e-4, halten=1.0, fest=0, tolf=1e-7, ende=0.0):
    r = s.r; reps = r.reps[~s.aus[r.reps]]; nr = len(reps); t0 = time.time(); rng = np.random.default_rng(0); leer = lambda L: np.array(L + [None], dtype=object)[:-1]; gut = lambda k: ~(s.aus[(k // s.n3) % s.n3] | s.aus[k % s.n3]); hist = []
    if start:
        z = np.load(start, allow_pickle=True); keys = np.unique(np.concatenate([z["keys"], s.diag])); keys = keys[gut(keys)]
        if "K" in z: s.K = [np.array(a, float) for a in z["K"]]; s.ortho(1e-9)
        else: s.anfang(*grad0)
    else:
        s.anfang(*grad0); K0 = np.zeros((s.nd, s.n2, s.n2)); q = r.suche(K0, K0, 0.0, -1.0, reps=reps); d = np.repeat(np.arange(s.nd), nr).astype(np.int32); k = np.unique(r.kanon(d, np.tile(reps, s.nd), q[6])); k = k[gut(k)]; keys = np.unique(np.concatenate([s.diag, rng.choice(k, min(len(k), neup), replace=False)]))
    for rd in range(runden):
        t1 = time.time(); kk = r.aus_schluessel(keys); A = s.zeilen(*kk); c = r.cwert(*kk).astype(float); t, Z, x, n_, y_, du, stat, it = ipm_eq(s, A, c, np.ones(len(c)), np.zeros((0, s.D)), np.zeros(0), tol=tolip); t3 = time.time(); K1, K2 = s.k12(Z); q = r.suche(K1, K2, t, -1e-5, mx=8_000_000, reps=reps); mi, ar = q[5], q[6]
        ew, F = s.neue(kk, x, np.zeros(0), neuf, tolf)
        if q[0] < 3_000_000: kn, vv = r.kanon(q[1], q[2], q[3]), q[4]
        else: z = np.flatnonzero(mi < -1e-5); kn = r.kanon((z // nr).astype(np.int32), reps[z % nr], ar[z]); vv = mi[z]
        w = gut(kn); kn, vv = kn[w], vv[w]; o = np.argsort(vv, kind="stable"); kn, vv = kn[o], vv[o]; _, i = np.unique(kn, return_index=True); i = np.sort(i); kn, vv = kn[i], vv[i]; f = ~np.isin(kn, keys); kn, vv = kn[f], vv[f]; v = float(vv.min()) if len(vv) else 0.0; evs = [np.linalg.eigvalsh(z) if len(z) else np.zeros(0) for z in Z]
        print(f"R {rd} Paare {len(c)} D {s.D} lam {t:.6f} dual {du:.6f} {stat} {it} | verletzt {len(kn)} kl {v:.2e} sicher {t+min(0,v):.5f} | kl.EW {ew.min():.1e} neu {sum(f.shape[1] for f in F)} | aktiv {(x > 1e-6).sum()} Raenge {[int((e > 1e-4).sum()) for e in evs]} n {[b[3] for b in s.bl]} | {t3-t1:.0f}+{time.time()-t3:.0f}s, ges {time.time()-t0:.0f}s", flush=True)
        np.savez(datei + ".tmp.npz", K=leer(list(s.K)), Z=leer(Z), keys=keys, x=x, t=t, m=s.m, v=v, ew=ew); os.replace(datei + ".tmp.npz", datei); hist.append(t)
        if len(kn) == 0 and ew.min() > -tolf * 3: break
        if len(kn) > neup: zl = kn // s.n3; pos = np.zeros(len(kn), int); od = np.argsort(zl, kind="stable"); a = zl[od]; an = np.r_[0, np.flatnonzero(a[1:] != a[:-1]) + 1]; rk = np.arange(len(a)) - np.repeat(an, np.diff(np.r_[an, len(a)])); pos[od] = rk; g = np.flatnonzero(pos < 3); kn = kn[g][:neup]
        weg = (n_ > halten) & (x < 1e-7) & ~np.isin(keys, s.diag); keys = np.concatenate([keys[~weg], kn])
        if rd >= fest:
            neuK = []
            for b, (k, z) in enumerate(zip(s.K, Z)):
                if len(z): e, Q = np.linalg.eigh(z); g = e > tolz; neuK.append(np.hstack([k @ Q[:, g], F[b]]))
                else: neuK.append(F[b])
            s.K = neuK; s.ortho()
if __name__ == "__main__":
    m, g1, g2, rd, np_, nf_ = [int(a) for a in sys.argv[1:7]]; gt, gs = os.environ.get("GT"), os.environ.get("GS"); s = Max(m, float(sys.argv[8]), None if gt is None else int(gt), None if gs is None else int(gs)); lauf_max(s, rd, np_, nf_, sys.argv[7], (g1, g2), sys.argv[9] if len(sys.argv) > 9 else None, fest=int(os.environ.get("FEST", 0)), tolip=float(os.environ.get("TOLIP", 1e-4)), tolz=float(os.environ.get("TOLZ", 1e-4)), halten=float(os.environ.get("HALTEN", 1.0)))
