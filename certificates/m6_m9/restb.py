"""Rest mit Rand bei festem exakten Teil: C - lam - P_exakt - R >= S1 h h' + DELTA (Paare nicht optimaler Typen), cmin - lam - P_exakt(s,s) - R(s,s) - 2 a(s) >= S1 h^2 + DELTA,
[[kap,a],[a,R0]] psd, R aus Funktionen, die auf allen optimalen Typen verschwinden. kap wird minimiert.
Aufruf: q.npz start.npz aus.npz runden neue_Paare neue_Funktionen ; Umgebung AL,E0,O0,N1,S1,DELTA"""
from bordad import *
from fractions import Fraction as Fr
import rest as rst
class RB(BA):
    def __init__(s, m, teil):
        super().__init__(m, laut=False); r = s.r; s.N = [b[1] for b in kernbed(r, [[(0, int(f))] for f in s.optf])]; s.istopt = np.isin(np.arange(r.n3), s.optf); A, B = teil.tafeln(); s.P1, s.P2 = A + 2 / 3 * B, A - B / 3; s.teil = teil; s.h1, s.hf = hfkt(s)
        s.repn = r.reps[~s.istopt[r.reps]]; s.dexakt = s.exw(np.zeros(len(s.dreps), np.int32), s.dreps, s.dreps)
    def exw(s, d, f, h): o = np.empty(len(d)); lb.werte(len(o), np.ascontiguousarray(d, np.int32), np.ascontiguousarray(f, np.int32), np.ascontiguousarray(h, np.int32), np.ascontiguousarray(s.P1), np.ascontiguousarray(s.P2), o); return o
    def frei(s, k): _, f, h = s.r.aus_schluessel(k); return ~(s.istopt[f] | s.istopt[h])
    def aufnehmen(s, Kv):
        """Funktionen (Zeilen im vollen Raum) auf den neuen Raum projizieren"""
        s.K = []
        for N, V in zip(s.N, Kv): X = V @ N.T; u, sv, vt = np.linalg.svd(X, full_matrices=False); s.K.append(vt[sv > 1e-7])
        r = s.r; gr = r.B.sum(1)
        for v in (gr * (gr - 1) / 2 - s.cmin / 3, s.h1):
            E = r.F["t"][0]; co = np.linalg.lstsq(np.hstack([E, r.B - 1 / 3]), v, rcond=None)[0][:E.shape[1]]; u = s.N[0] @ co; assert np.linalg.norm(co - s.N[0].T @ u) < 1e-9 * np.linalg.norm(co); a_, b_, c_ = np.linalg.svd(np.vstack([s.K[0], u[None] / np.linalg.norm(u)]), full_matrices=False); s.K[0] = c_[b_ > 1e-7]
        s.setz()
def laufb(s, keys, runden, neup, neuf, datei, S1, DELTA, tol=1e-6, halten=1.0, tolz=1e-6, laut=False):
    r = s.r; t0 = time.time(); HH = S1 * np.outer(s.h1, s.h1)[None]; dg = np.unique(r.kanon(np.zeros(len(s.repn), np.int32), s.repn, s.repn)); keys = np.unique(np.concatenate([keys, dg])); keys = keys[s.frei(keys)]; nd = len(s.dreps); leerA = np.zeros((0, 0))
    for rd in range(runden):
        t1 = time.time(); kk = r.aus_schluessel(keys); A = np.vstack([s.zeilen(np.zeros(nd, np.int32), s.dreps, s.dreps, a=1.0), s.zeilen(*kk)]); c = np.concatenate([s.cmin - s.lam - s.dexakt - S1 * s.hf[s.dreps] ** 2 - float(os.environ.get("DD", DELTA)), r.cwert(*kk) - s.lam - s.exw(*kk) - S1 * s.hf[kk[1]] * s.hf[kk[2]] - DELTA])
        kap, Z, x, n_, y, du, stat, it = loese(s, A, c, np.zeros((0, s.D)), np.zeros(0), tol=tol, laut=laut); t2 = time.time(); K1, K2 = r.k12(s.hoch(Z)); q = r.suche(K1 + HH + s.P1, K2 + HH + s.P2, s.lam, DELTA - 1e-6, mx=5_000_000, reps=s.repn); kn, vv = r.kanon(q[1], q[2], q[3]), q[4] - DELTA; w = s.frei(kn); kn, vv = kn[w], vv[w]
        M = r.adjungiert(np.concatenate([np.zeros(nd, np.int32), kk[0]]), np.ascontiguousarray(np.concatenate([s.dreps, kk[1]]), np.int32), np.ascontiguousarray(np.concatenate([s.dreps, kk[2]]), np.int32), x); ew = []; F = []
        for b, (N, K) in enumerate(zip(s.N, s.K)):
            G = N @ M[b] @ N.T
            if b == 0: E = r.F["t"][0]; u = N @ (sum(E[r.msk[s.dreps, p]] for p in range(3)).T @ x[:nd]); G = G - np.outer(u, u)
            e, Q = np.linalg.eigh((G + G.T) / 2); ew.append(e[0]); zz = min(neuf, int((e < -1e-7).sum())); F.append(Q[:, :zz].T)
        o = np.argsort(vv, kind="stable"); kn, vv = kn[o], vv[o]; _, i = np.unique(kn, return_index=True); i = np.sort(i); kn, vv = kn[i], vv[i]; f = ~np.isin(kn, keys); kn, vv = kn[f], vv[f]
        print(f"R {rd} Paare {len(keys)} D {s.D} kap {kap:.6f} dual {du:.6f} K {kap/2:.5f} {stat} {it} | verletzt {len(kn)} kl {vv.min() if len(vv) else 0:.2e} | kl.EW {min(ew):.1e} neue Fkt {sum(len(f) for f in F)} | aktiv {(x > 1e-6).sum()} Raenge {[int((np.linalg.eigvalsh(z) > 1e-4).sum()) if len(z) else 0 for z in Z]} n {s.nb} {t2-t1:.0f}+{time.time()-t2:.0f}s ges {time.time()-t0:.0f}s", flush=True)
        leer = lambda L: np.array(L + [None], dtype=object)[:-1]; np.savez(datei + ".tmp.npz", K=leer(list(s.K)), Z=leer(Z), keys=keys, x=x, kap=kap, m=s.m, rest=1, verletzt=len(kn), kl=vv.min() if len(vv) else 0.0, ew=min(ew), S1=S1, DELTA=DELTA); os.replace(datei + ".tmp.npz", datei)
        if (len(kn) == 0 or vv.min() > -1e-5) and (min(ew) > -1e-5 or rd == runden - 1): break
        weg = (n_[nd:] > halten) & (x[nd:] < 1e-7) & ~np.isin(keys, dg); keys = np.concatenate([keys[~weg], kn[:neup]])
        if runden - rd <= 4: continue                                                       # letzte Runden: Funktionen fest, nur noch Paare
        neuK = []
        for b, (K, z) in enumerate(zip(s.K, Z)):
            zz = z[1:, 1:] if b == 0 else z
            if len(zz): e, Q = np.linalg.eigh(zz); g = e > tolz; B = np.vstack([Q[:, g].T @ K, F[b]])
            else: B = F[b]
            if b == 0 and len(zz): B = np.vstack([B, (z[0, 1:] @ K)[None] / max(1e-300, np.linalg.norm(z[0, 1:] @ K))])
            if len(B): u, sv, vt = np.linalg.svd(B, full_matrices=False); B = vt[sv > 1e-6]
            neuK.append(B)
        s.K = neuK; s.setz()
    return kap, Z, keys
if __name__ == "__main__":
    qd, start, aus, rd, neup, neuf = sys.argv[1], sys.argv[2], sys.argv[3], int(sys.argv[4]), int(sys.argv[5]), int(sys.argv[6]); z = np.load(qd); m, N = int(z["m"]), int(z["N"]); par = [Fr(os.environ[a]) for a in ("AL", "E0", "O0", "N1")]; T = rst.Teil(m, z["qi"], N, *par); s = RB(m, T); y = np.load(start, allow_pickle=True)
    if "rest" in y.files: s.K = [np.array(a, float) for a in y["K"]]; s.setz()
    else: b = BA(m, laut=False); s.aufnehmen([np.array(K, float) @ N_ for K, N_ in zip(y["K"], b.N)])
    print("m", m, "exakter Teil T", len(T.T), "S", len(T.S), "Diagonale exakt groesster Wert", s.dexakt.max(), "Start", [len(k) for k in s.K], flush=True); laufb(s, y["keys"], rd, neup, neuf, aus, float(os.environ["S1"]), float(os.environ["DELTA"]), laut=os.environ.get("IL") == "1")
