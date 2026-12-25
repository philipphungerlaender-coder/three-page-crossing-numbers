"""Phase B: exakte Werte auf den 48 Sondertypen fest (g.pkl), P = C H^-1 C' + R mit R = 0 auf den Traegern. Alle uebrigen vertraeglichen Paare N >= Abstand.
Aufruf: g.pkl a.npz|b.npz aus.npz tab band schritte schwelle"""
from nlsa import *
import pickle
class NlsB:
    def __init__(s, f, d, datei, thr):
        s.f = f; s.d = d; n = f.n; s.D = np.diag(f.G).copy(); s.Dh = np.sqrt(s.D); s.Phi = f.Phi; so = s.so = np.array(d["sonder"]); s.tr = np.array(d["tr"]); H = np.array(d["H"], float) / d["E"]; s.Lg = np.linalg.cholesky(H); s.zs = np.linalg.solve(s.Lg, np.array([[float(x) for x in d["hh"][int(i)]] for i in so]).T / d["E"]).T; s.us = np.array([d["U"][int(i)] / 2 ** d["ub"] for i in so])
        Fs = np.asarray(f.Phi[so].todense()) / s.Dh; Ft = np.asarray(f.Phi[s.tr].todense()) / s.Dh; U1, S1, V1 = np.linalg.svd(Fs, full_matrices=False); k = S1 > 1e-9 * S1.max(); s.Qs = V1[k].T; s.Fsp = (V1[k].T / S1[k]) @ U1[:, k].T; s.Qt = np.linalg.qr(Ft.T)[0]; a = np.load(datei)
        if "Tr" in a: Tc, Tr, s.u = a["Tc"], a["Tr"], a["u"].copy()
        else:
            T = a["T"]; s.u = a["u"].copy(); Z = f.Phi @ T; B = np.array(d["B14"], float); C14 = T @ Z[s.tr].T; Ch = C14 @ np.linalg.pinv(B); Tc = np.linalg.solve(s.Lg, Ch.T).T * s.Dh[:, None]; ist = Fs @ Tc; Tc = Tc + s.Fsp @ (s.zs - ist); print("Korrektur auf den Sondertypen", np.abs(s.zs - ist).max()); W = T * s.Dh[:, None]; S_ = W @ W.T - Tc @ Tc.T; S_ = S_ - s.Qt @ (s.Qt.T @ S_); S_ = S_ - (S_ @ s.Qt) @ s.Qt.T; w, V = np.linalg.eigh((S_ + S_.T) / 2); k = w > thr; print("Rest: groesste", w[-3:].round(1), "ueber Schwelle", k.sum(), "verworfen", w[(w > 0) & ~k].sum(), w[w < 0].sum()); Tr = V[:, k] * np.sqrt(w[k]) / s.Dh[:, None]; Tc = Tc / s.Dh[:, None]
        s.u[so] = s.us; s.nc = 10; s.T = np.hstack([Tc, Tr]); s.r = s.T.shape[1]; s.v = f.vf; s.frei = np.ones(n, np.float32); s.frei[so] = 0; s.kn = f.Kn.copy(); s.Qsf, s.Qtf = s.Qs.astype(np.float32), s.Qt.astype(np.float32); print("Abweichung auf den Sondertypen", np.abs((f.Phi @ s.T)[so][:, :10] - s.zs).max(), "Rest auf den Traegern", np.abs((f.Phi @ s.T)[s.tr][:, 10:]).max())
        for i in s.tr:
            for j in so: a_, b_ = min(i, j), max(i, j); s.kn[f.anf[a_] + b_ - a_] |= 64
    def kuerzen(s, k):
        """nur die k groessten Richtungen des Rests behalten"""
        W = s.T[:, s.nc:] * s.Dh[:, None]; U, S, _ = np.linalg.svd(W, full_matrices=False); print("Kuerzen auf", k, "Eigenwerte an der Grenze", (S[k - 1:k + 2] ** 2).round(2)); s.T = np.hstack([s.T[:, :s.nc], U[:, :k] * S[:k] / s.Dh[:, None]]); s.r = s.T.shape[1]
    def pj(s, X): X[:, :s.nc] -= s.Qsf @ (s.Qsf.T @ X[:, :s.nc]); X[:, s.nc:] -= s.Qtf @ (s.Qtf.T @ X[:, s.nc:]); return X
    def liste(s, r, band, mx=8_000_000):
        f = s.f; S = np.ascontiguousarray(s.T @ s.T.T, dtype=np.float32); oi, oj, on = np.empty(mx, np.int32), np.empty(mx, np.int32), np.empty(mx, np.float32); kn = np.zeros(4); m = lb.paare(f.n, f.q, s.kn, *f.s, S, s.u.astype(np.float32), s.v, lam, *r, band, mx, oi, oj, on, kn)
        assert m <= mx, m; return oi[:m].copy(), oj[:m].copy(), on[:m].copy(), kn
    def schritt(s, r, band, delta, cgmax, inn, ku=1.0, aus=False):
        f = s.f; t0 = time.time(); i, j, N, kn = s.liste(r, band); t1 = time.time(); b = r[1].reshape(4, 4)[r[0][i], r[0][j]] - N; Z = np.ascontiguousarray((s.Phi @ s.T).astype(np.float32)); Dh = s.Dh.astype(np.float32); PhiT = s.Phi.T.tocsr().astype(np.float32); Phi = s.Phi.astype(np.float32); R_ = s.r; fr = s.frei * np.float32(ku); dl = np.float32(delta)
        def JTy(ii, jj, y): G = np.zeros((f.n, R_), np.float32); g = np.zeros(f.n, np.float32); lb.JT(len(y), f.n, R_, ii, jj, Z, s.v, y, G, g); return s.pj(np.asarray(PhiT @ G) / Dh[:, None]), g * fr
        def Jx(ii, jj, X, g): dZ = np.ascontiguousarray(Phi @ (X / Dh[:, None]), dtype=np.float32); o = np.zeros(len(ii), np.float32); lb.J(len(ii), R_, ii, jj, Z, s.v, dZ, np.ascontiguousarray(g * fr, dtype=np.float32), o); return o
        y = np.zeros(len(b), np.float32); akt = b > 0; ges = 0; X = np.zeros_like(s.T, np.float32); g = np.zeros(f.n, np.float32)
        for l in range(inn if akt.any() else 0):
            ii, jj, ba = i[akt], j[akt], b[akt]; ya = np.maximum(y[akt], 0); X, g = JTy(ii, jj, ya); res = ba - Jx(ii, jj, X, g) - dl * ya; p = res.copy(); rr = float(res @ res); r0 = float(ba @ ba); c = 0
            for c in range(cgmax):
                if rr < 1e-6 * r0: break
                X, g = JTy(ii, jj, p); Ap = Jx(ii, jj, X, g) + dl * p; al = rr / float(p @ Ap); ya = ya + np.float32(al) * p; res -= np.float32(al) * Ap; rn = float(res @ res); p = res + np.float32(rn / rr) * p; rr = rn
            ges += c + 1; y[:] = 0; y[akt] = ya; X, g = JTy(ii, jj, ya); dd = b - Jx(i, j, X, g); neu = np.where(akt, y > 0, dd > 0); wechsel = int((neu != akt).sum()); viol = float(np.maximum(dd[~akt], 0).max(initial=0))
            if aus: print(f"      innen {l}: aktiv {akt.sum()} CG {c+1} Rest {(rr/r0)**.5:.1e} Wechsel {wechsel} max d {np.abs(dd[akt]).max():.2e} viol {viol:.2e}", flush=True)
            if wechsel <= 0.002 * akt.sum() or l == inn - 1: break
            akt = neu
        s.dT = X / Dh[:, None]; s.du = g * fr; return dict(kl=kn[0], neg=int(kn[1]), nah=len(b), akt=int((b > 0).sum()), fehl=float(np.sqrt((np.maximum(b, 0) ** 2).sum())), fmax=float(b.max(initial=-1)), t=time.time() - t0, tp=t1 - t0, cg=ges, dT=float(np.sqrt((X.astype(float) ** 2).sum())), du=float(np.abs(s.du).max()))
    def gehe(s, a): s.T = s.T + a * s.dT; o = s.frei > 0; s.u[o] = np.clip(s.u[o] + a * s.du[o], -0.9, 1.5)
    def sichern(s, datei): np.savez(datei + ".tmp.npz", Tc=s.T[:, :s.nc], Tr=s.T[:, s.nc:], u=s.u); os.replace(datei + ".tmp.npz", datei)
if __name__ == "__main__":
    g, ein, aus, tab, band, nz, thr = sys.argv[1], sys.argv[2], sys.argv[3], sys.argv[4], float(sys.argv[5]), int(sys.argv[6]), float(sys.argv[7]); f = Fall(); d = pickle.load(open(g, "rb")); s = NlsB(f, d, ein, thr); r = klassen(f, tab); t0 = time.time(); delta = float(os.environ.get("DELTA", 1e-2))
    if "RANG" in os.environ: s.kuerzen(int(os.environ["RANG"]))
    print("Rang", s.r, "Abstaende\n", r[1].reshape(4, 4), flush=True)
    for it in range(nz):
        k = s.schritt(r, band, delta, int(os.environ.get("CG", 300)), int(os.environ.get("INN", 12)), aus=it < 1); s.gehe(1.0); print(f"it {it} {time.time()-t0:.0f}s kl.N {k['kl']:.2e} neg {k['neg']} nah {k['nah']} aktiv {k['akt']} |b+| {k['fehl']:.3e} max {k['fmax']:.1e} |dT| {k['dT']:.2e} max du {k['du']:.1e} CG {k['cg']} ({k['tp']:.1f}s+{k['t']-k['tp']:.1f}s)", flush=True)
        if k["fmax"] < 1e-5: break
    s.sichern(aus)
