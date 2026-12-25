"""Phase C: ganzzahliger Anteil P_c fest (w.pkl), nur R (Null auf den Traegern) und u auf den uebrigen Typen beweglich.
Aufruf: g.pkl w.pkl start.npz aus.npz tab band schritte schwelle   (Umgebung RANG, DELTA, CG, INN)"""
from nlsb import *
class NlsC(NlsB):
    def __init__(s, f, d, w, datei, thr):
        s.f = f; s.d = d; s.w = w; n = f.n; s.D = np.diag(f.G).copy(); s.Dh = np.sqrt(s.D); s.Phi = f.Phi; so = s.so = np.array(d["sonder"]); s.tr = np.array(d["tr"]); Ft = np.asarray(f.Phi[s.tr].todense()) / s.Dh; s.Qt = np.linalg.qr(Ft.T)[0]; s.Qtf = s.Qt.astype(np.float32); a = np.load(datei); s.Tf = np.array(w["tab"], float).T * w["gew"]; s.Sfix = s.Tf @ s.Tf.T; s.T = a["Tr"].copy(); s.u = a["u"].copy(); s.u[so] = [d["U"][int(i)] / 2 ** d["ub"] for i in so]; s.r = s.T.shape[1]; s.nc = 0; s.v = f.vf; s.frei = np.ones(n, np.float32); s.frei[so] = 0; s.kn = f.Kn.copy()
        for i in s.tr:
            for j in so: a_, b_ = min(i, j), max(i, j); s.kn[f.anf[a_] + b_ - a_] |= 64
    def pj(s, X): return X - s.Qtf @ (s.Qtf.T @ X)
    def liste(s, r, band, mx=8_000_000):
        f = s.f; S = np.ascontiguousarray(s.Sfix + s.T @ s.T.T, dtype=np.float32); oi, oj, on = np.empty(mx, np.int32), np.empty(mx, np.int32), np.empty(mx, np.float32); kn = np.zeros(4); m = lb.paare(f.n, f.q, s.kn, *f.s, S, s.u.astype(np.float32), s.v, lam, *r, band, mx, oi, oj, on, kn)
        assert m <= mx, m; return oi[:m].copy(), oj[:m].copy(), on[:m].copy(), kn
    def sichern(s, datei): np.savez(datei + ".tmp.npz", Tr=s.T, u=s.u); os.replace(datei + ".tmp.npz", datei)
if __name__ == "__main__":
    g, wd, ein, aus, tab, band, nz, thr = sys.argv[1], sys.argv[2], sys.argv[3], sys.argv[4], sys.argv[5], float(sys.argv[6]), int(sys.argv[7]), float(sys.argv[8]); f = Fall(); d = pickle.load(open(g, "rb")); w = pickle.load(open(wd, "rb")); s = NlsC(f, d, w, ein, thr); r = klassen(f, tab); t0 = time.time(); delta = float(os.environ.get("DELTA", 1e-2))
    if "RANG" in os.environ: s.kuerzen(int(os.environ["RANG"]))
    print("Rang R", s.r, "Abstaende\n", r[1].reshape(4, 4), flush=True)
    for it in range(nz):
        k = s.schritt(r, band, delta, int(os.environ.get("CG", 300)), int(os.environ.get("INN", 12)), aus=it < 1); s.gehe(1.0); print(f"it {it} {time.time()-t0:.0f}s kl.N {k['kl']:.2e} neg {k['neg']} nah {k['nah']} aktiv {k['akt']} |b+| {k['fehl']:.3e} max {k['fmax']:.1e} |dT| {k['dT']:.2e} max du {k['du']:.1e} CG {k['cg']} ({k['tp']:.1f}s+{k['t']-k['tp']:.1f}s)", flush=True)
        if k["fmax"] < 1e-5: break
    s.sichern(aus)
