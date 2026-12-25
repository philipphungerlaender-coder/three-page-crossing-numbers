"""Phase A, Newton-Verfahren mit niedrigem Rang: P = Z Z' mit Z x_j = 0, u.x_j = 0, Nullpaare als Gleichungen, alle uebrigen vertraeglichen Paare N >= rand.
Aufruf: zustand.npz|start.npz aus.npz rand randK band schritte schwelle"""
from kern import *
fl = np.ctypeslib.ndpointer(np.float32, flags="C"); il = np.ctypeslib.ndpointer(np.int32, flags="C"); lb = ctypes.CDLL(os.path.join(HIER, "libnls2.so")); L_ = ctypes.c_long; DGL = float(os.environ.get('DGL', 1e-5))
lb.paare.argtypes = [I_, I_, u8, i32, i32, i32, fl, fl, fl, F_, il, fl, F_, L_, il, il, fl, f64]; lb.paare.restype = L_
lb.J.argtypes = [L_, I_, il, il, fl, fl, fl, fl, fl]; lb.JT.argtypes = [L_, I_, I_, il, il, fl, fl, fl, fl, fl]
class NlsA:
    def __init__(s, f, datei, thr):
        s.f = f; n, q = f.n, f.q; s.D = np.diag(f.G).copy(); s.Dh = np.sqrt(s.D); s.Phi = f.Phi; a = np.load(datei); Fx = (f.Phi.T @ f.X.T) / s.Dh[:, None]; s.Qx = np.linalg.qr(Fx)[0]; s.Ux = np.linalg.qr(f.X.T)[0]
        if "T" in a: s.T, s.u = a["T"], a["u"]
        else: Kw = a["Kw"] * s.Dh[:, None]; Kw = Kw - s.Qx @ (s.Qx.T @ Kw); w, V = np.linalg.eigh(Kw @ Kw.T); k = w > thr; print("Eigenwerte ueber Schwelle", k.sum(), "groesste", w[-3:], "verworfen", w[~k].sum()); s.T = V[:, k] * np.sqrt(w[k]) / s.Dh[:, None]; s.u = a["u"]
        s.r = s.T.shape[1]; s.v = f.vf; s.nI, s.nJ = f.paare[:, 0].astype(np.int32), f.paare[:, 1].astype(np.int32); s.Cn = np.array([int(f.Kn[f.anf[i] + j - i]) & 31 for i, j in f.paare]) - lam; s.Qxf = s.Qx.astype(np.float32); s.Uxf = s.Ux.astype(np.float32); s.um = np.ones(n, np.float32)
    def pj(s, X): return X - s.Qxf @ (s.Qxf.T @ X)
    def liste(s, r, band, mx=8_000_000):
        f = s.f; S = np.ascontiguousarray(s.T @ s.T.T, dtype=np.float32); oi, oj, on = np.empty(mx, np.int32), np.empty(mx, np.int32), np.empty(mx, np.float32); kn = np.zeros(4); m = lb.paare(f.n, f.q, f.Kn, *f.s, S, s.u.astype(np.float32), s.v, lam, *r, band, mx, oi, oj, on, kn)
        assert m <= mx, m; return oi[:m].copy(), oj[:m].copy(), on[:m].copy(), kn
    def schritt(s, r, band, delta, cgmax, inn, ku=1.0, aus=False):
        f = s.f; t0 = time.time(); i, j, N, kn = s.liste(r, band); t1 = time.time(); Zd = s.Phi @ s.T; Nn = s.Cn + (f.v[s.nI] * s.u[s.nJ] + f.v[s.nJ] * s.u[s.nI]) / 2 - (Zd[s.nI] * Zd[s.nJ]).sum(1); ng = len(Nn)
        b = np.concatenate([-Nn.astype(np.float32), r[1].reshape(4, 4)[r[0][i], r[0][j]] - N]); i = np.concatenate([s.nI, i]); j = np.concatenate([s.nJ, j]); gl = np.zeros(len(b), bool); gl[:ng] = True; Z = np.ascontiguousarray(Zd.astype(np.float32)); Dh = s.Dh.astype(np.float32); PhiT = s.Phi.T.tocsr().astype(np.float32); Phi = s.Phi.astype(np.float32); R_ = s.r
        def JTy(ii, jj, y): G = np.zeros((f.n, R_), np.float32); g = np.zeros(f.n, np.float32); lb.JT(len(y), f.n, R_, ii, jj, Z, s.v, y, G, g); return s.pj(np.asarray(PhiT @ G) / Dh[:, None]), (g - s.Uxf @ (s.Uxf.T @ g)) * np.float32(ku) * s.um
        def Jx(ii, jj, X, g): dZ = np.ascontiguousarray(Phi @ (X / Dh[:, None]), dtype=np.float32); o = np.zeros(len(ii), np.float32); g2 = g * np.float32(ku); g2 = (g2 - s.Uxf @ (s.Uxf.T @ g2)) * s.um; lb.J(len(ii), R_, ii, jj, Z, s.v, dZ, np.ascontiguousarray(g2, dtype=np.float32), o); return o
        y = np.zeros(len(b), np.float32); akt = gl | (b > 0); ges = 0; dv = np.where(gl, np.float32(DGL), np.float32(delta)).astype(np.float32)
        for l in range(inn):
            ii, jj, ba, dl = i[akt], j[akt], b[akt], dv[akt]; ya = np.where(gl[akt], y[akt], np.maximum(y[akt], 0)).astype(np.float32); X, g = JTy(ii, jj, ya); res = ba - Jx(ii, jj, X, g) - dl * ya; p = res.copy(); rr = float(res @ res); r0 = float(ba @ ba)
            for c in range(cgmax):
                if rr < 1e-8 * r0: break
                X, g = JTy(ii, jj, p); Ap = Jx(ii, jj, X, g) + dl * p; al = rr / float(p @ Ap); ya = ya + np.float32(al) * p; res -= np.float32(al) * Ap; rn = float(res @ res); p = res + np.float32(rn / rr) * p; rr = rn
            ges += c + 1; y[:] = 0; y[akt] = ya; X, g = JTy(ii, jj, ya); dd = b - Jx(i, j, X, g); neu = gl | np.where(akt, y > 0, dd > 0); wechsel = int((neu != akt).sum()); viol = float(np.maximum(dd[~akt], 0).max(initial=0))
            if aus: print(f"      innen {l}: aktiv {akt.sum()} CG {c+1} Rest {(rr/r0)**.5:.1e} Wechsel {wechsel} max d {np.abs(dd[akt]).max():.2e} viol {viol:.2e}", flush=True)
            if wechsel <= 0.002 * akt.sum() or l == inn - 1: break
            akt = neu
        s.dT = X / Dh[:, None]; g2 = g * np.float32(ku); s.du = (g2 - s.Uxf @ (s.Uxf.T @ g2)) * s.um; return dict(kl=kn[0], neg=int(kn[1]), nah=len(b) - ng, akt=int((b[ng:] > 0).sum()), fehl=float(np.sqrt((np.maximum(b[ng:], 0) ** 2).sum())), null=float(np.abs(Nn).max()), t=time.time() - t0, tp=t1 - t0, cg=ges, dT=float(np.sqrt((X.astype(float) ** 2).sum())), du=float(np.abs(s.du).max()))
    def gehe(s, a): s.T = s.T + a * s.dT; s.u = s.u + a * s.du; o = np.ones(s.f.n, bool); o[s.f.tr] = False; s.u[o] = np.clip(s.u[o], -0.9, 1.5)
    def sichern(s, datei): np.savez(datei + ".tmp.npz", T=s.T, u=s.u, S_=s.f.S_, ben=s.f.ben, Kw=s.T); os.replace(datei + ".tmp.npz", datei)
NAH = ('6:1120012', '6:1120020', '6:1120022', '6:1120010', '5:0122110', '5:0122010', '5:0122120', '5:0122020')
def klassen(f, tab):
    """Klassen: 0 allgemein, 1 Traeger, 2 nah, 3 Nulltyp; tab = Text mit den Mindestabstaenden 00,01,02,03,11,12,13,22,23,33"""
    t = [float(x) for x in tab.split(",")]; T = np.zeros((4, 4), np.float32); T[np.triu_indices(4)] = t; T = np.maximum(T, T.T); c = np.zeros(f.n, np.int32)
    for q1, q2 in f.null: c[q2] = 3
    c[f.tr] = 1; c[[int(np.flatnonzero(f.S_ == nr(x))[0]) for x in NAH]] = 2; return c, np.ascontiguousarray(T.reshape(-1))
if __name__ == "__main__":
    ein, aus, tab, band, nz, thr = sys.argv[1], sys.argv[2], sys.argv[3], float(sys.argv[4]), int(sys.argv[5]), float(sys.argv[6]); f = Fall(); s = NlsA(f, ein, thr); r = klassen(f, tab); t0 = time.time(); delta = float(os.environ.get("DELTA", 1e-2))
    if "UB" in os.environ:                                                                     # u auf den Traegern auf das Gitter 2^-ub legen und festhalten
        from gitter import *
        Du = 2 ** int(os.environ["UB"]); tr = [int(x) for x in f.tr]; Xg = f.BX[:, f.S_].astype(int); M, _ = kern([[int(Xg[j, i]) for i in tr] for j in range(4)]); M = Naechster(M, np.eye(14)); U14, ab = M.punkt([0] * 14, s.u[tr] * Du); print("u auf den Traegern gerundet, Abweichung", ab / Du); s.u[tr] = np.array(U14, float) / Du; s.um[tr] = 0
    print("Rang", s.r, "Abstaende\n", r[1].reshape(4, 4), flush=True)
    for it in range(nz):
        k = s.schritt(r, band, delta, int(os.environ.get("CG", 300)), int(os.environ.get("INN", 12)), aus=it < 1); s.gehe(1.0); print(f"it {it} {time.time()-t0:.0f}s kl.N {k['kl']:.2e} Null {k['null']:.1e} neg {k['neg']} nah {k['nah']} aktiv {k['akt']} |b+| {k['fehl']:.3e} |dT| {k['dT']:.2e} max du {k['du']:.1e} CG {k['cg']} ({k['tp']:.1f}s+{k['t']-k['tp']:.1f}s)", flush=True)
        if it % 10 == 9: s.sichern(aus)
        if (k["akt"] == 0 or k["fehl"] < 1e-5) and k["null"] < 2e-6: break
    s.sichern(aus)
