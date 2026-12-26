"""Relaxation fuer Listen ohne optimales Tripel: C - mu W - c2 (beta_s + a)(beta_t + a) >= 7/3 + P. beta = Selbstkosten - 7."""
import sys, os

os.environ.setdefault("OMP_NUM_THREADS", "2")
from sqp import *
import rel as relmod
import wterm
class RelV(relmod.Rel):
    mu = 0.0; c2 = 0.0; a = 0.5
    def vorb(s):
        g = s.B.sum(1); s.h = g * (g - 1) / 2 - 7 / 3; s.hb = s.h + s.a / 3; s.K0 = s.c2 * np.outer(s.hb, s.hb); s.bt = s.hb[s.msk].sum(1)     # bt = beta + a je Folge
    def cwert(s, d, fs, ft):
        d, fs, ft = np.asarray(d), np.asarray(fs), np.asarray(ft); return super().cwert(d, fs, ft) - s.mu * wterm.W(d, fs, ft) - s.c2 * s.bt[fs] * s.bt[ft]
    def suche(s, K1, K2, lam, schw, mx=20_000_000, reps=None):
        K1 = K1 + s.K0[None]; K2 = K2 + s.K0[None]
        reps = s.reps if reps is None else reps; n, a, b, c, v, mi, ar = super().suche(K1, K2, lam, schw, mx, reps)
        ist = np.isin(reps, wterm.OPT); idx = np.flatnonzero(ist); nr = len(reps); weg = np.isin(b, wterm.OPT); voll = n >= mx
        A, B_, C_, V = [a[~weg]], [b[~weg]], [c[~weg]], [v[~weg]]; al = np.arange(s.n3); mi = mi.copy(); ar = ar.copy()
        for d in range(s.nd):
            R1 = s.c[d] - K1[d]; H = K2[d]
            for i in idx:
                f = int(reps[i]); S = s.msk[f]; val = np.zeros(s.n3)
                for p in range(3):
                    r = R1[S[p]] - H[S[(p + 1) % 3]] - H[S[(p + 2) % 3]]; val += r[s.msk[:, p]]
                val = val - lam - s.mu * wterm.W(np.full(s.n3, d), np.full(s.n3, f), al)
                z = d * nr + i; j = int(np.argmin(val)); mi[z] = val[j]; ar[z] = j; q = np.flatnonzero(val < schw)
                A.append(np.full(len(q), d, np.int32)); B_.append(np.full(len(q), f, np.int32)); C_.append(q.astype(np.int32)); V.append(val[q].astype(np.float32))
        A, B_, C_, V = map(np.concatenate, (A, B_, C_, V))
        return (n if voll else len(A)), A, B_, C_, V, mi, ar
def mit(s, mu, c2, a): s.r.__class__ = RelV; s.r.mu, s.r.c2, s.r.a = mu, c2, a; s.r.vorb(); return s
def kuerze(Y, r):
    aus = []
    for y in Y: u, sv, _ = np.linalg.svd(y, full_matrices=False); aus.append(u[:, :r] * sv[:r])
    return aus
if __name__ == "__main__":
    # Aufruf: datei sekunden schaetz start.npz mu c2 a [rang]
    datei, sek, sch, start, mu, c2, a = sys.argv[1], float(sys.argv[2]), float(sys.argv[3]), sys.argv[4], float(sys.argv[5]), float(sys.argv[6]), float(sys.argv[7])
    s = mit(Sqp(8, sch), mu, c2, a); z = np.load(start, allow_pickle=True); Y, lam = ladeY(s, z)
    if len(sys.argv) > 8: Y = kuerze(Y, int(sys.argv[8]))
    print("n0 =", 1 / (4 * a * c2), flush=True)
    lauf_sqp(s, datei, sek, Y, lam, np.maximum(z["x"], 0) if "x" in z else None, z["keys"] if "keys" in z else None, ne=int(os.environ.get("NE", 2500)), sigma=float(os.environ.get("SIG", 3e-1)), rmax=int(os.environ.get("RMAX", 40)), pool=int(os.environ.get("POOL", 8)))
