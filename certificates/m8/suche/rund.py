"""Ganzzahliges Runden: U*S wird schrittweise festgelegt, die uebrigen Werte werden jeweils nachgezogen.  Aufruf: rund.py start.pkl bits ziel.pkl [rand]"""
import sys
from straf3 import *
def runden(e, bits, rand, innen=60, anteil=0.5, laut=True, saat=0):
    st, kap = e["st"], e["kap"]; U = np.ascontiguousarray(e["U"].astype(np.float64)); Kb = U.shape[1]; s = St(st, kap, Kb); mu = np.array(e["mu"], float); W = len(mu); o = 2 ** (bits - 1); S = (o - 1.5) / np.abs(U).max(); rng = np.random.default_rng(saat); frei = np.ones(U.size, bool); V = U.ravel() * S; t0 = time.time(); stufe = 0; n1 = st[0][0]
    grenze = float(os.environ.get("GRENZE", 0.12)); key = None
    while True:
        r = np.round(V); f = np.flatnonzero(frei)
        if len(f) > 400: w = rng.choice(f, int(len(f) * anteil), replace=False)
        else: w = f
        V[w] = np.clip(r[w], -o, o - 1); frei[w] = False; stufe += 1; Un = np.ascontiguousarray((V / S).reshape(NT, Kb)); i, y, g, mi, vl, vr, f0 = s.menge(Un, mu, rand, grenze, 400000)
        if laut: print("Stufe %d frei %d kleinster Schlupf %.5f (E %.2f) verletzt %d unter Rand %d Strafe %.3g %.0f s" % (stufe, frei.sum(), mi, mi * n1 * (n1 - 1) / 2, vl, vr, f0, time.time() - t0), flush=True)
        if not frei.any(): break
        for wd in range(6):
            s.lade(i, y); idx = np.flatnonzero(frei); basis = V.copy()
            def fun(z): q = basis.copy(); q[idx] = z * S; ff, dU, dm = s.f(np.ascontiguousarray((q / S).reshape(NT, Kb)), mu, rand); return ff, dU.ravel()[idx]
            z, hi = lbfgs(fun, V[idx] / S, innen); V[idx] = z * S; Un = np.ascontiguousarray((V / S).reshape(NT, Kb)); i, y, g, mi, vl, vr, f0 = s.menge(Un, mu, rand, grenze, 400000)
            if f0 < 1e-9 * max(1, len(idx) / 1000): break
        if laut: print("     nachgezogen (%d): kleinster Schlupf %.5f, verletzt %d, unter Rand %d, Strafe %.3g, max %.0f, %.0f s" % (wd + 1, mi, vl, vr, f0, np.abs(V).max(), time.time() - t0), flush=True)
    return dict(V=V.reshape(NT, Kb).astype(np.int32), S=S, mu=mu, st=st, kap=kap, bits=bits, mi=mi, n=n1, m=m)
if __name__ == "__main__":
    e = pickle.load(open(sys.argv[1], "rb")); rand = float(sys.argv[4]) if len(sys.argv) > 4 else e["rand"]; r = runden(e, int(sys.argv[2]), rand); pickle.dump(r, open(sys.argv[3], "wb"))
