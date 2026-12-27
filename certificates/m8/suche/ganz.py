"""Ganzzahliger Abstieg: einzelne Eintraege um 1 aendern, bis die Strafe verschwindet.  Aufruf: ganz.py r.pkl ziel.pkl rand sekunden"""
import sys
from straf3 import *
lh = ctypes.CDLL(os.path.join(os.path.dirname(os.path.abspath(__file__)), "paarh.so"))
class G(St):
    def wert(s, U, mu, rand):
        """Strafe, Ableitung nach U und Diagonale der zweiten Ableitung auf der geladenen Menge"""
        P = s.P_(U, s.x, s.y); q = s.q(U, mu); z = (q[s.i] + q[s.oy]) / 2; a = s.c - s.w @ mu - P; f = 0.0; Gs = 0; Gq = 0; akt = 0; s.mi = 9.0
        for t, w in zip(s.t, s.w_): S = a - (z - LIN) * t - w; d = np.maximum(rand - S, 0); f += float(d @ d); Gs = Gs + 2 * d; Gq = Gq + d * t; akt = akt + (d > 0) * 2.0; s.mi = min(s.mi, float(S.min()))
        return f, Gs, Gq, akt
    def abl(s, U, Gs, Gq, akt):
        wo = np.bincount(s.i, Gq, NR) + np.bincount(s.oy, Gq, NR); dU = np.empty_like(U); o = np.flatnonzero(Gs)
        lp.pgradd(ctypes.c_long(len(o) + NR), ptr(np.concatenate([s.x[o], s.rx])), ptr(np.concatenate([s.y[o], s.rx])), ptr(np.concatenate([Gs[o], wo])), H, ptr(BT), ctypes.c_long(NT), s.Kb, ptr(U), ptr(dU))
        h = np.zeros_like(U); lh.phess(ctypes.c_long(len(o)), ptr(np.ascontiguousarray(s.x[o])), ptr(np.ascontiguousarray(s.y[o])), ptr(np.ascontiguousarray(akt[o])), H, ptr(BT), s.Kb, ptr(U), ptr(h)); return dU, h
def abstieg(r, rand, zeit, laut=True, saat=0):
    V = r["V"].astype(np.float64); S = r["S"]; Kb = V.shape[1]; s = G(r["st"], r["kap"], Kb); mu = np.array(r["mu"], float); o = 2 ** (r["bits"] - 1); t0 = time.time(); rng = np.random.default_rng(saat); n1 = r["st"][0][0]; runde = 0
    while True:
        U = np.ascontiguousarray(V / S); i, y, g, mi, vl, vr, f0 = s.menge(U, mu, rand, 0.03, 400000); s.lade(i, y)
        if laut: print("Runde %d kleinster Schlupf %.5f (E %.2f) verletzt %d unter Rand %d Strafe %.3g Paare %d %.0f s" % (runde, mi, mi * n1 * (n1 - 1) / 2, vl, vr, f0, len(i), time.time() - t0), flush=True)
        if vr == 0 or time.time() - t0 > zeit: break
        runde += 1; f, Gs, Gq, akt = s.wert(U, mu, rand); K = 256; fehl = 0
        for it in range(400):
            dU, h = s.abl(U, Gs, Gq, akt); d = dU.ravel() / S; hh = h.ravel() / S ** 2 / 2; vor = -np.sign(d); ge = -np.abs(d) + hh; v = V.ravel(); ge[(v + vor > o - 1) | (v + vor < -o)] = 0; ge = ge * rng.uniform(0.5, 1, len(ge)); c = np.argpartition(ge, 2000)[:2000]; c = c[np.argsort(ge[c])]; c = c[ge[c] < 0]; ok = False
            if len(c) == 0: break
            while K >= 1:
                w = c[:K]; vn = v.copy(); vn[w] += vor[w]; Un = np.ascontiguousarray((vn / S).reshape(V.shape)); fn, G2, G3, a2 = s.wert(Un, mu, rand)
                if fn < f: ok = True; break
                K //= 2
            if not ok:
                fehl += 1; K = 8
                if fehl > 20: break
                continue
            V = vn.reshape(V.shape); U, f, Gs, Gq, akt = Un, fn, G2, G3, a2; K = min(2 * K, 1000)
            if f == 0: break
            if time.time() - t0 > zeit: break
        if laut: print("    %d Schritte, Strafe %.3g, kleinster Schlupf %.5f, K %d" % (it + 1, f, s.mi, K), flush=True)
    return dict(r, V=V.astype(np.int32), mi=mi)
if __name__ == "__main__":
    r = pickle.load(open(sys.argv[1], "rb")); r = abstieg(r, float(sys.argv[3]), float(sys.argv[4])); pickle.dump(r, open(sys.argv[2], "wb"))
