"""Newton-Schritte kleinster Norm, bis die erzwungenen Gleichungen auf Rechengenauigkeit gelten. Aufruf: ein.npz aus.npz"""
from sqpg import *
def projiziere(s, Y, w, Gam, runden=6, sigu=300.0, ziel=1e-11):
    r = s.r; kq = s.kq; Cq = r.cwert(*kq).astype(float); ku = tuple(a[s.unab] for a in kq); Cu = Cq[s.unab]; l0 = s.l0
    ws = lambda w, k: (w[s.bnr[k[1]]] + w[s.bnr[k[2]]]) / 2
    for it in range(runden):
        K = s.tab(s.eo(Y)); ga = ws(w, kq) * (Cq - l0) - s.wert(kq, K); fe = np.abs(ga).max(); print("  Newton", it, "groesste Abweichung", f"{fe:.2e}", flush=True)
        if fe < ziel: break
        g = ga[s.unab]; S = np.zeros((len(g), len(g))); Js = []
        for b in range(len(Y)): J = s.jac(b, ku, Y[b], np.eye(Y[b].shape[0])).astype(np.float64); S += J @ J.T; Js.append(J)
        J1 = np.zeros((len(g), s.nw)); i = np.arange(len(g))
        for f in (ku[1], ku[2]): p = s.wpos[s.bnr[f]]; q = p >= 0; np.add.at(J1, (i[q], p[q]), (Cu[q] - l0) / 2)
        S += J1 @ J1.T / sigu; x = np.linalg.lstsq(S, g, rcond=1e-13)[0]; Y = [y + (J.T @ x).reshape(y.shape) for y, J in zip(Y, Js)]; dw = -J1.T @ x / sigu; w = w.copy(); w[s.frei] += dw
        print("     |dY|", np.sqrt(sum(((J.T @ x) ** 2).sum() for J in Js)), "|dw| max", np.abs(dw).max())
    return Y, w
def abstand(s, Y, w, Gam):
    """kleinster Wert ausserhalb der erzwungenen Paare"""
    K = s.tab(s.eo(Y)); r = s.r; nr = len(r.reps); schw = 0.0005
    q = s.suchg(K[0], K[1], w, Gam, Gam, 0.002); kn, vv = r.kanon(q[1], q[2], q[3]), q[4]; g = ~np.isin(kn, s.nk); kn, vv = kn[g], vv[g]; k, i = np.unique(kn, return_index=True); return vv.min(initial=9), k, vv[i]
if __name__ == "__main__":
    z = np.load(sys.argv[1], allow_pickle=True); s = FaceG(8, 7 / 3); Y = laden(s, z, 0.0); w = np.array(z["w"], float); print("w optimal", w[np.setdiff1d(np.arange(len(w)), s.gi)]); w[np.setdiff1d(np.arange(len(w)), s.gi)] = 1.0; Gam = np.array(z["Gam"], float); print("t alt", z["t"], "Raenge", [y.shape[1] for y in Y])
    a, k, v = abstand(s, Y, w, Gam); print("Abstand vorher", a, "Paare unter 0.002:", len(k))
    Y, w = projiziere(s, Y, w, Gam); a, k, v = abstand(s, Y, w, Gam); print("Abstand nachher", a, np.sort(v)[:5]); leer = lambda L: np.array(L + [None], dtype=object)[:-1]
    np.savez(sys.argv[2], Y=leer(Y), F=leer([u @ y for u, y in zip(s.U, Y)]), Gam=Gam, gi=s.gi, t=a, lam=s.l0, w=w, keys=k, x=np.ones(len(k)), y=np.zeros(len(s.unab)), m=8, fe=0.0)
