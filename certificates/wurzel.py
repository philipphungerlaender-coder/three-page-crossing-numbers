"""Wurzelrelaxation mit X[s,t] = 0 fuer unvertraegliche Paare (2 C_st >= C_ss + C_tt), symmetrisch reduziert."""
import sys, time
import numpy as np
from dnn_sym import Sym
from typen import name
def admm(sy, frei, sek=120, sig=None, tau=1.6, ausgabe=200, start=None, weg=None):
    """frei: Eintraege, in denen X = 0 erzwungen ist (S dort vorzeichenfrei)."""
    C, N = sy.C, sy.N; X = np.zeros_like(C); Z = X.copy(); S = X.copy()
    if start: X, Z, S = [a.copy() for a in start]
    sig = sig or 1.0 / N; nC = np.sqrt(sy.skalar(C, C)); t0 = time.time(); it = 0; best = (-1e9, None, None)
    while True:
        it += 1
        y = ((1 - sy.summe(X)) / sig + sy.summe(C - Z - S)) / N**2
        V = C - y - Z - X / sig; S = np.where(frei, V, np.maximum(0, V))
        Z = sy.psd_teil(C - y - S - X / sig)
        R = y + Z + S - C; X = X + tau * sig * R
        if it % ausgabe == 0 or time.time() - t0 > sek:
            dr = np.sqrt(sy.skalar(R, R)) / (1 + nC); neg = np.where(frei, X, np.minimum(X, 0))
            pr = (np.sqrt(sy.skalar(neg, neg)) + abs(sy.summe(X) - 1)) / (1 + np.sqrt(sy.skalar(X, X)))
            eps = max(0.0, -sy.min_eig(C - y - S))
            if y - eps > best[0]: best = (y - eps, y, S.copy())
            print(f"it {it} primal {sy.skalar(C, X):.6f} dual {y:.6f} sicher {y-eps:.6f} pr {pr:.1e} dr {dr:.1e} sig {sig:.1e} {time.time()-t0:.0f}s", flush=True)
            if time.time() - t0 > sek or max(pr, dr) < 1e-7: break
            if pr > 3 * dr: sig /= 1.3
            elif dr > 3 * pr: sig *= 1.3
    return best, (X, Z, S)
if __name__ == "__main__":
    sy = Sym(5, 3); G = np.load("vertraeglich_5_3.npy"); frei = ~G[sy.reps]
    b, st = admm(sy, frei, sek=float(sys.argv[1])); X = st[0]; x = X.sum(1)
    print("sichere Schranke", b[0], "Ziel", 71 / 114)
    for i in np.argsort(-x * sy.gewicht)[:14]: print(name(int(sy.reps[i]), sy.F), int(sy.gewicht[i]), round(float(x[i] * sy.gewicht[i]), 4))
    np.savez_compressed("wurzel_5_3.npz", y=b[1], S=b[2], X=X, Z=st[1])
