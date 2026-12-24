"""Gram-Werte auf den Optimaltypen vorgeben und Zulaessigkeit pruefen."""
import os, sys
HIER = os.path.dirname(os.path.abspath(__file__)); CODE = os.path.join(HIER, ".."); sys.path[:0] = [HIER, CODE]
import pickle, numpy as np, sys, time

from eins6 import Eins
import __main__; __main__.Eins = Eins
A = pickle.load(open("eins6.pkl", "rb")); sy = A.sy; N = sy.N; pos = {r: i for i, r in enumerate(sy.reps)}; F = sy.F; code = lambda s: int(s[0]) * 729 + int(np.dot([int(c) for c in s[2:]], 3 ** np.arange(5, -1, -1)))
Gr = np.array(list(sy.G.values())); X0 = code("0|001122"); klasse = {}
for a, y in enumerate(A.opt): klasse.setdefault((A.ko[a], y // 729), []).append(y)
kl = {y: tuple(v) for v in klasse.values() for y in v}
def fest(vorgabe):
    """vorgabe: Liste (Typ y als Text, Wert P(x0-Klasse, y))"""
    W = np.full((len(sy.reps), N), np.nan)
    for ys, w in vorgabe:
        y = code(ys)
        for a in kl[X0]:
            for b in kl[y]:
                for q in Gr:
                    for u, v in ((q[a], q[b]), (q[b], q[a])):
                        if u in pos: 
                            assert np.isnan(W[pos[u], v]) or abs(W[pos[u], v] - w) < 1e-12, (ys, w, W[pos[u], v]); W[pos[u], v] = w
    return W
def lauf(vorgabe, sek=60, delta=1e-5, mu=0.0, rand=0.0, start=None, tau=1.6, tol=1e-9, takt=300, still=False):
    W = fest(vorgabe); f = ~np.isnan(W); W0 = sy.C - 1.0; P = np.zeros_like(W0); L = P.copy()
    if start: P, L = [a.copy() for a in start]
    null = A.E.null & ~f; un = np.where(null, 0.0, rand); t0 = time.time(); it = 0; ziel = np.where(f, W0 - np.nan_to_num(W), 0); assert ziel.min() >= 0
    while True:
        it += 1; NN = np.maximum(un, W0 - P - L); NN[null] = 0; NN[f] = ziel[f]; Y = []; ra = []; sp = 0
        for (d, _, _), M in zip(sy.basen, A.bl(W0 - NN - L)):
            if M.shape[0] == 0: Y.append(M); ra.append(0); continue
            w, Q = np.linalg.eigh(M); w = np.maximum(w - mu, delta); ra.append(int((w > max(1.01 * delta, 1e-7)).sum())); sp += d * w.sum(); Y.append((Q * w) @ Q.T)
        P = A.zur(Y); D = P + NN - W0; L += tau * D; res = np.abs(D).max()
        if it % takt == 0 or time.time() - t0 > sek or res < tol:
            Nn = W0 - P
            if not still or time.time() - t0 > sek or res < tol: print(f"  it {it} {time.time()-t0:.0f}s |D| {res:.1e} kleinstes freies N {Nn[~null & ~f].min():.5f} Spur {sp:.1f} Rang {sum(d*r for (d,_,_),r in zip(sy.basen, ra))}", flush=True)
            if res < tol or time.time() - t0 > sek: break
    return P, L, Y, res
if __name__ == "__main__":
    gerade = [("0|002211", 0.5), ("2|212100", -0.5), ("4|110022", 0), ("0|012201", 0), ("2|202011", 0), ("4|001122", 0), ("0|021102", 1), ("2|101022", -0.5)]
    print("gerade vorgegeben"); P, L, Y, res = lauf(gerade, sek=100); i0 = pos[X0]
    for s in ("1|010221", "3|021210", "5|211002", "1|011220", "3|120201", "1|020112", "3|011220", "5|122001", "1|121002", "3|100221"): print(s, round(float(P[i0, code(s)]), 4), end="  ")
    print()
