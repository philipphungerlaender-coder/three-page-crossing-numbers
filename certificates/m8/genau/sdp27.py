"""27 Faelle: aus jedem der drei Produkte fehlt ein Faktor. Gesucht P psd, w >= 0 mit kleiner Spur und Reserve t (Kosten minus 7/3 je Paar):
P_ij + (w_i + w_j)/2 + t <= C_ij - 7/3 (i <= j), P_ii + t <= 14/3 + 10 w_i (n >= 11), 5 + 9 w_i (n = 10), 46/9 + 8 w_i (n = 9). Ausgabe sdp27_k.npz.
Aufruf: python3 sdp27.py [k ...]   (SCS, rund 20 bis 40 Sekunden je Fall)"""
import numpy as np, scipy.sparse as sp, scs, sys, time, json
C = np.load("gefaltet.npz")["C"].astype(float); N = len(C); PR = json.load(open("produkte.json"))
def sdp(S, t, it=20000, eps=1e-5):
    S = np.array(S); D = C[np.ix_(S, S)]; n = len(S); J, I = np.triu_indices(n); o = np.lexsort((I, J)); I, J = I[o], J[o]; m = len(I); w = np.where(I == J, 1.0, 1 / np.sqrt(2)); r = np.arange(m); q = np.arange(n); kd = np.where(I == J)[0]
    A = [sp.coo_matrix((np.concatenate([w, np.full(m, .5), np.full(m, .5)]), (np.concatenate([r, r, r]), np.concatenate([r, m + I, m + J]))), shape=(m, m + n))]; b = [D[I, J] - 7 / 3 - t]
    for f, k in ((10, 14 / 3), (9, 5), (8, 46 / 9)): A.append(sp.coo_matrix((np.concatenate([np.ones(n), np.full(n, -float(f))]), (np.concatenate([q, q]), np.concatenate([kd, m + J[kd]]))), shape=(n, m + n))); b.append(np.full(n, k - t))
    A.append(sp.coo_matrix((-np.ones(n), (q, m + q)), shape=(n, m + n))); b.append(np.zeros(n)); A.append(sp.coo_matrix((-np.ones(m), (r, r)), shape=(m, m + n))); b.append(np.zeros(m)); c = np.zeros(m + n); c[kd] = 1.0 / n; c[m:] = 0.1 / n
    s = scs.SCS(dict(A=sp.vstack(A).tocsc(), b=np.concatenate(b), c=c), dict(l=m + 4 * n, s=[n]), eps_abs=eps, eps_rel=eps, max_iters=it, verbose=False, acceleration_lookback=10).solve(); x = s["x"]; P = np.zeros((n, n)); P[I, J] = x[:m] * w; P[J, I] = P[I, J]; return P, x[m:], s["info"]["status"]
if __name__ == "__main__":
    for k in [int(x) for x in sys.argv[1:]] or range(27):
        t0 = time.time(); f = (k // 9, k // 3 % 3, k % 3); weg = set().union(*(PR[i][f[i]] for i in range(3))); S = [t for t in range(N) if t not in weg]; mitte = (f[1] == 1) + (f[2] == 1); t = (0.0075, 0.014, 0.03)[mitte] if f[0] == 1 else 0.011 if mitte == 1 else 0.02
        P, w, st = sdp(S, t); print(k, f, len(S), "Typen, Rang", (np.linalg.eigvalsh(P) > 1e-3).sum(), st, "%.0fs" % (time.time() - t0), flush=True); np.savez(f"sdp27_{k}.npz", S=np.array(S), P=P, w=w)
