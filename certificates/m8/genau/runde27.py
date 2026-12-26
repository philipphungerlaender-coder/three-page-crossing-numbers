"""Ganzzahlige Zertifikate aus sdp27_k.npz: Vektoren U_i, Gewichte W_i >= 0, Faktor E mit 2 <U_i, U_j> + W_i + W_j + 14 E <= 6 E C_ij (i <= j), |U_i|^2 <= 14 E + 10 W_i, < 15 E + 9 W_i, 3 |U_i|^2 < 46 E + 24 W_i. Ausgabe zert27.json"""
import numpy as np, json
C = np.load("gefaltet.npz")["C"].astype(np.int64)
def gilt(D, U, W, E): G = U @ U.T; q = np.diag(G); return bool((2 * G + W[:, None] + W[None] + 14 * E <= 6 * E * D).all() and (q <= 14 * E + 10 * W).all() and (q < 15 * E + 9 * W).all() and (3 * q < 46 * E + 24 * W).all() and (W >= 0).all())
def runde(k):
    z = np.load(f"sdp27_{k}.npz"); S, P, w = z["S"], z["P"], z["w"]; D = C[np.ix_(S, S)]; e, Q = np.linalg.eigh(P); o = np.argsort(-e); e, Q = np.maximum(e[o], 0), Q[:, o]; best = None
    for m in (4, 6, 8, 10, 13, 17, 22, 30, 40, 60, 90, 130):
        E = 3 * m * m; W = np.maximum(np.floor(w * 9 * m * m).astype(np.int64), 0)
        for r in range(6, 31):
            U = np.rint(Q[:, :r] * np.sqrt(e[:r]) * 3 * m).astype(np.int64); a = next((a for a in (0, 1, 2) if gilt(D, U, np.maximum(W - a, 0), E)), None)
            if a is not None:
                gr = sum(len(str(x)) + 4 for x in U.ravel())
                if best is None or gr < best[0]: best = (gr, r, U, np.maximum(W - a, 0), E)
                break
    gr, r, U, W, E = best; assert gilt(D, U, W, E); print(k, len(S), "Typen, E =", E, "Rang", r, "groesster Betrag", np.abs(U).max(), flush=True); return dict(S=S.tolist(), U=U.tolist(), W=W.tolist(), E=int(E))
if __name__ == "__main__": json.dump({k: runde(k) for k in range(27)}, open("zert27.json", "w"))
