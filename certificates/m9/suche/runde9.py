"""Numerische Loesung (sqpw.py) -> ganzzahliges Zertifikat fuer m = 9.
M C_st - lam >= P(s,t) + mu1 W2(s,t) + mu2 W8(s,t) fuer alle Paare, P = Summe e V V' (Teil t) + Summe e (3 Summe_p V_p V_p' - V V') (Teil s).
Aufruf: loesung.npz aus.pkl log2(M) [e_haupt e_t e_s]"""
import sys, os, pickle, time, ctypes
os.environ.setdefault("BOX", "8"); os.environ.setdefault("CAP", "2"); os.environ.setdefault("JJ", "0,0.5"); os.environ.setdefault("GG", "3"); os.environ.setdefault("NMIN", "5")
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import numpy as np
import sqpw
from sqpw import lade, RelW
from rel import lb
def funktionen(s, Y):
    """Kt, Ks: Tafeln ohne Abhaengigkeit von der Luecke (512); Rt, Rs: Tafeln (9 x 512), P(d) = Summe_r V(r) V(r+d); Sterne: Verschiebungen der ersten beiden Funktionen je Fassung"""
    r_ = np.arange(9); K = {"t": [], "s": []}; R = {"t": {}, "s": {}}; Y = [y.copy() for y in Y]; b0 = s.b0; na = sqpw.NA; st = Y[b0][-na:]; q, _ = np.linalg.qr(st.T); vol = np.linalg.svd(np.eye(st.shape[1]) - q @ q.T)[0][:, :st.shape[1] - na]; Q = np.hstack([q, vol]); assert np.allclose(Q.T @ Q, np.eye(len(Q))); Y[b0] = Y[b0] @ Q; sterne = Y[b0][-na:]; assert np.abs(sterne[:, na:]).max() < 1e-9
    for b, (teil, j, art) in enumerate(s.kopf):
        E, O = s.E[b], s.O[b]; th = 2 * np.pi * j / 9; e, o = E @ Y[b], O @ Y[b]
        for k in range(Y[b].shape[1]):
            if j == 0: K[teil].append((art, (e + o)[:, k]))
            else: R[teil][k] = R[teil].get(k, 0) + (np.outer(np.cos(th * r_), e[:, k]) - np.outer(np.sin(th * r_), o[:, k])) * np.sqrt(2 / 9)
    return K, R, sterne[:, :na]
def tafeln(r, z):
    M = z["M"]; n2 = 512; nd = 5; G = np.zeros((nd, n2, n2), np.int64); H = np.zeros_like(G)
    for d in range(nd):
        A = np.zeros((n2, n2), np.int64); B = np.zeros((n2, n2), np.int64)
        for e, v in z["kT"]: A += e * np.outer(v, v)
        for e, v in z["rT"]: A += e * (v.T @ np.roll(v, -d, axis=0))
        for e, v in z["kS"]: B += e * np.outer(v, v)
        for e, v in z["rS"]: B += e * (v.T @ np.roll(v, -d, axis=0))
        G[d] = M * r.c[d].astype(np.int64) - A - 2 * B; H[d] = -(A - B)
    return G, H
def paarminimum(r, G, H, mu1, mu2):
    """kleinster Wert von M C - P - mu1 W2 - mu2 W8 ueber alle Paare, exakt"""
    nd = 5; pr = lb.pruef64; from numpy.ctypeslib import ndpointer as nd_; ll = nd_(np.int64, flags="C"); ii = nd_(np.int32, flags="C"); pr.argtypes = [ctypes.c_int, ll, ll, ctypes.c_int, ii, ctypes.c_int64, ll, ii]; pr.restype = None
    reps = r.reps[~np.isin(r.reps, r.opt)].astype(np.int32); aus = np.zeros(4 * nd, np.int64); wo = np.zeros(2 * nd, np.int32); pr(nd, G, H, len(reps), reps, 0, aus, wo); mi = int(aus[0::4].min()); mo = None
    for d in range(nd):
        for ii_, i in enumerate(r.idx):
            f = int(r.reps[i]); S = r.msk[f]; val = np.zeros(r.n3, np.int64)
            for p in range(3): val += (G[d][S[p]] + H[d][S[(p + 1) % 3]] + H[d][S[(p + 2) % 3]])[r.msk[:, p]]
            q = val - mu1 * r.Wt[d][ii_][0].astype(np.int64) - mu2 * r.Wt[d][ii_][1].astype(np.int64); mo = int(q.min()) if mo is None else min(mo, int(q.min()))
    return mi, mo
def diagonale(r, z, a):
    """groesster Wert von P_ss + mu wd_s + 2 lin_a(s) - q_a(s), q = halbe Zusatzlast M [s nicht in F0] fuer Fassung 2; lin = - Summe e t V"""
    al = np.arange(r.n3); S = r.msk; P = np.zeros(r.n3, np.int64)
    for e, v in z["kT"]: P += e * v[S].sum(1) ** 2
    for e, v in z["rT"]: P += e * (v[:, S].sum(2) ** 2).sum(0)
    for e, v in z["kS"]: w = v[S]; P += e * (3 * (w ** 2).sum(1) - w.sum(1) ** 2)
    for e, v in z["rS"]: w = v[:, S]; P += e * (3 * (w ** 2).sum(2) - w.sum(2) ** 2).sum(0)
    lin = sum(z["kT"][k][0] * z["t"][a][k] * z["kT"][k][1][S].sum(1) for k in range(len(z["t"][a]))); q = P + z["mu1"] * r.wd[0].astype(np.int64) + z["mu2"] * r.wd[1].astype(np.int64) - 2 * lin
    if a == 1: q = q - z["M"] * np.minimum(r.l, 2).astype(np.int64)
    return int(q.max()), P
def auswerten(r, z, laut=True):
    G, H = tafeln(r, z); assert max(np.abs(G).max(), np.abs(H).max()) < 2 ** 58; mi, mo = paarminimum(r, G, H, z["mu1"], z["mu2"]); lam = min(mi, mo); D = [diagonale(r, z, a)[0] for a in range(2)]; kap = [sum(z["kT"][k][0] * z["t"][a][k] ** 2 for k in range(len(z["t"][a]))) for a in range(2)]; M = z["M"]
    # M (2c - 3 n (n-3)) >= (lam - 3M) n (n-1) + (6M - D) n - kap
    g = lambda a, n: ((lam - 3 * M) * n * (n - 1) + (6 * M - D[a]) * n - kap[a]) / (2 * M); ok = True; rest = []
    for n in range(3, 200):
        if n >= 15: u = 3 if n % 3 else 0; rest.append((g(0, n) - (u - 1), n, 0))
    for n0 in range(5, 200):
        for n in range(max(15, n0 + 3), 260):
            if (n - n0) % 3: continue
            k = (n - n0) // 3; u = 3 if n % 3 else 0; rest.append((g(1, n0) + 3 * k - 1.5 - (u - 1), n0, k))
    rest.sort()
    if laut: print("M 2^%.2f lam/M - 3 = %.5f (sonst %.5f, Kastenzeilen %.5f) D %s kap %s | kleinste Reste %s" % (np.log2(M), lam / M - 3, mi / M - 3, mo / M - 3, [round(d / M, 4) for d in D], [round(k / M, 4) for k in kap], [(round(a, 3), b, c) for a, b, c in rest[:4]]), flush=True)
    return lam, D, kap, rest
def runden(datei, lgM, eh, et, es, laut=True):
    s, Y, x, ks = lade(datei, (16, 17, 15)); K, R, st = funktionen(s, Y); M = int(round(2 ** lgM)); v = s.r.v; z = dict(M=M, mu1=int(round(v[0] * M)), mu2=int(round(v[1] * M))); q = lambda V, e, f: np.rint(V * np.sqrt(M * f / e)).astype(np.int64)
    z["kT"] = [((eh if k < 2 else et), q(V, eh if k < 2 else et, 1)) for k, (a, V) in enumerate(K["t"])]; z["kS"] = [(es, q(V, es, 1 / 3)) for a, V in K["s"]]; z["rT"] = [(et, q(V, et, 1)) for V in R["t"].values()]; z["rS"] = [(es, q(V, es, 1 / 3)) for V in R["s"].values()]
    # h = E y y_* kommt mit 2 h in (B); (Summe V + alpha)^2 >= 0 -> Verschiebung t = - alpha
    z["t"] = [[int(-np.rint(st[a, k] * np.sqrt(M / eh))) for k in range(2)] for a in range(2)]
    if laut: print("Funktionen", {k: len(z[k]) for k in ("kT", "kS", "rT", "rS")}, "groesste Werte", {k: max(int(np.abs(v).max()) for e, v in z[k]) for k in ("kT", "kS", "rT", "rS")}, "t", z["t"]); by = sum(v.size * int(2 * np.abs(v).max() + 2).bit_length() for k in ("kT", "kS", "rT", "rS") for e, v in z[k]) / 4; print("Umfang rund %.0f kB" % (by / 1000))
    return s, z
if __name__ == "__main__":
    lg = float(sys.argv[3]); eh, et, es = [int(a) for a in sys.argv[4:7]] if len(sys.argv) > 6 else (1, 16, 16); s, z = runden(sys.argv[1], lg, eh, et, es); t0 = time.time(); lam, D, kap, rest = auswerten(s.r, z); z.update(lam=lam, D=D, kap=kap); print("GILT" if rest[0][0] > 0 else "gilt nicht", "%.0f s" % (time.time() - t0)); pickle.dump(z, open(sys.argv[2], "wb"))
