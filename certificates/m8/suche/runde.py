"""Numerische Loesung (numerisch.py) -> ganzzahliges Zertifikat fuer Listen ohne optimales Tripel, m = 8.
M (C - 7/3) >= mu W + e1 V1 V1' + Summe e_k V_k V_k' + Summe e_l Phi_l,   V1 = 2 beta + 1.
Aufruf: loesung.npz aus.pkl [bits] [log2 M0]"""
import sys, pickle, time, ctypes

from numerisch import *
def funktionen(s, Y):
    """Tafeln v(r, S) (8 x 256) je Funktion; Teil t: P = Summe_r V(r) V(r+d), Teil s: 1/3 der Differenzform"""
    R = {"t": [], "s": []}; K = {"t": [], "s": []}; r_ = np.arange(8)
    for b, (teil, j, art) in enumerate(s.kopf):
        E, O = s.E[b], s.O[b]; th = 2 * np.pi * j / 8; e, o = E @ Y[b], O @ Y[b]
        for k in range(Y[b].shape[1]):
            if j == 0: K[teil].append((e + o)[:, k] if art != "EO" else None)
            elif j == 4: R[teil].append(np.outer((-1.0) ** r_, (e + o)[:, k]) / np.sqrt(8))
            else: R[teil].append((np.outer(np.cos(th * r_), e[:, k]) - np.outer(np.sin(th * r_), o[:, k])) / 2)
    return R, K
def exakt(ART, KRT, ARS, KRS, M, e1, mup, sm, laut=True):
    """kleinster Wert von M C - 7 M / 3 - mu W - e1 V1 V1' - P ueber alle Paare, exakt in 64 Bit; Listen (e, Tafel ganzzahlig)"""
    r = sm; n2 = 256; g = r.B.sum(1).astype(np.int64); v1 = g * g - 7; nd = 5; G = np.zeros((nd, n2, n2), np.int64); H = np.zeros_like(G); X = r.c0.astype(np.int64)
    for d in range(nd):
        A = e1 * np.outer(v1, v1); B = np.zeros((n2, n2), np.int64)
        for e, v in KRT: A = A + e * np.outer(v, v)
        for e, v in ART: A = A + e * (v.T @ np.roll(v, -d, axis=0))
        for e, v in KRS: B = B + e * np.outer(v, v)
        for e, v in ARS: B = B + e * (v.T @ np.roll(v, -d, axis=0))
        G[d] = M * X[d] - A - 2 * B; H[d] = -(A - B)
    assert np.abs(G).max() < 2 ** 60
    lam = 7 * M // 3; assert 3 * lam == 7 * M; al = np.arange(r.n3); mi = None; bes = []
    pr = lb.pruef64; from numpy.ctypeslib import ndpointer as nd_; ll = nd_(np.int64, flags="C"); ii = nd_(np.int32, flags="C"); pr.argtypes = [ctypes.c_int, ll, ll, ctypes.c_int, ii, ctypes.c_int64, ll, ii]; pr.restype = None
    reps = r.reps[~np.isin(r.reps, wterm.OPT)].astype(np.int32); aus = np.zeros(4 * nd, np.int64); wo = np.zeros(2 * nd, np.int32); pr(nd, G, H, len(reps), reps, -lam, aus, wo); mi = int(aus[0::4].min())
    # Zeilen der optimalen Folgen
    mo = None
    for d in range(nd):
        for f in r.reps[np.isin(r.reps, wterm.OPT)]:
            S = r.msk[int(f)]; val = np.full(r.n3, -lam, np.int64)
            for p in range(3): val += (G[d][S[p]] + H[d][S[(p + 1) % 3]] + H[d][S[(p + 2) % 3]])[r.msk[:, p]]
            w = wterm.W(np.full(r.n3, d), np.full(r.n3, f), al); q = val - mup * w; mo = int(q.min()) if mo is None else min(mo, int(q.min())); bes.append((d, int(f), int(val[w == 0].min()), int(val[w == 1].min()) if (w == 1).any() else None, int(val[w == -1].min()) if (w == -1).any() else None))
    if laut: print("kleinster Wert sonst", mi, mi / M, "| Zeilen der optimalen Folgen", mo, mo / M)
    return min(mi, mo), bes
if __name__ == "__main__":
    datei, ziel = sys.argv[1], sys.argv[2]; bits = int(sys.argv[3]) if len(sys.argv) > 3 else 12; lm = int(sys.argv[4]) if len(sys.argv) > 4 else 30; c2inv = 1600; mu = float(os.environ.get("MU", 0.15))
    s = Sqp(8, 2.334); s.r.c0 = s.r.c.copy(); z = np.load(datei, allow_pickle=True); Y, lam = ladeY(s, z); print("lam", lam, "Raenge", [y.shape[1] for y in Y])
    M = 4800 * 2 ** (lm - 12); e1 = M // 1600; mup = int(round(mu * M)); R, K = funktionen(s, Y); o = 2 ** (bits - 1)
    def ganz(v, fak):
        g = np.abs(v).max(); sk = (o - 1) / g; e = int(round(fak * M / sk ** 2)); sk = np.sqrt(fak * M / max(e, 1)); return max(e, 1), np.rint(v * sk).astype(np.int64)
    ART = [ganz(v, 1.0) for v in R["t"]]; KRT = [ganz(v, 1.0) for v in K["t"]]; ARS = [ganz(v, 1 / 3) for v in R["s"]]; KRS = [ganz(v, 1 / 3) for v in K["s"]]
    print("M", M, "e1", e1, "mu'", mup, "Funktionen", len(ART), len(KRT), len(ARS), len(KRS), "e von", min(e for L in (ART, KRT, ARS, KRS) for e, _ in L), "bis", max(e for L in (ART, KRT, ARS, KRS) for e, _ in L), "groesster Wert", max(int(np.abs(v).max()) for L in (ART, KRT, ARS, KRS) for e, v in L))
    m_, bes = exakt(ART, KRT, ARS, KRS, M, e1, mup, s.r); print("GILT" if m_ >= 0 else "gilt nicht", m_)
    pickle.dump(dict(M=M, e1=e1, mu=mup, ART=ART, KRT=KRT, ARS=ARS, KRS=KRS, bes=bes), open(ziel, "wb"))
