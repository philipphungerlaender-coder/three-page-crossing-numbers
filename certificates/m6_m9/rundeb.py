"""Rundung mit Rand. Aufruf: q.npz rest.npz aus.pkl S0 S2 [schwelle] ; Umgebung AL,E0,O0,N1,S1 (als Bruch)
Ergebnis: ganzzahliges Zertifikat wie in runde9.py, dazu Verschiebungen al fuer die Liste kT, kap = Summe e al^2."""
from restb import *
import runde9 as rd9
from runde9 import Zert, exakte_basis
from math import lcm, gcd
from scipy.optimize import linprog
import pickle
class ZertB(Zert):
    """dazu al: Liste ganzer Zahlen (je Funktion in kT); in kT steht zuerst die Funktion h"""
    def kap(s): return sum(e * a * a for (e, _), a in zip(s.kT, s.al))
    def lin(s): return sum(e * a * t for (e, t), a in zip(s.kT, s.al))                      # Tafel auf Teilmengen
def funktionen(s, z, schw):
    r = s.r; m, n2 = s.m, r.n2; aus = []; X = sorted({int(x) for f in s.optf for x in r.msk[f]}); Bm = r.B - 1 / 3
    def eichT(v):
        ub = np.vstack([np.hstack([Bm, -np.ones((n2, 1))]), np.hstack([-Bm, -np.ones((n2, 1))])]); q = linprog(np.r_[np.zeros(m), 1.0], ub, np.r_[-v, v], np.hstack([Bm[X], np.zeros((len(X), 1))]), -v[X], bounds=[(None, None)] * m + [(0, None)], method="highs"); assert q.status == 0, q.message; return v + Bm @ q.x[:m]
    def eichS(v): c = v[X]; assert np.abs(c - c.mean()).max() < 1e-6, c; return v - c.mean()
    for b, (teil, j, art, _) in enumerate(r.bl):
        ei = eichT if teil == "t" else eichS; V = s.K[b] @ s.N[b]; Zb = np.array(z["Z"][b], float); E, O = r.F[teil]; ne = E.shape[1]
        if not len(V): continue
        FE = E @ V.T if art == "E" else 0 if art == "O" else E @ V[:, :ne].T; FO = O @ V.T if art == "O" else 0 if art == "E" else O @ V[:, ne:].T; zz = Zb[1:, 1:] if b == 0 else Zb; e, Q = np.linalg.eigh(zz)
        for i in np.flatnonzero(e > schw)[::-1]:
            w = e[i] ** .5; fe = FE @ Q[:, i] * w if art != "O" else np.zeros(n2); fo = FO @ Q[:, i] * w if art != "E" else np.zeros(n2); al = float(Q[:, i] @ Zb[1:, 0]) / w if b == 0 else 0.0
            if art != "EO" and j == 0: aus.append((teil, 0, ei(fe if art == "E" else fo), al))
            elif 2 * j == m: g = ei(fe if art == "E" else fo); aus.append((teil, j, np.stack([g if k % 2 == 0 else -g for k in range(m)]), 0.0))
            else: th = 2 * np.pi * j / m; aus.append((teil, j, np.stack([ei(np.cos(th * (k - 0.5)) * fe - np.sin(th * (k - 0.5)) * fo) for k in range(m)]), 0.0))
    return aus
def baue(m, lam, exT, exS, F, S0, h1, S1):
    w = {("t", 0): Fr(1), ("t", 1): Fr(2, m), ("s", 0): Fr(1, 3), ("s", 1): Fr(2, 3 * m)}; L = {k: [] for k in ("rT", "rS", "kT", "kS")}; al = [0]; L["kT"].append((S1 / 4, np.rint(2 * h1).astype(np.int64)))
    for a, b in exT: L["rT"].append((a, b))
    for a, b in exS: L["rS"].append((a, b))
    for teil, j, v, a in F:
        L[("k" if j == 0 else "r") + teil.upper()].append((w[teil, min(j, 1)] / S0 ** 2 / (2 if 2 * j == m else 1), np.rint(v * S0).astype(np.int64)))
        if j == 0 and teil == "t": al.append(int(np.rint(a * S0)))
    ge = [a for l in L.values() for a, _ in l]; M = lcm(*[a.denominator for a in ge]); g = gcd(M, *[int(a * M) for a in ge]); M //= g; F_ = {k: [(int(a * M), b) for a, b in l] for k, l in L.items()}; lm = Fr(lam) * M; assert lm.denominator == 1; z = ZertB(m, M, int(lm), **F_); z.al = al; return z
def pruefe(zt, s, S2, laut=True):
    r = s.r; m = s.m; a, wo = zt.pruefe(r); gut = a[:, 2].sum() == 0
    if laut:
        print("M", zt.M, "2^%.1f" % np.log2(zt.M), "Stellen c", zt.groesse()[0], "groesster Wert", max(np.abs(b).max() for l in (zt.rT, zt.rS, zt.kT, zt.kS) for _, b in l), "Funktionen", len(zt.rT), len(zt.rS), len(zt.kT), len(zt.kS))
        for d in range(zt.nd): print("  d", d, "Minimum", a[d, 0], "Nullen", a[d, 1], "negativ", a[d, 2], "kleinster positiver / M", a[d, 3] / zt.M)
    A, B = zt.tafeln(); K1, K2 = A + 2 * B, A - B; f = np.arange(r.n3); ms = r.msk; P = sum((K1 if p == q else K2)[0][ms[:, p], ms[:, q]] for p in range(3) for q in range(3)); LA = zt.lin(); lin = LA[ms].sum(1); css = sum(r.c[0][ms[:, p], ms[:, p]] for p in range(3)); dg = zt.M * s.cmin - zt.lamM - P - 2 * lin; kap = zt.kap()
    print("Diagonale: kleinster Wert / M", dg.min() / zt.M, "an optimalen Typen", set(dg[s.optf].tolist()), "kap", kap / zt.M); gut &= dg.min() >= 0
    # Zeilen der optimalen Typen fuer alle Luecken 0..m-1
    pot = 3 ** np.arange(m); k = m // 3; I = np.repeat([2, 1, 0], k); J = I.copy(); J[0], J[-1] = I[-1], I[0]; listen = {}; mi = None; rv = r.rev
    for name, x in (("I", I), ("II", J)):
        fx = int(x @ pot); L = []
        for d in range(m):
            if d <= m // 2: k1, k2, c = K1[d][ms[fx]], K2[d][ms[fx]], r.c[d][ms[fx]]
            else: k1, k2, c = K1[m - d].T[ms[fx]], K2[m - d].T[ms[fx]], r.c[m - d].T[ms[fx]]
            sl = zt.M * sum(c[p, ms[:, p]] for p in range(3)) - zt.lamM - sum((k1 if p == q else k2)[p, ms[:, q]] for p in range(3) for q in range(3))
            if d == 0: c2 = r.c[0].T[ms[fx]]; sl = np.minimum(sl, zt.M * sum(c2[p, ms[:, p]] for p in range(3)) - zt.lamM - sum((K1[0].T[ms[fx]] if p == q else K2[0].T[ms[fx]])[p, ms[:, q]] for p in range(3) for q in range(3)))
            assert sl.min() >= 0; kl = np.flatnonzero(sl < S2 * zt.M); L += [(d, int(f_), int(sl[f_])) for f_ in kl]; rest = sl[sl >= S2 * zt.M]; mi = rest.min() if mi is None else min(mi, rest.min())
        listen[name] = L; print("  Zeile", name, "Paare unter S2:", len(L), "davon genau 0:", sum(1 for x_ in L if x_[2] == 0), "sonst mindestens", mi / zt.M)
    zt.listen = listen; zt.S2M = int(mi); return gut, kap
if __name__ == "__main__":
    qd, rdat, aus, S0, S2 = sys.argv[1], sys.argv[2], sys.argv[3], int(sys.argv[4]), float(sys.argv[5]); schw = float(sys.argv[6]) if len(sys.argv) > 6 else 1e-5; z = np.load(qd); m, N = int(z["m"]), int(z["N"]); par = [Fr(os.environ[a]) for a in ("AL", "E0", "O0", "N1")]; T = rst.Teil(m, z["qi"], N, *par); s = RB(m, T); exT, exS = exakte_basis(T, m, *par); y = np.load(rdat, allow_pickle=True); s.K = [np.array(a, float) for a in y["K"]]; s.setz(); print("kap numerisch", y["kap"])
    F = funktionen(s, y, schw); zt = baue(m, Fr(m * (m - 3), 18), exT, exS, F, S0, s.h1, Fr(os.environ["S1"])); gut, kap = pruefe(zt, s, S2); print("GILT" if gut else "VERLETZT", "kap/M", kap / zt.M, "K", kap / zt.M / 2, "al", zt.al); pickle.dump(zt, open(aus, "wb"))
