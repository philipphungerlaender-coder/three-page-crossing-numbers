"""Rest runden, alles ganzzahlig zusammenbauen, genaue Pruefung aller Paare in 64-Bit-Zahlen.
Aufruf: q.npz rest.npz aus.pkl S0 [schwelle]   (S0 = Raster der Restfunktionen: Werte / S0)"""
from rest import *
from math import lcm, gcd
from scipy.optimize import linprog
import pickle
lb.pruef64.argtypes = [I_, np.ctypeslib.ndpointer(np.int64, flags="C"), np.ctypeslib.ndpointer(np.int64, flags="C"), I_, il, ctypes.c_int64, np.ctypeslib.ndpointer(np.int64, flags="C"), il]
class Zert:
    """ganzzahliges Zertifikat: M (C - lam) >= Summe e sum_r val val (T) + Summe e sum_r sum_{q<p} dif dif (S); Listen rot (Tafel 9 x 512) und fest (Tafel 512)"""
    def __init__(s, m, M, lamM, rT, rS, kT, kS): s.m, s.M, s.lamM, s.rT, s.rS, s.kT, s.kS = m, M, lamM, rT, rS, kT, kS; s.n2 = 1 << m; s.nd = m // 2 + 1
    def tafeln(s):
        """A_d (T-Teil), B_d (S-Teil: sum_{q<p} dif dif = 3 sum x y - sum x sum y)"""
        A = np.zeros((s.nd, s.n2, s.n2), np.int64); B = np.zeros_like(A)
        for L, Z in ((s.rT, A), (s.rS, B)):
            if L:
                X = np.concatenate([a for _, a in L]).astype(float); e = np.repeat([float(e) for e, _ in L], s.m)
                for d in range(s.nd): Y = np.concatenate([np.roll(a, -d, axis=0) for _, a in L]).astype(float); P = (X * e[:, None]).T @ Y; assert np.abs(P).max() < 2 ** 52; Z[d] += np.rint(P).astype(np.int64)
        for L, Z in ((s.kT, A), (s.kS, B)):
            if L: X = np.stack([a for _, a in L]).astype(float); e = np.array([float(e) for e, _ in L]); P = np.rint((X * e[:, None]).T @ X).astype(np.int64); Z += P[None]
        return A, B
    def pruefe(s, r, reps=None):
        A, B = s.tafeln(); G = s.M * r.c - A - 2 * B; H = -A + B; aus = np.zeros(4 * s.nd, np.int64); wo = np.zeros(2 * s.nd, np.int32); lb.pruef64(s.nd, np.ascontiguousarray(G), np.ascontiguousarray(H), len(r.reps), r.reps, -s.lamM, aus, wo); return aus.reshape(s.nd, 4), wo.reshape(s.nd, 2)
    def groesse(s):
        """Mittelwerte o je Funktion und Stellen c wie in Lean"""
        oT = lambda a: int(np.abs(a).max()) + 1; oS = lambda a: (int(a.max() - a.min()) + 2) // 2; wT = sum(e * oT(a) ** 2 * s.m for e, a in s.rT) + sum(e * oT(a) ** 2 for e, a in s.kT); wS = sum(e * oS(a) ** 2 * s.m for e, a in s.rS) + sum(e * oS(a) ** 2 for e, a in s.kS); c = 1
        while not (s.lamM + 27 * wT + 24 * wS <= 2 ** c and s.M * s.m ** 2 + 12 * (wT + wS) < 2 ** c): c += 1
        return c, wT, wS
def exakte_basis(T, m, al, E0, O0, N1):
    """exakter Teil in der Form Summe ueber alle Drehungen: (Gewicht, Tafel), T- und S-Liste (S mit sum_{q<p})"""
    q, N, k = T.q, T.N, T.k; al, E0, O0, N1 = [Fr(x) for x in (al, E0, O0, N1)]; sh = lambda a, g: np.roll(a, g, axis=0); g = [k * i for i in range(3)]
    a0 = q.sum(0); fe = sum(sh(q[0] - 2 * q[1] + q[2], x) for x in g); fo = sum(sh(q[0] - q[2], x) for x in g); f = [sum(sh(q[c], g[i]) for i in range(3) for c in range(3) if (c - i) % 3 == x) for x in range(3)]; LT = [(Fr(2, 27) / al / N ** 2, a0)]; LS = [(1 / (54 * E0 * N * N) / 9, fe), (1 / (18 * O0 * N * N) / 9, fo), (2 / (9 * N1 * N * N) / 27, 2 * f[0] - f[1] - f[2])]
    def kurz(L):
        o = []
        for w, a in L: t = int(np.gcd.reduce(np.abs(a - a[:, :1]).reshape(-1))) if False else int(np.gcd.reduce(np.abs(a).reshape(-1))); o.append((w * t * t, a // t))
        return o
    return kurz(LT), kurz(LS)
def funktionen(s, z, schw):
    """Restfunktionen (Teil, j, Tafel): j = 0 fest (512), sonst rot (m x 512) mit Gewicht 2/m; geeicht"""
    m, n2 = s.m, s.n2; s.K = [np.array(a, float) for a in z["K"]]; s.W = [s.funk(b, k) for b, k in enumerate(s.K)]; s.setz(); aus = []; pot = 3 ** np.arange(m); X = sorted({int(x) for f in s.optf for x in s.r.msk[f]}); print("Sondermengen", [bin(x) for x in X]); Bm = s.r.B - 1 / 3
    def eichT(v):
        ub = np.vstack([np.hstack([Bm, -np.ones((n2, 1))]), np.hstack([-Bm, -np.ones((n2, 1))])]); r = linprog(np.r_[np.zeros(m), 1.0], ub, np.r_[-v, v], np.hstack([Bm[X], np.zeros((len(X), 1))]), -v[X], bounds=[(None, None)] * m + [(0, None)], method="highs"); assert r.status == 0, r.message; return v + Bm @ r.x[:m]
    def eichS(v): c = v[X]; assert np.abs(c - c.mean()).max() < 1e-7, c; return v - c.mean()
    for b, (teil, j, art, n) in enumerate(s.bl):
        e, Q = np.linalg.eigh(np.array(z["Z"][b], float)) if n else (np.zeros(0), None)
        for i in np.flatnonzero(e > schw)[::-1]:
            E, O = s.E[b] @ Q[:, i] * e[i] ** .5, s.O[b] @ Q[:, i] * e[i] ** .5; ei = eichT if teil == "t" else eichS
            if art != "EO" and j == 0: aus.append((teil, 0, ei(E if art == "E" else O)))
            elif 2 * j == m: g = ei(E if art == "E" else O); aus.append((teil, j, np.stack([g if r % 2 == 0 else -g for r in range(m)])))
            else:
                th = 2 * np.pi * j / m; E, O = (E if art != "O" else 0 * E), (O if art != "E" else 0 * O); aus.append((teil, j, np.stack([ei(np.cos(th * (r - 0.5)) * E - np.sin(th * (r - 0.5)) * O) for r in range(m)])))
    return aus
def baue(m, lam, exT, exS, F, S0):
    w = {("t", 0): Fr(1), ("t", 1): Fr(2, m), ("s", 0): Fr(1, 3), ("s", 1): Fr(2, 3 * m)}; L = {k: [] for k in ("rT", "rS", "kT", "kS")}
    for a, b in exT: L["rT"].append((a, b))
    for a, b in exS: L["rS"].append((a, b))
    for teil, j, v in F: L[("k" if j == 0 else "r") + teil.upper()].append((w[teil, min(j, 1)] / S0 ** 2 / (2 if 2 * j == m else 1), np.rint(v * S0).astype(np.int64)))
    al = [a for l in L.values() for a, _ in l]; M = lcm(*[a.denominator for a in al]); g = gcd(M, *[int(a * M) for a in al]); M //= g; Fr_ = {k: [(int(a * M), b) for a, b in l] for k, l in L.items()}; lm = Fr(lam) * M; assert lm.denominator == 1; return Zert(m, M, int(lm), **Fr_)
if __name__ == "__main__":
    qd, rd, aus, S0 = sys.argv[1], sys.argv[2], sys.argv[3], int(sys.argv[4]); schw = float(sys.argv[5]) if len(sys.argv) > 5 else 1e-6; z = np.load(qd); m, N = int(z["m"]), int(z["N"]); par = [Fr(os.environ.get(a, b)) for a, b in (("AL", "3"), ("E0", "3/2"), ("O0", "1/2"), ("N1", "1"))]; T = Teil(m, z["qi"], N, *par); s = RestAd(m, T); exT, exS = exakte_basis(T, m, *par)
    Z0 = baue(m, Fr(m * (m - 3), 18), exT, exS, [], 1); A, B = Z0.tafeln(); A0, B0 = T.tafeln(); print("exakter Teil gegen Teil.tafeln:", np.abs(A / Z0.M - A0).max(), np.abs(3 * B / Z0.M - B0).max()); q = np.load(rd, allow_pickle=True); F = funktionen(s, q, schw); print("Restfunktionen", {k: sum(1 for t, j, _ in F if (t, min(j, 1)) == k) for k in (("t", 0), ("t", 1), ("s", 0), ("s", 1))})
    zt = baue(m, Fr(m * (m - 3), 18), exT, exS, F, S0); t0 = time.time(); a, wo = zt.pruefe(s.r); print("M", zt.M, "2^%.1f" % np.log2(zt.M), "Stellen c", zt.groesse()[0], "groesste Werte", max(np.abs(b).max() for l in (zt.rT, zt.rS, zt.kT, zt.kS) for _, b in l)); print("je Abstand d: Minimum, Nullen, negativ, kleinster positiver Wert / M"); 
    for d in range(zt.nd): print("  d", d, a[d, 0], a[d, 1], a[d, 2], a[d, 3] / zt.M, "bei", "".join(map(str, s.r.dig[wo[d, 0]])), "".join(map(str, s.r.dig[wo[d, 1]])))
    print("GILT" if a[:, 2].sum() == 0 else "VERLETZT", round(time.time() - t0, 1), "s"); pickle.dump(zt, open(aus, "wb"))
