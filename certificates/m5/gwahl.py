"""Exakte Gram-Matrix auf den 13 Traegertypen: vorgeschriebene Eintraege aus C und u, freie Eintraege auf Raster 1/(228 D) nahe der numerischen Loesung."""
from raum import *
import json
from fractions import Fraction as Fr
from math import gcd, lcm
start, uf, D, aus = sys.argv[1], sys.argv[2], int(sys.argv[3]), sys.argv[4]
z = np.load(start); P = z["P"]; T2 = z["T2"]; nam = {name(int(s), sy.F): i for i, s in enumerate(T2)}; uj = {k: Fr(x) for k, x in json.load(open(uf)).items()}
K = list(uj); ix = [nam[k] for k in K]; I0 = np.ix_(T2[ix], T2[ix]); CC = C[I0]; Ct = C[T2[ix], t]; V = [114 * int(x) - 71 for x in Ct]; X = bilder[:, T2[ix]]; U = [uj[k] * D for k in K]; assert all(x.denominator == 1 for x in U); U = [int(x) for x in U]
E = 228 * D; G0 = {}; n = 13
for a in range(n):
    for b in range(n):
        if any(X[j][a] > 0 and X[j][b] > 0 for j in range(3)): G0[a, b] = 2 * D * (114 * int(CC[a, b]) - 71) + V[a] * U[b] + V[b] * U[a]
num = P[np.ix_(ix, ix)] * E; print("Abweichung der vorgeschriebenen Eintraege", max(abs(G0[a, b] - num[a, b]) for a, b in G0) / E, "vorgeschrieben", len(G0))
pos = {k: i for i, k in enumerate(K)}; m, ta = pos["L0:01112"], pos["L0:00112"]; cs = [pos[k] for k in ("L2:11022", "L2:21000", "L2:21002", "L2:21022")]; wc = [33, 15, 26, 4]; z1, z3 = pos["L3:22102"], pos["L2:02100"]
def setz(a, b, v): G0[a, b] = v; G0[b, a] = v
for k in [pos[x] for x in ("L0:00012", "L0:01122", "L3:22100", "L0:01222", "L2:22100")]:       # Gleichung aus Bild 2: sum x_2(l) G(l,k) = 0
    rhs = -(35 * G0[ta, k] + G0[m, k]); g = [int(round(num[c, k])) for c in cs]; best = None
    for d1 in range(-3, 4):
        for d2 in range(-3, 4):
            for d3 in range(-3, 4):
                r = rhs - 33 * (g[0] + d1) - 15 * (g[1] + d2) - 26 * (g[2] + d3)
                if r % 4 == 0:
                    g4 = r // 4; e = d1 * d1 + d2 * d2 + d3 * d3 + (g4 - g[3]) ** 2 / 64
                    if best is None or e < best[0]: best = (e, (g[0] + d1, g[1] + d2, g[2] + d3, g4))
    for c, v in zip(cs, best[1]): setz(c, k, v)
    print(K[k], "Abweichung", [round((v - num[c, k]) / E, 6) for c, v in zip(cs, best[1])])
for a in ("L0:00012", "L3:22100"):
    for b in ("L0:01222", "L2:22100"): setz(pos[a], pos[b], int(round(num[pos[a], pos[b]])))
# abhaengige Typen z1 (Bild 1) und z3 (Bild 3): Zeilen aus sum x_j(l) G(l,k) = 0
for zz, j in ((z1, 0), (z3, 2)):
    for k in range(n):
        if (zz, k) not in G0 and k not in (z1, z3): setz(zz, k, -sum(int(X[j][l]) * G0[l, k] for l in range(n) if l != zz and X[j][l] > 0))
setz(z1, z3, -sum(int(X[0][l]) * G0[l, z3] for l in range(n) if l != z1 and X[0][l] > 0))
M = np.array([[G0[a, b] for b in range(n)] for a in range(n)], dtype=object); assert (M == M.T).all() and not (M @ X.T.astype(object)).any(); w = np.linalg.eigvalsh(M.astype(float) / E); print("EW", w.round(5)); print("max Abweichung insgesamt", np.abs(M.astype(float) - num).max() / E)
json.dump({"K": K, "E": E, "D": D, "G": [[int(x) for x in r] for r in M], "u": {k: str(x) for k, x in uj.items()}}, open(aus, "w"))
I = [i for i in range(n) if i not in (m, z1, z3)]
def minoren(I):
    A = [[Fr(int(M[a, b])) for b in I] for a in I]; D_ = [1]; piv = []
    for i in range(len(I)):
        piv.append(A[i][i]); D_.append(D_[-1] * A[i][i])
        for r in range(i + 1, len(I)):
            f = A[r][i] / A[i][i]; A[r] = [x - f * y for x, y in zip(A[r], A[i])]
    return [int(x) for x in D_]
import itertools, random
random.seed(1); best = None
for v in range(400):
    J = I[:] if v == 0 else random.sample(I, len(I)); De = minoren(J); L = 1
    for i in range(len(J)): L = lcm(L, De[i] * De[i + 1] // gcd(De[i] * De[i + 1], E ** 2))
    if best is None or L < best[0]: best = (L, J, De)
print("bits von M", best[0].bit_length(), "Determinante bits", best[2][-1].bit_length(), [K[i] for i in best[1]])
