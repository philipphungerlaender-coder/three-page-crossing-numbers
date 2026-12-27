"""Exakte Pruefung eines gerundeten Zertifikats in ganzen Zahlen und die Schranken E(n).  Aufruf: exakt8.py r.pkl [ziel.pkl]"""
import sys
from straf3 import *
from fractions import Fraction as Fr
def exakt(r, w=12, laut=True):
    V = r["V"].astype(np.float64); Kb = V.shape[1]; M = int(round(r["S"] ** 2)); mu = [int(round(a * M)) for a in r["mu"]]; s = St([(48, 0.0)], 0.0, Kb); X = V[BILDER[:, REPS]].transpose(1, 0, 2).reshape(NR, -1); q = (X * X).sum(1) + sum(a * o for a, o in zip(mu, s.Od)); u = int(np.ceil(q.max() / (2 ** w - 1))); qt = np.ceil(q / u).astype(np.int64); qh = qt * u; assert (qh >= q).all() and qt.max() < 2 ** w
    sup = [(1, 0)] + [(2 * (int(n) - 1), 1) for n, _ in r["st"]]; lam = [None] * len(sup); QS = qh[:, None] + qh[ORB][None]
    for d in range(m):
        Y = V[BILDER[:, d * n3:(d + 1) * n3]].transpose(1, 0, 2).reshape(n3, -1); a = M * s.C0[d].astype(np.int64) - np.rint(X @ Y.T).astype(np.int64)
        for c, o in zip(mu, s.Om): a -= c * o[d].astype(np.int64)
        for j, (N, e) in enumerate(sup): l = int((N * a - e * QS).min()) // N; lam[j] = l if lam[j] is None else min(lam[j], l)
    R = dict(M=M, mu=mu, u=u, qt=qt, sup=[(N, e, l) for (N, e), l in zip(sup, lam)], V=r["V"], bits=r["bits"], m=m, w=w)
    if laut: print("M", M, "mu", mu, "u", u, "sup", R["sup"], "q max", q.max() / M); print("w:", [round(l / M - L0 + (2 * LIN * e / N), 6) if e else round(l / M - L0, 6) for N, e, l in R["sup"]])
    return R
def schranken(R, ns):
    """kleinster ganzzahlig moeglicher Wert von c fuer Listen ohne gutes Tripel: untere Schranke fuer 2 M c, ueber Q minimiert (rational)"""
    M = R["M"]; aus = {}
    for n in ns:
        # Geraden in Q: 2 M c >= A_j + B_j Q
        G = [(Fr(l * (n * n - n)), Fr(2 * e * (n - 1) - N, N)) for N, e, l in R["sup"]]; pkt = [Fr(0), Fr(n * R["u"] * 2 ** R["w"])]
        for i in range(len(G)):
            for j in range(i): 
                if G[i][1] != G[j][1]: q = (G[j][0] - G[i][0]) / (G[i][1] - G[j][1]); pkt += [q] if 0 <= q <= pkt[1] else []
        aus[n] = min(max(a + b * q for a, b in G) for q in pkt) / (2 * M)
    return aus
if __name__ == "__main__":
    r = pickle.load(open(sys.argv[1], "rb")); R = exakt(r); B = schranken(R, range(1, 260)); print([(n, round(float(B[n] - Fr(7 * n * (n - 3), 6)), 2)) for n in [3, 6, 9, 12, 15, 18, 21, 24, 27, 30, 33, 36, 39, 42, 43, 44, 45, 46, 47, 48, 49, 50, 53, 56, 60, 80, 100, 200]])
    f = lambda n: 7 * ((n - 1) * (n - 2) // 6) - (1, 3, 2)[n % 3]
    def ok(n1):
        for n in range(n1, n1 + 200):
            for k in range(0, n // 3 + 1):
                n0 = n - 3 * k; c0 = B[n0] if n0 >= 1 else Fr(0); c0 = max(c0, Fr(0)); c = -(-c0.numerator // c0.denominator); E0 = Fr(c) - Fr(7 * n0 * (n0 - 3), 6)
                if E0 + k <= Fr(f(n)) - Fr(7 * n * (n - 3), 6) - 1: return (n, k)
        return None
    for n1 in range(30, 70):
        z = ok(n1)
        if z is None: print("genau ab n =", n1); break
        else: print(n1, "scheitert bei n, k =", z)
    if len(sys.argv) > 2: pickle.dump(R, open(sys.argv[2], "wb"))
