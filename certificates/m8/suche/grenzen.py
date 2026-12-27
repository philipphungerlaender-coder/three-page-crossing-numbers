"""Schranken fuer 6 E = 6 c - 7 n^2 + 21 n aus einem Zertifikat, je Listenlaenge n."""
import sys, os, pickle
from fractions import Fraction as Fr
def grenzen(R, n):
    """bestes ganzzahliges L mit 6 c - 7 n^2 + 21 n >= L aus zwei Ungleichungen (Q >= 0)"""
    M = R["M"]; G = [(Fr(l * (n * n - n)), Fr(2 * e * (n - 1) - N, N)) for N, e, l in R["sup"]]; QM = n * R["u"] * 2 ** R["w"]; pkt = [Fr(0), Fr(QM)]
    for i in range(len(G)):
        for j in range(i):
            if G[i][1] != G[j][1]:
                q = (G[j][0] - G[i][0]) / (G[i][1] - G[j][1])
                if 0 <= q <= QM: pkt.append(q)
    best = None
    for q in pkt:
        v = max(a + b * q for a, b in G)
        # nur gueltig, wenn dort das Minimum der konvexen Funktion liegt
        best = v if best is None else min(best, v)
    c = best / (2 * M); x = 6 * c - 7 * n * n + 21 * n; return -(-x.numerator // x.denominator)
r8 = lambda n: (0, 2, 8)[n % 3]
def schwelle(LB, L):
    for n1 in range(24, 100):
        if all(LB(n0) + 6 * k >= r8(n0) - 11 for n0 in range(0, 400) for k in [max(0, -(-(n1 - n0) // 3))]): return n1
    return None
if __name__ == "__main__":
    R = pickle.load(open(sys.argv[1], "rb")); LB = {n: grenzen(R, n) if n else 0 for n in range(0, 3000)}; print({n: LB[n] for n in list(range(0, 70)) + [100, 200, 500, 1000, 2999]}, min(LB.values())); print("genau ab", schwelle(lambda n: LB[n], None))
