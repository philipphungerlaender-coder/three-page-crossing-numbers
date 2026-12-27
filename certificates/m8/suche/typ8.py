"""Typen fuer m = 8: Kosten, Grundcluster, Zahl der Kreuzungen mit Tripeln des Grundclusters, kurze Liste F und die Typen mit genau einer Kreuzung mehr (F1)"""
import os, re
import numpy as np
from basis import kost, dig, n3, m, pot
K8 = os.environ.get("K8", "../../../BookCrossing/K8")                       # Ordner mit Short.lean
S = open(K8 + "/Short.lean", encoding="utf-8").read(); BASE = [[int(x) for x in z.split(",")] for z in re.findall(r"\[([\d, ]+)\]", S[S.index("def base"):S.index("def F")])]; F = [(int(a), int(b)) for a, b in re.findall(r"⟨(\d+), (\d+), \[\]⟩", S)]
TEILE = [[(3 * p, c) for c in BASE[p]] for p in range(3)]; al = np.arange(n3)
def cmat(A, B):
    A, B = np.array(A), np.array(B); o = np.zeros((len(A), len(B)), int)
    for i, (g, f) in enumerate(A):
        for d in range(m):
            q = (B[:, 0] - g) % m == d
            if q.any(): o[i, q] = kost(d, np.full(q.sum(), f), B[q, 1])
    return o
R = np.zeros((m, n3), int)
for T in TEILE: R += np.min([np.stack([kost((g - t[0]) % m, np.full(n3, t[1]), al) for g in range(m)]) for t in T], axis=0)
R -= 7
F1 = [(g, int(f)) for g in range(m) for f in np.flatnonzero(R[g] == 1)]; F1 = [t for t in F1 if t not in set(F)]; F0 = [(g, int(f)) for g in range(m) for f in np.flatnonzero(R[g] == 0)]
if __name__ == "__main__":
    print(R.min(), "F", len(F), "genau 7:", len(F0), set(F0) <= set(F), "F1", len(F1), "je Luecke", np.bincount([g for g, _ in F1], minlength=8), "in F mit r=1:", sum(R[g, f] == 1 for g, f in F), "r=2:", int((R == 2).sum()))
