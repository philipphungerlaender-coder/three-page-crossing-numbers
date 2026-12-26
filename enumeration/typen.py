"""Typenmodell fuer k-Seiten-Zeichnungen von K_{m,n} bei festem m.

Die m A-Knoten liegen fest auf dem Kreis (Spine zyklisch gelesen). Ein B-Knoten ist
bestimmt durch seine Luecke g (unmittelbar vor A-Knoten g) und die Seitenbelegung
f: A -> {0..k-1} seines Sterns. Von einem B-Knoten b in Luecke g aus gelesen haben
die A-Knoten die Positionen pos(a) = (a-g) mod m. Liegt b' so, dass d A-Knoten
zwischen b und b' liegen, kreuzen die Kanten (a,b) und (a',b') genau dann, wenn
genau eine der Aussagen "b' kommt vor a" (pos(a) >= d) und "a' kommt vor a"
(pos(a') < pos(a)) gilt. In derselben Luecke haengt der Wert von der Reihenfolge ab:
b vor b' entspricht d = 0, b' vor b entspricht d = m.

C        Kosten je Typenpaar, in derselben Luecke das Minimum beider Reihenfolgen
C0       Kosten, wenn in derselben Luecke der erste Typ zuerst kommt

nu_k(K_{m,n}) >= (n^2 q - n max diag C)/2 mit q = min x'Cx ueber dem Simplex.
"""
import itertools

import numpy as np


def typen(m, k):
    F = np.array(list(itertools.product(range(k), repeat=m)), dtype=np.int8)
    return F


def kostenmatrix(m, k):
    F = typen(m, k)
    nf = len(F)
    one = np.zeros((nf, m, k), dtype=np.int32)
    for s in range(k):
        one[:, :, s] = F == s
    flat = one.reshape(nf, m * k)
    I = np.eye(k, dtype=np.int32)
    N = m * nf
    C0 = np.zeros((N, N), dtype=np.int16)
    C1 = np.zeros((N, N), dtype=np.int16)
    for g in range(m):
        pos = [(a - g) % m for a in range(m)]
        for h in range(m):
            d = (h - g) % m
            def block(dd):
                M = np.zeros((m, m), dtype=np.int32)
                for a in range(m):
                    for b in range(m):
                        if a != b and ((pos[a] >= dd) != (pos[b] < pos[a])):
                            M[a, b] = 1
                return flat @ np.kron(M, I) @ flat.T
            X = block(d)
            C0[g * nf:(g + 1) * nf, h * nf:(h + 1) * nf] = X
            C1[g * nf:(g + 1) * nf, h * nf:(h + 1) * nf] = block(m) if d == 0 else X
    C = np.minimum(C0, C1)
    return F, C, C0


def name(t, F):
    nf = len(F)
    return f"L{t // nf}:" + "".join(map(str, F[t % nf]))


if __name__ == "__main__":
    import sys
    m, k = int(sys.argv[1]), int(sys.argv[2])
    F, C, C0 = kostenmatrix(m, k)
    print("Typen", C.shape[0], "symmetrisch", bool((C == C.T).all()), "Diagonale min/max", C.diagonal().min(), C.diagonal().max(), "Eintraege min/max", C.min(), C.max())
