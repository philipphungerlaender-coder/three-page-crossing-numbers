"""Typen, Kosten und Symmetrien fuer m = 8. Ein Typ ist (Luecke g, Folge f), f als Zahl zur Basis 3, gezaehlt ab der eigenen Luecke."""
import os, sys, itertools
import numpy as np
m = 8; n3 = 3 ** m; n2 = 1 << m; pot = 3 ** np.arange(m); dig = (np.arange(n3)[:, None] // pot) % 3; nd = m // 2 + 1
L0, LIN = 7 / 3, 14 / 3
gew = np.array([1.0 if d == 0 or 2 * d == m else 2.0 for d in range(nd)])            # Gewicht des Abstands d = 0..nd-1 in Summen ueber alle Luecken
msk = np.stack([((dig == p) << np.arange(m)).sum(1) for p in range(3)], 1); _B = (np.arange(n2)[:, None] >> np.arange(m)) & 1
c = np.zeros((m, n2, n2), np.int16)
for d in range(m):
    _X = np.zeros((m, m), np.int64)
    for i in range(m):
        for j0 in range(m):
            j = (d + j0) % m
            if i != j and ((i >= d) != (j < i)): _X[i, j0] = 1
    c[d] = _B @ _X @ _B.T
CC = lambda d, f, h: sum(c[d][msk[f, p], msk[h, p]] for p in range(3))
def kost(d, f, h):
    d %= m; return CC(d, f, h) if d else np.minimum(CC(0, f, h), CC(0, h, f))
PERM = [np.array(p) for p in itertools.permutations(range(3))]; SGN = [1, -1, -1, 1, 1, -1]; BILD = np.stack([p[dig] @ pot for p in PERM]); REV = dig[:, ::-1] @ pot
kan = np.minimum.reduce([np.minimum(b, b[REV]) for b in BILD]); BAHN = np.unique(kan)
wort = lambda f: "".join(map(str, dig[f]))
import wterm; WL = [wterm.W]; IST = [wterm.KL[0] >= 0]
