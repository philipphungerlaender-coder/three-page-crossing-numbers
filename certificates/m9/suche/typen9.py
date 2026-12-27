"""Typen fuer m = 9: Kosten, Kaesten mit 8 Typen je Teil, Zahl der Kreuzungen mit Tripeln, kurze Listen F0, X1, X2 (9, 10, 11 Kreuzungen mit einem Tripel des Grundkastens).
Ein Typ ist (Luecke, Folge), die Folge steht relativ zur Luecke, ihr Index ist die Summe f_i 3^i."""
import os, re, json
import numpy as np, boxw
HIER = os.path.dirname(os.path.abspath(__file__)); m, n3, n2 = 9, 19683, 512; dig = boxw.dig; msk = np.stack([((dig == p) << np.arange(m)).sum(1) for p in range(3)], 1); B = (np.arange(n2)[:, None] >> np.arange(m)) & 1
c = np.zeros((m, n2, n2), np.int16)
for d in range(m):
    X = np.zeros((m, m), np.int64)
    for i in range(m):
        for j0 in range(m):
            j = (d + j0) % m
            if i != j and ((i >= d) != (j < i)): X[i, j0] = 1
    c[d] = B @ X @ B.T
CC = lambda d, f, h: sum(c[d][msk[f, p], msk[h, p]] for p in range(3))
def kost(d, f, h):
    """Kreuzungen der Folgen f (Luecke 0) und h (Luecke d), in derselben Luecke die bessere Reihenfolge"""
    return CC(d, f, h) if d % 9 else np.minimum(CC(0, f, h), CC(0, h, f))
def cmat(A, B):
    A, B = np.array(A), np.array(B); o = np.zeros((len(A), len(B)), int)
    for i, (g, f) in enumerate(A):
        for d in range(9):
            q = (B[:, 0] - g) % 9 == d
            if q.any(): o[i, q] = kost(d, np.full(q.sum(), f), B[q, 1])
    return o
MITTE = np.array([0, 0, 1, 1, 1, 2, 2]); X8 = [f for f in range(n3) if (dig[f][1:8] == MITTE).all() and not (dig[f][0] == 1 and dig[f][8] == 1)]; ZWEI = [f for f in X8 if (dig[f][0], dig[f][8]) in ((0, 2), (2, 0))]
SIG = boxw.SIG; rho = lambda t: ((t[0] + 3) % 9, int(boxw.bild(SIG, np.array([t[1]]))[0])); TEILE = [[(0, f) for f in X8]]
for _ in range(2): TEILE.append([rho(t) for t in TEILE[-1]])
def tripel(teile):
    """kleinste Zahl der Kreuzungen jedes Typs (Luecke * n3 + Folge) mit drei Typen aus den drei Teilen, minus 9"""
    s = np.zeros(9 * n3, int); al = np.arange(n3)
    for T in teile: s += np.min([np.concatenate([kost((g - t[0]) % 9, np.full(n3, t[1]), al) for g in range(9)]) for t in T], axis=0)
    return s - 9
def lmin():
    """dasselbe je Folge, kleinster Wert ueber alle Kaesten"""
    best = np.full(n3, 99); al = np.arange(n3)
    for p in boxw.PERM:
        T = [boxw.bild(p, np.array(X8)), boxw.bild(p[SIG], np.array(X8)), boxw.bild(p[SIG[SIG]], np.array(X8))]
        for g in range(3): best = np.minimum(best, sum(np.min([kost((3 * j - g) % 9, al, np.full(n3, x)) for x in T[j]], axis=0) for j in range(3)) - 9)
    return best
def listen():
    l = tripel(TEILE); alle = [(g, f) for g in range(9) for f in range(n3)]; return [[alle[i] for i in np.flatnonzero(l == w)] for w in range(3)]
def vertreter(k9):
    """Kosten der 65 Vertreter aus K9/Exact/Data1.lean und die Zuordnung der Typen aus F0 (abbildung.json, mit einer Suche mit Rueckverfolgung bestimmt)"""
    s = open(os.path.join(k9, "Exact", "Data1.lean"), encoding="utf-8").read(); R = int(re.search(r"def R1 : Nat := (0x[0-9a-f]+)", s).group(1), 16); D = np.array([[(R >> (9 * (65 * i + j))) & 511 for j in range(65)] for i in range(65)]); z = json.load(open(os.path.join(HIER, "abbildung.json"))); return D, {(g, f): i for g, f, i in z}
