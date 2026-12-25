"""Ganzzahlige Gitter: Kern, Loesung von A x = b, naechster Punkt (Babai)."""
import numpy as np
from flint import fmpz_mat
def lll(rows): return [[int(x) for x in r] for r in fmpz_mat(rows).lll().tolist()]
def kern(A, C=2 ** 80):
    """A: m x n (ganzzahlig). Rueckgabe: LLL-reduzierte Basis von {x : A x = 0} (Zeilen) und Basis eines Komplements mit den Bildern A x."""
    m, n = len(A), len(A[0]); R = lll([[C * A[i][j] for i in range(m)] + [int(j == k) for k in range(n)] for j in range(n)]); K = [r[m:] for r in R if not any(r[:m])]; B = [(r[m:], [x // C for x in r[:m]]) for r in R if any(r[:m])]; return K, B
def loese(B, b):
    """ganzzahlige Loesung von A x = b aus dem Komplement B; None, falls es keine gibt"""
    from fractions import Fraction as Fr
    k = len(B); m = len(b); M = [[Fr(B[j][1][i]) for j in range(k)] + [Fr(b[i])] for i in range(m)]; r = 0; piv = []
    for c in range(k):
        p = next((i for i in range(r, m) if M[i][c]), None)
        if p is None: return None
        M[r], M[p] = M[p], M[r]; q = M[r][c]; M[r] = [x / q for x in M[r]]
        for i in range(m):
            if i != r and M[i][c]: q = M[i][c]; M[i] = [x - q * y for x, y in zip(M[i], M[r])]
        r += 1
    if any(M[i][k] for i in range(r, m)): return None
    z = [M[i][k] for i in range(k)]
    if any(x.denominator != 1 for x in z): return [x.denominator for x in z]
    n = len(B[0][0]); return [sum(int(z[j]) * B[j][0][i] for j in range(k)) for i in range(n)]
class Naechster:
    """Gitter K (Zeilen) mit Einbettung emb (n x p, Gleitkomma): naechster Punkt x0 + K-Kombination zu einem Ziel im Einbettungsraum"""
    def __init__(s, K, emb):
        emb = np.asarray(emb, float); s.emb = emb; sc = 2 ** 30 / np.abs(emb).max(); R = np.rint(np.array(K, float) @ emb * sc); M = fmpz_mat([[int(x) for x in r] + [int(i == j) for j in range(len(K))] for i, r in enumerate(R)]).lll().tolist(); p = emb.shape[1]; Tr = [[int(x) for x in r[p:]] for r in M]
        s.K = [[sum(t[i] * K[i][j] for i in range(len(K))) for j in range(len(K[0]))] for t in Tr]; s.Kf = np.array(s.K, float); s.E = s.Kf @ emb; s.Q, s.R = np.linalg.qr(s.E.T)
    def punkt(s, x0, ziel, runden=4):
        x = [int(a) for a in x0]; ziel = np.asarray(ziel, float)
        for _ in range(runden):
            d = ziel - np.array([float(a) for a in x]) @ s.emb; y = s.Q.T @ d; c = np.zeros(len(s.K)); 
            for i in range(len(s.K) - 1, -1, -1): c[i] = np.rint((y[i] - s.R[i, i + 1:] @ c[i + 1:]) / s.R[i, i])
            if not c.any(): break
            for i, ci in enumerate(c):
                if ci: x = [a + int(ci) * b for a, b in zip(x, s.K[i])]
        return x, float(np.abs(ziel - np.array([float(a) for a in x]) @ s.emb).max())
