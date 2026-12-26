"""Exaktes Zertifikat fuer m = 8 aus einer numerischen Loesung mit Abstand t > 0.
P^ = 9 (A-Teil) + eB (B-Teil) + 3 e_j (kleine Korrekturen auf den optimalen Typen) + Pakete (Skalen B und 1), alles ganzzahlig;
W^ = w^_s + w^_t - sum g^ g^, Ungleichung M W^ (3 C - 7) - P^ >= 0, Gleichheit an den erzwungenen Paaren."""
from funk8 import *
from elim import zeile, BV, BN, OB, IP
from wgitter import eliminiere
import pickle, time, flint
E_ = pickle.load(open("erzw.pkl", "rb"))
T_, O_, K_ = pickle.load(open("klassen.pkl", "rb")); NAME, _ = pickle.load(open("namen.pkl", "rb"))
P201, P120 = (2, 0, 1), (1, 2, 0); X6 = SM["A"][2]
# ---------- Klassenwerte ----------
def tafelT(u):
    """u [2, 8]: Werte auf A_r, a_r -> ganzzahlige Tafel (Normalform, 0 ausserhalb der Sondermengen)"""
    a = np.zeros((8, 256), object); a[:] = 0
    for r in range(8):
        w = {"A": u[0][r], "a": u[1][r], "B": -u[0][(r - 5) % 8] - u[1][(r - 3) % 8]}
        for k in "AaB":
            for x in SM[k][1]: a[r, x] = w[k]
    return a
def farbenB(u, r):
    """u [2, 8, 3] Farbwerte auf A_r, a_r -> Farbwerte auf B_r"""
    g = (r - 5) % 8; return [-u[0][g][P201[q]] - u[1][(g + 2) % 8][P120[q]] for q in range(3)]
def tafelS(u):
    a = np.zeros((8, 256), object); a[:] = 0
    for r in range(8):
        A, c, B = u[0][r], u[1][r], farbenB(u, r); X2 = B[2] - B[0]; W = {}
        for l, v in ((SM["A"][0], A[2] - A[0]), (SM["A"][1], A[1] - A[0]), (SM["a"][0], X2), (SM["B"][1], B[1] - B[0]), (SM["a"][1], X2 + c[1] - c[2]), (SM["A"][2], 0), (SM["a"][2], X2 + c[0] - c[2])):
            for x in l: a[r, x] = v
    return a
def ausT(phi):
    return [[phi[r, SM["A"][1][0]] for r in range(8)], [phi[r, SM["a"][1][0]] for r in range(8)]]
def ausS(phi):
    """Farbwerte (normiert: A Farbe 0 und a Farbe 2 gleich 0)"""
    v = lambda r, l: phi[r, l[0]]
    return [[[0, v(r, SM["A"][1]) - v(r, X6), v(r, SM["A"][0]) - v(r, X6)] for r in range(8)], [[v(r, SM["a"][2]) - v(r, SM["a"][0]), v(r, SM["a"][1]) - v(r, SM["a"][0]), 0] for r in range(8)]]
# Vektoren: T 16 = (A_r, a_r); S 32 = (A_r Farbe 1, 2; a_r Farbe 0, 1)
def vecT(u): return [u[k][r] for k in range(2) for r in range(8)]
def vecS(u): return [u[0][r][c] for r in range(8) for c in (1, 2)] + [u[1][r][c] for r in range(8) for c in (0, 1)]
def uT(v): return [list(v[:8]), list(v[8:])]
def uS(v): return [[[0, v[2 * r], v[2 * r + 1]] for r in range(8)], [[v[16 + 2 * r], v[17 + 2 * r], 0] for r in range(8)]]
# ---------- erzwungene Werte auf O x O als quadratische Formen ----------
def typlin(k, r, p):
    """Linearformen der Klasse (k, r, Perm p): T-Zeile (16), S-Zeilen (3 x 32) der Seitenwerte"""
    t = np.zeros(16, int); s = np.zeros((3, 32), int)
    def dazu(k, r, p, v):
        q = IP(p); t[8 * (k == "a") + r % 8] += v
        for seite in range(3):
            c = q[seite]
            if k == "A" and c in (1, 2): s[seite, 2 * (r % 8) + c - 1] += v
            if k == "a" and c in (0, 1): s[seite, 16 + 2 * (r % 8) + c] += v
    if k in "Aa": dazu(k, r, p, 1)
    else:                                                      # B_{g+5}^{q o 201} = -(A_g^q + a_{g+2}^{q o 120})
        i = IP(P201); q = tuple(p[i[c]] for c in range(3)); dazu("A", r - 5, q, -1); dazu("a", r - 3, tuple(q[P120[c]] for c in range(3)), -1)
    return t, s
def rollT(t, r): return np.concatenate([np.roll(t[:8], r), np.roll(t[8:], r)])
def rollS(s, r): return np.concatenate([np.roll(s[..., :16], 2 * r, -1), np.roll(s[..., 16:], 2 * r, -1)], -1)
def formen(x, y):
    """symmetrische Matrizen Q^T, Q^S: sum_r Wert(x + r) Wert(y + r) = u' Q u"""
    (t1, s1), (t2, s2) = typlin(*x), typlin(*y); QT = np.zeros((16, 16), int); QS = np.zeros((32, 32), int)
    for r in range(8):
        a, b = rollT(t1, r), rollT(t2, r); QT += np.outer(a, b); a, b = rollS(s1, r), rollS(s2, r)
        for p, q in ((0, 1), (0, 2), (1, 2)): QS += np.outer(a[p] - a[q], b[p] - b[q])
    return QT + QT.T, QS + QS.T                                # doppelt: u' Q u / 2 ist die Form
OF = {}
for (a, h, f), C in E_.items():
    if (h, f) in set(O_): pass
kn_ = {t: k for k, v in enumerate(K_) for t in [O_[i] for i in v]}
for (a, h, f), C in E_.items():
    if (h, f) in kn_:
        g, b, p = NAME[kn_[(h, f)]]; OF.setdefault((a, (b, h, tuple(int(c) for c in p))), set()).add(C)
OF = [(a, y, min(C)) for a, y, C in [(k[0], k[1], v) for k, v in OF.items()]]
QF = [formen((a, 0, (0, 1, 2)), y) for a, y, C in OF]; ZF = [3 * C - 7 for _, _, C in OF]
def werteO(vT, vS):
    """Werte sum_k u' Q u / 2 an den erzwungenen Paaren (exakt)"""
    aus = []
    for QT, QS in QF:
        w = 0
        for v in vT: w += sum(int(QT[i, j]) * v[i] * v[j] for i in range(16) for j in range(16) if QT[i, j])
        for v in vS: w += sum(int(QS[i, j]) * v[i] * v[j] for i in range(32) for j in range(32) if QS[i, j])
        assert w % 2 == 0; aus.append(w // 2)
    return aus

# ---------- Gewichte ----------
def gewichte_exakt(w, u):
    """ganzzahlige Gewichte w^ (Einheit u auf optimalen Bahnen), die alle Bedingungen genau erfuellen, nahe an u * w"""
    V, L, H = pickle.load(open("wgitter.pkl", "rb")); n = len(V) + 1; wh = np.array([int(round(float(x) * u)) for x in w], dtype=object); wh[OB] = u
    # Teilgitter mit letzter Koordinate 0
    A = flint.fmpz_mat([[z[-1]] + z for z in L]).hnf(); B = [[int(A[i, j]) for j in range(1, n + 1)] for i in range(len(L)) if int(A[i, 0]) == 0]; B = flint.fmpz_mat(B).lll(); B = np.array([[int(B[i, j]) for j in range(n)] for i in range(len(L) - 1)], dtype=object); assert all(b[-1] == 0 for b in B)
    soll = np.array([float(w[b]) * u - u for b in V] + [0.0]); Bf = B.astype(float); c = np.zeros(len(B), dtype=object)
    for _ in range(3):
        rest = soll - (c @ B).astype(float); q = np.linalg.lstsq(Bf.T, rest, rcond=None)[0]; c = c + np.array([int(round(x)) for x in q], dtype=object)
    x = u + c @ B; assert x[-1] == u; ab = max(abs(float(a) - float(b) - u) for a, b in zip(x[:-1], soll[:-1]))
    for i, b in enumerate(V): wh[b] = int(x[i])
    for h in H: assert sum(a * b for a, b in zip(h, list(x[:-1]) + [u])) == 0
    print("Gewichte: groesste Abweichung (relativ zur Einheit)", ab / u); return wh
# ---------- Zeilenwerte ----------
def grundfarben(x): return {"A": MSK[KLA["A"]], "a": MSK[KLA["a"]]}[x]
def zeilenwert(FT, FS, x, h, f):
    """sum_k e_k (Form von x_0^id mit dem Typ (h, f)), exakt; FT, FS: Listen (e, Tafel [8, 256] object); x in A, a oder B"""
    m0 = MSK[KLA[x]]; m1 = MSK[f]; w = 0
    for e, a in FT:
        for r in range(8): w += e * (a[r, m0[0]] + a[r, m0[1]] + a[r, m0[2]]) * (a[(r + h) % 8, m1[0]] + a[(r + h) % 8, m1[1]] + a[(r + h) % 8, m1[2]])
    for e, b in FS:
        for r in range(8):
            v = [b[r, i] for i in m0]; q = [b[(r + h) % 8, i] for i in m1]; w += e * (3 * sum(i * j for i, j in zip(v, q)) - sum(v) * sum(q))
    return w
def babai(G, ziel):
    """ganzzahliges d mit d G nahe an ziel (G: Zeilen = Erzeuger, ganzzahlig, dtype object), kurze d: LLL auf [I | K G], Rundung; Rueckgabe d"""
    n, k = G.shape; K = 1; mx = max(abs(int(x)) for x in G.reshape(-1)) if G.size else 0
    if mx == 0: return np.zeros(n, dtype=object)
    M = flint.fmpz_mat([[int(i == j) for j in range(n)] + [int(x) for x in G[i]] for i in range(n)]).lll(); M = [[int(M[i, j]) for j in range(n + k)] for i in range(n)]
    # Babai mit Gram-Schmidt in Gleitkommazahlen
    Mf = np.array(M, float); Q = np.zeros_like(Mf)
    for i in range(n):
        v = Mf[i].copy()
        for _ in range(2): v -= Q[:i].T @ (Q[:i] @ v)
        Q[i] = v / np.linalg.norm(v)
    t = np.array([0] * n + [int(x) for x in ziel], dtype=object); c = np.zeros(n, dtype=object)
    for i in range(n - 1, -1, -1):
        r_ = np.array([float(x) for x in t]); a = int(round((Q[i] @ r_) / (Q[i] @ Mf[i]))); 
        if a: t = t - a * np.array(M[i], dtype=object); c[i] = a
    d = -t[:n]; return d
