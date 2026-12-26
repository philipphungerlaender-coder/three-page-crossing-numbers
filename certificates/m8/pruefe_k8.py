"""Pruefung des Zertifikats fuer K_{8,n}, n >= 198, ohne Lean, in ganzen Zahlen. Aufruf: python3 pruefe_k8_198.py <Ordner BookCrossing/K8>
Liest Data.lean, Opt.lean und Short.lean und rechnet nach:
  (1) M C(s,t) >= 7 M/3 + P(s,t) + mu W(s,t) fuer alle Paare von Typen (P = Summe der Quadrate, W = Clusterterm)
  (2) die erste Funktion ist 2 C(t,t) - 13
  (3) die 72 x 8 optimalen Typen bilden 48 disjunkte Cluster mit 3 + 6 + 3 Typen, Typen aus verschiedenen Teilen haben Kreuzungszahl 0
  (4) jeder Typ hat mit jedem Tripel des Grundclusters mindestens 7 Kreuzungen, und genau 7 nur, wenn er in der kurzen Liste steht
  (5) die Schlussrechnung 12 c >= 14 n^2 - 39 n - 600 und der Vergleich mit der Formel ab n = 198
Die Schranke fuer die kurze Liste (Exact.lean) prueft das Programm aus programme_m8.zip."""
import re, sys, time
import numpy as np
ordner = sys.argv[1]; lies = lambda n: open(f"{ordner}/{n}.lean", encoding="utf-8").read(); m = 8; N2, N3 = 2 ** m, 3 ** m; t0 = time.time()
dig = (np.arange(N3)[:, None] // 3 ** np.arange(m)) % 3; masken = np.stack([((dig == p) << np.arange(m)).sum(1) for p in range(3)], 1); pot = 3 ** np.arange(m)

# ---------- Kreuzungen, direkt aus der Lage auf dem Kreis ----------
def kreuzt(a, b, c, d):
    """Kreuzen die Sehnen ab und cd (vier verschiedene Punkte)?"""
    a, b = min(a, b), max(a, b); return (a < c < b) != (a < d < b)
def paare(d):
    """X[i,j] = 1, wenn die Kanten x-a_i und y-a_j auf derselben Seite kreuzen; x liegt vor a_0, y im Abstand d (bei d = 0 gleich hinter x).
    i zaehlt von der Luecke von x, j von der Luecke von y aus."""
    ax = [2 * k + 1.0 for k in range(m)]; x = 0.0; y = 2 * d + 0.5 if d else 0.5; X = np.zeros((m, m), np.int64)
    for i in range(m):
        for j in range(m):
            k = (d + j) % m
            if k != i: X[i, j] = kreuzt(x, ax[i], y, ax[k])
    return X
bits = (np.arange(N2)[:, None] >> np.arange(m)) & 1
CS = np.stack([bits @ paare(d) @ bits.T for d in range(m)])                    # Kreuzungen je Paar von Kantenmengen
def C(d, f, g):
    """Kreuzungszahlen fuer Folgen f, g (Zahlen oder Felder) im Abstand d; in derselben Luecke die bessere Reihenfolge"""
    w = lambda d, f, g: sum(CS[d][masken[f, p], masken[g, p]] for p in range(3))
    return np.minimum(w(0, f, g), w(0, g, f)) if d == 0 else w(d, f, g)

# ---------- Daten ----------
D = lies("Data")
def tafeln(text):
    aus = []
    for e, o, v, L in re.findall(r"⟨(\d+), (\d+), tab (\d+) \[([^\]]*)\]⟩", text):
        e, o, v = int(e), int(o), int(v); T = []
        for h in L.split(","): x = int(h, 16); assert x < 1 << (v * N2); T.append([(x >> (v * k)) & ((1 << v) - 1) for k in range(N2)])
        T = np.array(T, np.int64); assert T.max() < 2 * o; aus.append((e, T - o))
    return aus
teil = lambda a, b: D[D.index(a):D.index(b)]
V1 = tafeln(teil("def v1 ", "def rT "))[0]; RT = tafeln(teil("def rT ", "def rS ")); RS = tafeln(teil("def rS ", "def kT ")); KT = tafeln(teil("def kT ", "def kS ")); KS = tafeln(teil("def kS ", "def C8 "))
_, _, M, lam = map(int, re.search(r"C8 : CC := ⟨(\d+), (\d+), (\d+), (\d+), rT, rS, v1 :: kT, kS⟩", D).groups()); mu = int(re.search(r"def mu : Nat := (\d+)", D).group(1))
print(f"M = {M}, lam = {lam}, mu = {mu}, Funktionen {len(RT)} + {len(KT)} + 1 und {len(RS)} + {len(KS)}"); assert 3 * lam == 7 * M and 1600 * V1[0] == M and all(T.shape[0] == m for _, T in RT + RS) and all(T.shape[0] == 1 for _, T in KT + KS)
O = [tuple(map(int, z)) for z in re.findall(r"⟨(\d+), (\d+), (\d+), (\d+)⟩", lies("Opt"))]; S = lies("Short"); basis = [[int(x) for x in z.split(",")] for z in re.findall(r"\[([\d, ]+)\]", S[S.index("def base"):S.index("def F")])]; F = {(int(a), int(b)) for a, b in re.findall(r"⟨(\d+), (\d+), \[\]⟩", S)}
print(len(O), "optimale Folgen, Grundcluster", [len(b) for b in basis], "kurze Liste", len(F)); assert len(O) == 72 and len(F) == 249

# ---------- (3) Cluster ----------
cl = {}                                                                       # Typ (Luecke, Folge) -> (Cluster, Teil)
for c, g, k, p in O:
    assert g == 3 * p
    for l in range(m): cl[l, c] = (((l - g) % m) * 6 + k, p)
gr = {}
for t, (k, p) in cl.items(): gr.setdefault(k, [[], [], []])[p].append(t)
assert len(cl) == 576 and sorted(gr) == list(range(48)) and all([len(x) for x in g] == [3, 6, 3] for g in gr.values())
for g in gr.values():
    for a in range(3):
        for b in range(a + 1, 3):
            for l, c in g[a]:
                for l2, c2 in g[b]: assert C((l2 - l) % m, c, c2) == 0
def bild(s, c): return int(sum(s[x] * q for x, q in zip(dig[c], pot)))
import itertools
W0 = {frozenset((3 * p, c) for p in range(3) for c in basis[p])}; perm = list(itertools.permutations(range(3))); alle = {frozenset(((l + g) % m, bild(s, c)) for p in range(3) for c in basis[p] for g in [3 * p]) for l in range(m) for s in perm}
assert alle == {frozenset(t for x in g for t in x) for g in gr.values()}; print("(3) 48 disjunkte Cluster, Bilder des Grundclusters unter Drehungen und Vertauschungen der Seiten: ok")
def W(d, c, c2):
    a, b = cl.get((0, c)), cl.get((d % m, c2)); return 0 if a is None or b is None or a[0] != b[0] else (1 if a[1] == b[1] else -1)

# ---------- (1) alle Paare ----------
kl = None; optc = {c for c, _, _, _ in O}; grenze = 2 ** 62
for d in range(m // 2 + 1):
    A = V1[0] * np.outer(V1[1][0], V1[1][0]); B = np.zeros((N2, N2), np.int64); gro = float(np.abs(A).max())
    for L, Z in ((RT, "A"), (KT, "A"), (RS, "B"), (KS, "B")):
        for e, T in L:
            Q = e * (T.T @ np.roll(T, -d, axis=0)) if T.shape[0] == m else e * np.outer(T[0], T[0]); gro += float(e) * m * float(np.abs(T).max()) ** 2
            if Z == "A": A = A + Q
            else: B = B + Q
    assert 10 * gro + 64 * M < grenze                                          # kein Ueberlauf
    # gleiche Seite: M C - A - 2 B, verschiedene Seiten: -(A - B)
    G = M * CS[d] - A - 2 * B; H = B - A; K0 = [G[masken[:, p]][:, :] for p in range(3)]
    for f0 in range(0, N3, 243):
        f = np.arange(f0, min(N3, f0 + 243)); val = np.full((len(f), N3), -lam, np.int64)
        for p in range(3):
            Z = G[masken[f, p]] + H[masken[f, (p + 1) % 3]] + H[masken[f, (p + 2) % 3]]; val += Z[:, masken[:, p]]
        for i, c in enumerate(f):
            if int(c) in optc:
                for c2 in optc: val[i, c2] -= mu * W(d, int(c), c2)
        x = int(val.min()); kl = x if kl is None else min(kl, x)
    print(f"    Abstand {d}: kleinster Wert bisher {kl}  ({time.time() - t0:.0f} s)", flush=True)
assert kl >= 0; print("(1) Ungleichung fuer alle Paare: ok, kleinster Wert", kl, "=", kl / M, "M")

# ---------- (2) ----------
al = np.arange(N3); v = sum(V1[1][0][masken[:, p]] for p in range(3)); assert (v == 2 * C(0, al, al) - 13).all(); print("(2) erste Funktion = 2 C(t,t) - 13: ok")

# ---------- (4) ----------
mi = 99; sieben = set()
for d in range(m):
    r = [np.stack([C(d, a, al) if d % m != 0 else C(0, a, al) for a in basis[0]]), np.stack([C((d - 3) % m, a, al) for a in basis[1]]), np.stack([C((d - 6) % m, a, al) for a in basis[2]])]
    s = sum(x.min(0) for x in r); mi = min(mi, int(s.min())); sieben |= {(d, int(c)) for c in np.nonzero(s == 7)[0]}
assert mi == 7 and sieben <= F; print("(4) Tripelsummen mindestens 7,", len(sieben), "Typen mit genau 7, alle in der kurzen Liste: ok")

# ---------- (5) ----------
# lam n^2 + (M/1600) s^2 <= M (2 c + A), A = Summe C(t,t), s = 2 A - 13 n; 3 (s - 400)^2 >= 0 gibt 12 c >= 14 n^2 - 39 n - 600
from fractions import Fraction as Q
for n in range(1, 400):
    for s in range(-13 * n, 4000, 7):
        A = Q(s + 13 * n, 2); c = (Q(7, 3) * n * n + Q(s * s, 1600) - A) / 2; assert 12 * c >= 14 * n * n - 39 * n - 600
formel = lambda n: 7 * ((n - 1) * (n - 2) // 6) - {0: 1, 1: 3, 2: 2}[n % 3]
ab = [n for n in range(4, 5000) if -((-(14 * n * n - 39 * n - 600)) // 12) >= formel(n)]; assert set(range(198, 5000)) <= set(ab) and 197 not in ab; print("(5) Schlussrechnung: ok, die Schranke erreicht die Formel fuer alle n >= 198, nicht fuer n = 197"); print(f"alles bestaetigt ({time.time() - t0:.0f} s)")
