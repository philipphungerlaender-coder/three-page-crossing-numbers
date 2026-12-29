"""Pruefung des Beweises fuer K_{8,n} ohne Lean, in ganzen Zahlen. Aufruf: python3 pruefe_k8.py <Ordner BookCrossing/K8>
Liest die Lean-Dateien Data1.lean, Data2.lean, Cert.lean, Opt.lean, Short.lean, Vectors.lean, Low.lean, Lower.lean, Better.lean und Main.lean und rechnet nach:
  (1) die 72 x 8 optimalen Typen bilden 48 disjunkte Cluster mit 3 + 6 + 3 Typen, Typen aus verschiedenen Teilen haben Kreuzungszahl 0
  (2) jeder Typ hat mit jedem Tripel des Grundclusters mindestens 7 Kreuzungen, 7 nur Typen der kurzen Liste, 8 nur diese und die Typen der Liste F1
  (3) fuer beide Zertifikate N (lambda + P(s,t) + mu Omega(s,t)) + e (q_s + q_t) <= N M C(s,t) fuer alle Paare von Typen und alle Tripel (N, e, lambda), dazu P(s,s) + mu Omega(s,s) <= q_s
  (4) die Tabelle der Schranken fuer Listen ohne gutes Tripel in Low.lean, und zwar fuer hoechstens 3 Typen (dort nur die triviale Schranke 0) und fuer mindestens 39 Typen
  (5) die Vektoren in Vectors.lean und die Schranke fuer Listen mit einem Typ aus F1, deren uebrige Typen in der kurzen Liste stehen
  (6) die Kosten der Multimengen zu den Zeichnungen in Better.lean (die Reihenfolge der Knoten prueft zeichnung8.py) und die Schlussrechnung fuer alle n
Die Schranken fuer Listen mit 4 bis 15 Typen (Ordner Len und K5/Eight) prueft laengen/pruefe_len.py, die mit 16 bis 38 Typen (Ordner Small und Small1) listen/pruefe_listen.py, die Schranke fuer die kurze Liste (Ordner Exact) genau/pruefe_genau.py."""
import re, sys, time, itertools
from fractions import Fraction as Q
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
def feld(text, bit, laenge):
    x = int(text, 16); assert x < 1 << (bit * laenge); b = np.unpackbits(np.frombuffer(x.to_bytes((bit * laenge + 7) // 8, "little"), np.uint8), bitorder="little")[:bit * laenge].reshape(laenge, bit); return b.astype(np.int64) @ (1 << np.arange(bit, dtype=np.int64))
D = lies("Data1") + lies("Data2"); T = {}
for name, rest in re.findall(r"def (\w+) : Nat → Nat\n((?:  \| \w+ => 0x[0-9a-f]+\n)+)", D): z = re.findall(r"\| (\w+) => (0x[0-9a-f]+)", rest); assert [a for a, _ in z] == [str(g) for g in range(m - 1)] + ["_"]; T[name] = [t for _, t in z]
QT = dict(re.findall(r"def (\w+) : Nat := (0x[0-9a-f]+)", D)); Z = []; K = lies("Cert")
for name, b in re.findall(r"noncomputable def (\w+) : FC where\n((?:  .*\n)+)", K):
    f = {a: c.strip() for a, c in re.findall(r"  (\w+) := (.*)\n", b)}; v, w, M, mu, u = (int(f[a]) for a in ("v", "w", "M", "mu", "u")); assert int(f["k"]) == m - 3 and f["opt"] == "opt"; fam = [x.split() for x in f["fam"].strip("[]").split(", ")]; sup = [tuple(map(int, z)) for z in re.findall(r"\((\d+), (\d+), (\d+)\)", f["sup"])]
    U = {n: np.stack([feld(t, v, N3) for t in T[n]]) - 2 ** (v - 1) for n in {x[3] for x in fam}}; rev = dig[:, ::-1] @ pot; F_ = []
    fam = [(a, n) for a, vv, bb, n in fam if int(vv) == v and int(bb) == int(f["c"]) + 1]; assert len(fam) == 14
    for art, n in fam:                                                              # w1: die Funktion, w2: ihr Spiegelbild
        assert art in ("w1", "w2"); F_.append(U[n] if art == "w1" else np.stack([U[n][-g % m][rev] for g in range(m)]))
    qt = u * feld(QT[f["qt"].split()[-1]], w, N3); Z.append((name, M, mu, u * 2 ** w, qt, sup, np.stack(F_, 2)))
    print(f"{name}: M = {M}, mu = {mu}, {len(fam)} Funktionen (mit Spiegelbildern), Werte bis {max(int(abs(x).max()) for x in U.values())}, Ungleichungen fuer n = {', '.join('unendlich' if e == 0 else str(N // 2 + 1) for N, e, _ in sup)}")
O = [tuple(map(int, z)) for z in re.findall(r"⟨(\d+), (\d+), (\d+), (\d+)⟩", lies("Opt"))]; S = lies("Short"); basis = [[int(x) for x in z.split(",")] for z in re.findall(r"\[([\d, ]+)\]", S[S.index("def base"):S.index("def F")])]; F = {(int(a), int(b)) for a, b in re.findall(r"⟨(\d+), (\d+), \[\]⟩", S)}
print(len(O), "optimale Folgen, Grundcluster", [len(b) for b in basis], "kurze Liste", len(F)); assert len(O) == 72 and len(F) == 249

# ---------- (1) Cluster ----------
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
perm = list(itertools.permutations(range(3))); alle = {frozenset(((l + 3 * p) % m, bild(s, c)) for p in range(3) for c in basis[p]) for l in range(m) for s in perm}
assert alle == {frozenset(t for x in g for t in x) for g in gr.values()}; print("(1) 48 disjunkte Cluster, Bilder des Grundclusters unter Drehungen und Vertauschungen der Seiten: ok")
def W(d, c, c2):
    a, b = cl.get((0, c)), cl.get((d % m, c2)); return 0 if a is None or b is None or a[0] != b[0] else (1 if a[1] == b[1] else -1)

# ---------- (2) gute Tripel ----------
al = np.arange(N3); mi = 99; sieben = set(); summe = []
for d in range(m):
    r = [np.stack([C((d - 3 * p) % m, a, al) for a in basis[p]]) for p in range(3)]; s = sum(x.min(0) for x in r); summe.append(s); mi = min(mi, int(s.min())); sieben |= {(d, int(c)) for c in np.nonzero(s == 7)[0]}
V_ = lies("Vectors"); teil = lambda a, b: V_[V_.index("def " + a):V_.index("def " + b)]
nah = [{int(c): int(v) for c, v in re.findall(r"\((\d+), (\d+)\)", z)} for z in re.findall(r"\[((?:\(\d+, \d+\)(?:, )?)*)\]", teil("near", "V0").split(":=")[1].replace("\n", " ")[1:])]; assert len(nah) == m and all({(d, c) for c, v in nah[d].items() if v == 2} == {(a, c) for a, c in F if a == d} and set(nah[d].values()) <= {1, 2} for d in range(m))
F1 = {(d, c) for d in range(m) for c, v in nah[d].items() if v == 1}; ok = True
for d in range(m):
    w = np.zeros(N3, np.int64)
    for c, v in nah[d].items(): w[c] = v
    ok &= bool((summe[d] + w >= 9).all())
assert mi == 7 and sieben <= F and ok; print("(2) Tripelsummen mindestens 7,", len(sieben), "Typen mit genau 7, alle in der kurzen Liste, alle Typen mit 8 in der kurzen Liste oder unter den", len(F1), "Typen F1: ok")

# ---------- (3) alle Paare ----------
optc = sorted({c for c, _, _, _ in O}); Wo = [np.array([[W(d, a, b) for b in optc] for a in optc], np.int64) for d in range(m)]; po = {c: i for i, c in enumerate(optc)}
for name, M, mu, qmax, qt, sup, V in Z:
    bi = np.stack([sum(s[dig[:, i]] * pot[i] for i in range(m)) for s in (np.array(s) for s in perm)]); Y = np.concatenate([V[:, b, :] for b in bi], 2).astype(np.float64)      # Y[g, f, .]: Werte an (g, sigma f) fuer die sechs Vertauschungen
    assert (np.abs(Y).max() ** 2) * m * Y.shape[2] < 2 ** 52                       # Skalarprodukte in double sind exakt
    dia = np.rint((Y ** 2).sum(2).sum(0)).astype(np.int64)                          # P(s,s), haengt nicht von der Luecke ab
    for i, c in enumerate(optc): dia[c] += mu * Wo[0][i, i]
    assert (dia <= qt).all() and (qt < qmax).all(); kl = [None] * len(sup)
    for d in range(m // 2 + 1):
        for f0 in range(0, N3, 243):
            f = np.arange(f0, min(N3, f0 + 243)); P = np.rint(sum(Y[g][f] @ Y[(g + d) % m].T for g in range(m))).astype(np.int64); a = M * C(d, f[:, None], al[None]) - P
            for i, c in enumerate(f):
                if int(c) in po: a[i, optc] -= mu * Wo[d][po[int(c)]]
            q = qt[f][:, None] + qt[None]
            for j, (N, e, l) in enumerate(sup): x = int((N * (a - l) - e * q).min()); kl[j] = x if kl[j] is None else min(kl[j], x)
        print(f"    {name}, Abstand {d}: kleinste Werte bisher {kl}  ({time.time() - t0:.0f} s)", flush=True)
    assert min(kl) >= 0
print("(3) Ungleichungen fuer alle Paare und fuer die Diagonale: ok")

# ---------- (4) Schranken fuer Listen ohne gutes Tripel, Schluss ----------
def grenze(n):
    """groesstes L mit 6 c - 7 n^2 + 21 n >= L fuer jede Liste ohne gutes Tripel mit n Elementen.  Summe der Ungleichungen: 2 N M c >= N lambda (n^2 - n) + (2 e (n - 1) - N) q, 0 <= q <= n qmax"""
    best = None
    for name, M, mu, qmax, qt, sup, V in Z:
        G = [(Q(l * (n * n - n)), Q(2 * e * (n - 1) - N, N)) for N, e, l in sup]; pkt = {Q(0), Q(n * qmax)}
        for a, b in itertools.combinations(G, 2):
            if a[1] != b[1]:
                x = (b[0] - a[0]) / (a[1] - b[1])
                if 0 <= x <= n * qmax: pkt.add(x)
        c = min(max(a + b * x for a, b in G) for x in pkt) / (2 * M); c = max(0, -(-c.numerator // c.denominator)); L = 6 * c - 7 * n * n + 21 * n; best = L if best is None else max(best, L)
    return best
low = lies("Low"); tab = [int(x) for x in re.search(r"def tab : List Int := \[([^\]]*)\]", low).group(1).split(",")]; rest = int(re.search(r"tab.getD n \((-?\d+)\)", low).group(1)); LB = lambda n: tab[n] if n < len(tab) else rest
fern = [n for n in range(400) if n < 4 or n >= 39]; assert all((grenze(n) if n else 0) >= LB(n) for n in fern)
# ab n = len(tab) genuegen die ersten beiden Ungleichungen des ersten Zertifikats: q herauskuerzen gibt 12 M c - 2 M (7 n^2 - 21 n) >= al n^2 + be n
_, M, _, _, _, sup, _ = Z[0]; (_, e0, l0), (N1, e1, l1) = sup[:2]; assert e0 == 0 and e1 == 1 and 2 * (len(tab) - 1) >= N1; al_, be = 12 * l0 - 28 * M, 84 * M + 6 * (N1 * l1 - (2 + N1) * l0)
assert al_ > 0 and all(al_ * n * n + be * n > 4 * M * (rest - 1) for n in range(len(tab), 400)) and 2 * al_ * 400 + be > 0; print("(4) Tabelle der Schranken fuer n < 4 und n >= 39: ok,", tab, "danach", rest)

# ---------- (5) Listen mit einem Typ aus F1 ----------
K, o, rang, D_, Q_, B_ = map(int, re.search(r"def NK : NC := ⟨(\d+), (\d+), (\d+), (\d+), (\d+), (\d+), 0, 0, 0⟩", V_).groups()); namen = ["V0", "U0", "V1", "U1", "V2", "U2", "VA"]
def vektoren(a, b):
    z = teil(a, b).split(":=")[1]; aus = {}; d = 0; tiefe = 0
    for t in re.finditer(r"⟨(\d+), (\d+), (\d+), \[([\d, ]+)\]⟩|\[|\]", z):
        if t.group(1): v = [int(x) - o for x in t.group(4).split(",")]; assert len(v) == rang and sum(v) + o * rang == int(t.group(2)) and sum(x * x for x in v) == int(t.group(3)); aus[d, int(t.group(1))] = v
        elif t.group(0) == "[": tiefe += 1
        else:
            tiefe -= 1
            if tiefe == 1: d += 1
    assert d == m; return aus
def cmat(A, B): A, B = np.array(A), np.array(B); return np.array([[int(C((h - g) % m, a, b)) for h, b in B] for g, a in A])
for p in range(3):
    VA, UA = vektoren(namen[2 * p], namen[2 * p + 1]), vektoren(namen[2 * p + 1], namen[2 * p + 2]); assert set(VA) == F - {(3 * p, c) for c in basis[p]} and set(UA) == F1
    A, X = sorted(VA), sorted(UA); v, u = np.array([VA[t] for t in A], np.int64), np.array([UA[t] for t in X], np.int64); CA, CX = cmat(A, A), cmat(X, A)
    assert (v @ v.T + 7 * K <= 3 * K * CA + D_).all() and ((v * v).sum(1)[None] + 2 * u @ v.T <= 6 * K * CX + B_).all() and ((u * u).sum(1) <= Q_).all()
# Summe: 6 K c(T) >= (7 K - D)(a^2 - a) - B a - Q fuer a Typen der kurzen Liste und einen Typ aus F1, also n = a + 1
eins = lambda n: (lambda x: -(-x.numerator // x.denominator))(Q((7 * K - D_) * ((n - 1) ** 2 - (n - 1)) - B_ * (n - 1) - Q_, K) - 7 * n * n + 21 * n)
assert all(eins(n) >= -9 for n in range(1, 39)); print("(5) Vektoren: ok, Listen mit bis zu 38 Typen, davon einer aus F1: 6 c - 7 n^2 + 21 n >=", min(eins(n) for n in range(1, 39)))

# ---------- (6) Schluss ----------
r8 = lambda n: (0, 2, 8)[n % 3]; H = lies("Main"); Be = lies("Better"); assert "theorem crossing_number_K8n_exact (n c : Nat) (h : IsBookCrossingNumber 8 n 3 c) : c = formula n := by" in H; kon = int(re.search(r"theorem crossing_number_K8n_lower \(n c : Nat\).*?6 \* c \+ 21 \* n \+ (\d+)", H).group(1))
fl = re.search(r"def formula \(n : Nat\) : Nat := 7 \* \(\(n - 1\) \* \(n - 2\) / 6\) - \(if n < 24 then \[([\d, ]+)\]\.getD n 0 else if n % 3 = 0 then 1 else if n % 3 = 1 then 3 else 2\)", Be); weniger = list(map(int, fl.group(1).split(","))); assert len(weniger) == 24
kps = lambda n: 7 * ((n - 1) * (n - 2) // 6); formel = lambda n: kps(n) - (weniger[n] if n < 24 else {0: 1, 1: 3, 2: 2}[n % 3])
# Zeichnungen fuer 4 <= n < 24: Vielfachheiten von neun Typen (Folgen ab der eigenen Luecke gelesen)
typen = [(int(g), sum(int(f[(int(g) + i) % m]) * 3 ** i for i in range(m))) for g, f in re.findall(r"(\d)\|(\d{8})", Be[Be.index("/-- nine types:"):Be.index("def nplan")])]; assert len(typen) == 9; CT = cmat(typen, typen); vf = {int(n): (eval(k), int(v)) for k, n, v in re.findall(r"=> nine (\[[\d, ]+\]) (\d+) (\d+) ", Be)}; assert sorted(vf) == list(range(4, 24))
for n, (k, v) in vf.items(): assert sum(k) == n and v == formel(n) == sum(CT[i, i] * k[i] * (k[i] - 1) // 2 + sum(CT[i, j] * k[i] * k[j] for j in range(i)) for i in range(9))
# E = 6 c - 7 n^2 + 21 n.  Liste mit n Elementen: k gute Tripel und eine Liste T0 mit j = n - 3 k Elementen ohne gutes Tripel.  Gebraucht E >= r8(n) - 11.
#   alle Tripel haben mindestens 7 j + 2 Kreuzungen mit T0:  E >= E(T0) + 12 k
#   alle Typen von T0 stehen in der kurzen Liste:            E >= r8(n) - 6
#   sonst ein Typ aus F1 und k >= 1:                         E >= E(T0) + 6 k mit E(T0) >= -9 fuer j <= 38 und E(T0) >= LB(j) fuer j >= 39
ab = lambda n1: all(LB(j) + 12 * max(0, -(-(n1 - j) // 3)) >= r8(j) - 11 for j in range(400)) and 6 - 9 >= 8 - 11 and all(LB(j) + 6 >= r8(j) - 11 for j in range(39, 400)); assert ab(24)
assert all(6 * formel(n) == 7 * n * n - 21 * n + r8(n) - 6 for n in range(24, 400)) ; wert = {n: formel(n) for n in range(7, 24)}
for n, v in wert.items():      # E >= e reicht, wenn e hoechstens 6 - 9 und r8(n) - 6 ist
    e = 6 * v - 7 * n * n + 21 * n; assert e <= -3 and e <= r8(n) - 6 and all(LB(n - 3 * k) + 12 * k >= e for k in range(n // 3 + 1))
# n = 4, 5, 6: Mitteln aus K_{6,4}, Listen aus acht Typen fuer K_{5,8} (laengen/pruefe_len.py) und K_{6,8}
nu6 = lambda n: 3 * ((n - 1) * (n - 2) // 6) - (2 if n in (10, 11) else 1 if 4 <= n <= 9 or n in (13, 14, 16, 17) else 0); Fe = lies("Few"); assert formel(4) == -(-28 * nu6(4) // 15) == 4 and formel(5) == 11 and formel(6) == nu6(8) == 20 and all(formel(n) == 0 for n in range(4)) and all("theorem few%d (D : BookDrawing 8 %d 3) : %d ≤ crossings D" % (n, n, formel(n)) in Fe for n in (4, 5, 6))
assert all(7 * n * n <= 6 * formel(n) + 21 * n + kon for n in range(400))
print("(6) Zeichnungen fuer n = 4 bis 23: ok; genau fuer alle n:", ", ".join(f"{n}: {formel(n)}" for n in range(4, 25)), f"; fuer alle n: 6 c >= 7 n^2 - 21 n - {kon}"); print(f"alles bestaetigt ({time.time() - t0:.0f} s)")
