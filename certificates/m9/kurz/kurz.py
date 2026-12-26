"""Daten fuer die beiden kurzen Listen bei m = 9 (Abschnitt 5 im Paper): schreibt BookCrossing/K9/Exact/Data*.lean, Forms*.lean, Run*.lean und Parts*.lean.

 1. Listen L1 und L2 aus K9/Data.lean lesen, Kosten aus der Definition ausrechnen.
 2. Dominierte Typen streichen: s faellt weg, wenn ein anderer verbliebener Typ r mit C(r, t) <= C(s, t) fuer alle verbliebenen t existiert.
 3. Gute Tripel (paarweise Kosten 0, zusammen Kosten >= 9 mit jedem Typ) zu Produkten X x Y x Z zusammenfassen, das Produkt mit der besten Schranke nehmen.
 4. Fuer die Typen ausserhalb von X, Y und Z je eine quadratische Form: semidefinites Programm (Clarabel), danach ganzzahlig gerundet und exakt geprueft.
 5. Die Suche durch alle Mengen mit hoechstens 7 Typen in Teile von einigen Sekunden aufteilen (gewicht.cpp zaehlt die Schritte).

Aufruf: g++ -O2 -o gewicht gewicht.cpp && python3 kurz.py <Ordner BookCrossing/K9>     (NumPy, SciPy, Clarabel; rund fuenf Minuten)"""
import os, re, subprocess, sys, time
from itertools import product
import clarabel, numpy as np
from scipy import sparse
ORT = sys.argv[1]; ZIEL = f"{ORT}/Exact"; M = 9; STUFEN = [2, 6, 12, 21, 32, 46]; GRENZE = 40000; T0 = time.time(); KOPF = "/-! Created by `certificates/m9/kurz/kurz.py`. -/\n"

# ---------------------------------------------------------------- Listen und Kosten
def liste(nr):
    s = open(f"{ORT}/Data.lean").read(); s = s[s.index(f"def L{nr} : "):]; e = min(x for x in (s.find("\n/--"), s.find("\ndef ", 5), s.find("\nend ")) if x > 0); return [(int(d), int(c)) for d, c in re.findall(r"⟨(\d+), (\d+), \[", s[:e])]
def kosten(F):
    """Kreuzungen je Paar; ein Eintrag ist (Abstand der Luecke, Seiten relativ zur Luecke als Zahl zur Basis 3)"""
    def kreuz(d, i, j):
        p, q = i, (d + j) % M; y, z = -0.5, d - 0.4; a, b = sorted((y, p)); c, e = sorted((z, q)); return int(p != q and (a < c < b < e or c < a < e < b))
    X = np.array([[[kreuz(d, i, j) for j in range(M)] for i in range(M)] for d in range(M)]); P = np.array([[[(c // 3 ** i) % 3 == q for i in range(M)] for q in range(3)] for _, c in F], int); n = len(F); C = np.zeros((n, n), int)
    f = lambda d, a, b: int(sum(P[a, q] @ X[d] @ P[b, q] for q in range(3)))
    for a, b in product(range(n), repeat=2): da, db = F[a][0], F[b][0]; C[a, b] = f(db - da, a, b) if da < db else f(da - db, b, a) if db < da else min(f(0, a, b), f(0, b, a))
    return C
def reduziert(C):
    """Nummern der verbliebenen Typen und die Abbildung der ganzen Liste darauf"""
    A = np.arange(len(C)); ziel = {}
    while True:
        D = C[np.ix_(A, A)]; dom = (D[:, None, :] <= D[None, :, :]).all(2); np.fill_diagonal(dom, False); paare = np.argwhere(dom)
        if len(paare) == 0: break
        weg = set()
        for r, s in paare:
            if r not in weg and s not in weg: weg.add(int(s)); ziel[int(A[s])] = int(A[r])
        A = np.array([a for i, a in enumerate(A) if i not in weg])
    D = C[np.ix_(A, A)]; A = A[np.argsort(np.exp(-D / 2.0).sum(1), kind="stable")]; neu = {int(a): i for i, a in enumerate(A)}; f = []      # Typen mit vielen kleinen Kosten zuletzt, dann sind die Teile der Suche gleichmaessiger
    for s in range(len(C)):
        while s in ziel: s = ziel[s]
        f.append(neu[s])
    D = C[np.ix_(A, A)]; assert (D[np.ix_(f, f)] <= C).all(); return D, f

# ---------------------------------------------------------------- gute Tripel und quadratische Formen
def produkte(D):
    n = len(D); G = {(a, b, c) for a in range(n) for b in np.flatnonzero(D[a] == 0) for c in np.flatnonzero((D[a] == 0) & (D[b] == 0)) if (D[a] + D[b] + D[c]).min() >= 9}; aus = set()
    for t in sorted(G):
        if t[0] > t[1] or t[1] > t[2]: continue
        P = [[x] for x in t]; weiter = True
        while weiter:
            weiter = False
            for i in range(3):
                o = [P[j] for j in range(3) if j != i]; k = [s for s in range(n) if s not in P[i] and all((s, b, c) in G for b in o[0] for c in o[1])]
                if k: P[i].append(k[0]); weiter = True
        aus.add(tuple(sorted((tuple(sorted(int(x) for x in p)) for p in P), key=lambda p: (len(p), p))))
    return sorted(aus)
def form(D, be=None, n0=10):
    """P psd, w >= 0 mit P_st + (w_s + w_t) / 2 + eps <= D_st - 3 und P_ss - (n0 - 1) w_s + eps <= 6 - be; dann ist 2 E(T) >= be n fuer alle n >= n0. Ohne be wird be maximiert (eps = 0), sonst eps."""
    N = len(D); iu = [(i, j) for j in range(N) for i in range(j + 1)]; ix = {e: k for k, e in enumerate(iu)}; W = len(iu); Z = W + N; r, c, v, b = [], [], [], []; z = 0; a = 1.0 if be is not None else 0.0
    for (i, j), k in ix.items(): r += [z] * 4; c += [k, W + i, W + j, Z]; v += [1, .5, .5, a]; b.append(D[i, j] - 3); z += 1
    for i in range(N): r += [z] * 3; c += [ix[i, i], W + i, Z]; v += [1, -(n0 - 1), 1]; b.append(6 - (be or 0)); z += 1
    for i in range(N): r.append(z); c.append(W + i); v.append(-1); b.append(0); z += 1
    l = z
    for (i, j), k in ix.items(): r.append(z); c.append(k); v.append(-1.0 if i == j else -np.sqrt(2)); b.append(0); z += 1
    A = sparse.csc_matrix((v, (r, c)), shape=(z, Z + 1)); q = np.zeros(Z + 1); q[Z] = -1; s = clarabel.DefaultSettings(); s.verbose = False
    x = np.array(clarabel.DefaultSolver(sparse.csc_matrix((Z + 1, Z + 1)), q, A, np.array(b, float), [clarabel.NonnegativeConeT(l), clarabel.PSDTriangleConeT(N)], s).solve().x); P = np.zeros((N, N))
    for (i, j), k in ix.items(): P[i, j] = P[j, i] = x[k]
    return P, x[W:Z], x[Z]
def pruefe(D, U, w, E):
    """2 <U_s, U_t> + w_s + w_t <= 2 E (D_st - 3), <U_s, U_s> + b <= 6 E + 9 w_s, 10 b > 4 E in ganzen Zahlen; gibt b zurueck"""
    G = U @ U.T; b = int((6 * E + 9 * w - np.diag(G)).min()); return b if (2 * G + w[:, None] + w[None] <= 2 * E * (D - 3)).all() and 10 * b > 4 * E and (w >= 0).all() else None
def runde(D, P, w):
    e, Q = np.linalg.eigh(P); o = np.argsort(-e); e, Q = np.maximum(e[o], 0), Q[:, o]; best = None
    for sk in (30, 50, 80, 120, 200, 300, 500, 800):
        for r in range(5, len(D) + 1):
            U = np.rint(Q[:, :r] * np.sqrt(e[:r]) * sk).astype(np.int64); ww = np.maximum(np.floor(w * sk * sk).astype(np.int64), 0); b = pruefe(D, U, ww, sk * sk)
            if b is not None:
                laenge = sum(len(str(x)) + 1 for x in U.ravel())
                if best is None or laenge < best[0]: best = (laenge, sk * sk, b, U, ww)
                break
    return best[1:]

# ---------------------------------------------------------------- Lean-Dateien
def pk(v): return sum(int(x) << (9 * i) for i, x in enumerate(v))
def stellen(N):
    """kleinster Modul p, bei dem die Marken 2 ^ (9 s + 8) verschiedene Reste haben, und die Tabelle der Nummern"""
    p = next(p for p in range(N, 2000) if len({pow(2, 9 * s + 8, p) for s in range(N)}) == N); return p, sum(s << (8 * pow(2, 9 * s + 8, p)) for s in range(N))
def zeilen(L, n=24): return ",\n  ".join(", ".join(map(str, L[i:i + n])) for i in range(0, len(L), n))
def teile(D):
    N = len(D); ein = f"{N}\n" + "\n".join(" ".join(map(str, z)) for z in D) + "\n"; open("matrix.tmp", "w").write(ein); W = np.zeros((N, N), int)
    for z in subprocess.run(["./gewicht", "matrix.tmp"] + [str(k) for k in STUFEN], capture_output=True, text=True, check=True).stdout.split("\n"):
        if z: a, b, w = map(int, z.split()); W[a, b] = w
    os.remove("matrix.tmp"); ch, akt, s = [], [], 0
    for t in range(N):
        g = W[t].sum()
        if g <= GRENZE:
            if s + g > GRENZE: ch.append(akt); akt, s = [], 0
            akt.append((t, 0, N)); s += g
        else:
            if akt: ch.append(akt); akt, s = [], 0
            lo, q = 0, 0
            for u in range(N):
                if q + W[t, u] > GRENZE and u > lo: ch.append([(t, lo, u)]); lo, q = u, 0
                q += W[t, u]
            akt, s = [(t, lo, N)], q
    if akt: ch.append(akt)
    return ch
def schreibe(nr, D, f, XYZ, Q):
    N = len(D); p, TB = stellen(N); O = pk([1] * N); R = sum(pk(D[t]) << (9 * N * t) for t in range(N)); E = pk(255 + np.diag(D)); ch = teile(D); n = len(ch); ns = "namespace BookCrossing.K9.Exact\nopen BookCrossing.Finite\n"; ende = "end BookCrossing.K9.Exact\n"
    with open(f"{ZIEL}/Data{nr}.lean", "w") as g:
        g.write("import BookCrossing.Finite.Search\n" + KOPF + ns + f"""/-- the rows of the costs of the {N} types that remain from the list `L{nr}`, with digits of 9 bits -/
def R{nr} : Nat := {R:#x}
/-- index of every type of the list `L{nr}` in the shorter list -/
def ix{nr} : List Nat := [
  {zeilen(f)}]
def w{nr} : Nat := {9 * N}
def p{nr} : Nat := {p}
def TB{nr} : Nat := {TB:#x}
def O{nr} : Nat := {O:#x}
def H{nr} : Nat := {256 * O:#x}
def M{nr} : Nat := {2 ** (9 * N) - 1:#x}
def E{nr} : Nat := {E:#x}
/-- three lists of types; one type of each list can be removed together -/
def X{nr} : List Nat := {list(XYZ[0])}
def Y{nr} : List Nat := {list(XYZ[1])}
def Z{nr} : List Nat := {list(XYZ[2])}
""" + ende)
    with open(f"{ZIEL}/Forms{nr}.lean", "w") as g:
        g.write(f"import BookCrossing.K9.Exact.Data{nr}\nimport BookCrossing.Finite.Bound\n" + KOPF + ns + f"/-- the costs of the {N} types that remain from the list `L{nr}` -/\ndef A{nr} : Mat := ⟨{N}, R{nr}⟩\n")
        for c, name, (idx, e, b, U, w) in zip("abc", "XYZ", Q): g.write(f"/-- a quadratic form for all types outside `{name}{nr}` -/\ndef Q{nr}{c} : QC := ⟨{e}, {b}, {[1] * U.shape[1]}, [\n" + ",\n".join(f"  ⟨{s}, {x}, {u}⟩" for s, x, u in zip(idx, w.tolist(), U.tolist())) + "]⟩\n")
        g.write(ende)
    satz = lambda name, L: f"theorem {name} : parts w{nr} p{nr} TB{nr} O{nr} H{nr} M{nr} R{nr} E{nr} 45 63 46 2 [6, 12, 21, 32] {L} = true := by"; lst = lambda c: "[" + ", ".join(f"({a}, {b}, {d})" for a, b, d in c) + "]"; mods = []
    for i in range(0, n, 6):
        mods.append(f"Run{nr}_{i // 6}")
        with open(f"{ZIEL}/{mods[-1]}.lean", "w") as g: g.write(f"import BookCrossing.K9.Exact.Data{nr}\n" + KOPF + ns + "set_option Elab.async false\n" + "".join(satz(f"r{nr}_{k}", lst(ch[k])) + " decide +kernel\n" for k in range(i, min(i + 6, n))) + ende)
    term = f"r{nr}_{n - 1}"
    for k in range(n - 2, -1, -1): term = f"parts_app r{nr}_{k} ({term})"
    with open(f"{ZIEL}/Parts{nr}.lean", "w") as g:
        g.write("import BookCrossing.Finite.Sets\n" + "".join(f"import BookCrossing.K9.Exact.{m}\n" for m in mods) + KOPF + ns + "attribute [local irreducible] parts\n/-- pairs of a first element and a range for the second element -/\n" + f"def list{nr} : List (Nat × Nat × Nat) :=\n  " + " ++ (".join(map(lst, ch)) + ")" * (n - 1) + "\n" + satz(f"all{nr}", f"list{nr}") + f"\n  unfold list{nr}\n  exact {term}\n" + ende)
    return len(mods), n

os.makedirs(ZIEL, exist_ok=True)
for nr in (1, 2):
    F = liste(nr); D, f = reduziert(kosten(F)); PR = produkte(D); print(f"Liste {nr}: {len(F)} Typen, davon bleiben {len(D)}; {len(PR)} Produkte guter Tripel", "%.0fs" % (time.time() - T0), flush=True); best = None
    for P in PR:
        w = min(form(D[np.ix_(R, R)])[2] for R in ([s for s in range(len(D)) if s not in p] for p in P)); print("  Produkt", P, "2 E >= %.3f n" % w, "%.0fs" % (time.time() - T0), flush=True)
        if best is None or w > best[0]: best = (w, P)
    Q = []
    for p in best[1]:
        R = [s for s in range(len(D)) if s not in p]; X = D[np.ix_(R, R)]; P, w, eps = form(X, 0.45); e, b, U, ww = runde(X, P, w); assert pruefe(X, U, ww, e) == b; Q.append((R, e, b, U, ww)); print(f"  ohne {p}: {U.shape[1]} Funktionen, E = {e}, b = {b}, groesster Betrag {np.abs(U).max()}", "%.0fs" % (time.time() - T0), flush=True)
    print("  Dateien und Teile der Suche:", schreibe(nr, D, f, best[1], Q), "%.0fs" % (time.time() - T0), flush=True)
