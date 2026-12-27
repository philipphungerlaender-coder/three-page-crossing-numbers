"""Lean-Dateien Data.lean, Opt.lean, Short.lean und Vectors.lean zu K_{9,n}. Aufruf: lean_daten.py zert.pkl nah.pkl Zielordner"""
import sys, os, pickle
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import numpy as np
import typen9 as ty
dig = ty.dig
C, B, m = 36, 37, 9
def packe(x, b):
    x = [int(a) for a in x]; k = b
    while len(x) > 1: x = [x[2 * i] | (x[2 * i + 1] << k) for i in range(len(x) // 2)]; k *= 2
    return x[0]
def fn(e, v):
    v = np.atleast_2d(np.asarray(v)); o = int(np.abs(v).max()) + 1; s = int(2 * o - 1).bit_length()
    return f"  ⟨{int(e)}, {o}, tab {s} [{', '.join(hex(packe(r + o, s)) for r in v)}]⟩"
def daten(z):
    L = lambda k: "[\n" + ",\n".join(fn(e, v) for e, v in z[k]) + "]\n"
    s = "import BookCrossing.Cyclic.Compact\n/-! Certificate for `m = 9`: integer functions on the one-page types, one packed table over all subsets of the a-vertices for every gap (or one table for all gaps).\nThe numbers are stored with short digits, `wide2` expands them. -/\nnamespace BookCrossing.K9\nopen BookCrossing.Cyclic\n"
    s += f"/-- the tables of a function for the nine gaps, stored with digits of `v` bits -/\nnoncomputable def tab (v : Nat) (L : List Nat) : Nat → Nat := fun r => wide2 v {B} 9 0 (L.getD r 0)\n"
    for n, k in (("rT", "rT"), ("rS", "rS"), ("kT", "kT"), ("kS", "kS")): s += f"noncomputable def {n} : List CFn := " + L(k)
    s += f"noncomputable def C9 : CC := ⟨6, {C}, {z['M']}, {z['lam']}, rT, rS, kT, kS⟩\n"
    s += f"/-- weights of the clusters with 24 types and with 6 types -/\ndef mu : Nat := {z['mu2']}\ndef nu : Nat := {z['mu1']}\n"
    t = z["t"]; f = lambda l: "[" + ", ".join(str(-a) for a in l) + "]"
    s += f"/-- shifts of the first two functions, and the bounds for the diagonal, in the two versions -/\ndef al1 : List Int := {f(t[0])}\ndef al2 : List Int := {f(t[1])}\ndef D1 : Nat := {z['D'][0]}\ndef D2 : Nat := {z['D'][1]}\n"
    return s + "end BookCrossing.K9\n"
def gruppe(xs, n, ein="  "): return ",\n".join(ein + ", ".join(xs[i:i + n]) for i in range(0, len(xs), n))
swA, swB = {0: 1, 1: 0, 2: 2}, {0: 0, 1: 2, 2: 1}
WORTE = [[], [1], [0], [1, 0], [0, 1], [1, 0, 1]]
def act(w, x):
    for a in w: x = (swA if a else swB)[x]
    return x
perm = lambda w: tuple(act(w, x) for x in range(3)); von = {perm(w): w for w in WORTE}
lw = lambda w: "[" + ", ".join("true" if a else "false" for a in w) + "]"
sig = (2, 0, 1); sigp = [(0, 1, 2), sig, tuple(sig[a] for a in sig)]; q = [(0, 1, 2), (1, 0, 2)]
komp = lambda a, b: tuple(a[b[x]] for x in range(3)); inv = lambda a: tuple(a.index(x) for x in range(3))
anw = lambda p, c: int(np.array(p)[dig[c]] @ (3 ** np.arange(9)))
X8c = ty.X8; basis = [sorted(anw(sigp[j], c) for c in X8c) for j in range(3)]
assert [sorted(t[1] for t in T) for T in ty.TEILE] == basis
opt = sorted((anw(komp(q[k], sigp[j]), c), 3 * j, k, j) for k in range(2) for j in range(3) for c in X8c); assert len(set(o[0] for o in opt)) == 48
X2c = ty.ZWEI; assert set(X2c) <= set(X8c)
opt2 = sorted((anw(komp(q[k], sigp[j]), c), 3 * j, k, j) for k in range(2) for j in range(3) for c in X2c); assert set(opt2) <= set(opt) and len(opt2) == 12
# Rahmen mit Teil j als erstem Teil: w = sig^-j q_k^-1
fw = [von[komp(inv(sigp[j]), inv(q[k]))] for k in range(2) for j in range(3)]; bw = [von[komp(q[k], sigp[j])] for k in range(2) for j in range(3)]
eint = lambda o: "⟨%d, %d, %d, %d⟩" % o
def optdatei():
    s = "import BookCrossing.Cyclic.Cluster\n/-! The clusters for `m = 9`. There are 48 page functions; together with the nine gaps they form 18 clusters of 24 types. The 12 page functions of `opt2` form clusters of 6 types inside of them. -/\nnamespace BookCrossing.K9\nopen BookCrossing.Cyclic\n"
    s += "/-- index of the page function, gap in the cluster, number of the cluster among the two with the same gap, part of the cluster -/\ndef opt : List Opt := [\n" + gruppe([eint(o) for o in opt], 8) + "]\n"
    s += "/-- the types of the smaller clusters -/\ndef opt2 : List Opt := [\n" + gruppe([eint(o) for o in opt2], 8) + "]\n"
    s += "/-- the indices in `opt` -/\ndef optc : List Nat := [\n" + gruppe([str(o[0]) for o in opt], 16) + "]\n"
    s += "/-- the three parts of the base cluster, in the gaps 0, 3 and 6 -/\ndef base : List (List Nat) := [" + ", ".join("[" + ", ".join(map(str, b)) + "]" for b in basis) + "]\n"
    s += "/-- permutations of the pages (as words) that map the part `j` of the cluster `k` to the first part of the base cluster, at the place `3 k + j`, and their inverses -/\ndef fw : List (List Bool) := [" + ", ".join(lw(w) for w in fw) + "]\ndef bw : List (List Bool) := [" + ", ".join(lw(w) for w in bw) + "]\n"
    return s + "end BookCrossing.K9\n"
def kurz():
    """kurze Liste: je Abstand (Index, Wert), Wert 3, 2, 1 fuer 9, 10, 11 Kreuzungen"""
    l = ty.tripel(ty.TEILE); return {d: [(c, 3 - int(l[d * ty.n3 + c])) for c in range(ty.n3) if l[d * ty.n3 + c] <= 2] for d in range(9)}
def shortdatei(ld):
    N = kurz(); tab = 0
    for c in range(19683): tab |= min(int(ld[c]), 2) << (2 * c)
    s = "/-! The types that have at most 11 crossings with some triple of the base cluster, and the function `q` that is used in the second version of the bound. -/\nnamespace BookCrossing.K9\n"
    s += "/-- for every distance from the first gap: index and 12 minus the least number of crossings with a triple of the base cluster -/\ndef near : List (List (Nat × Nat)) := [\n" + ",\n".join(" [" + (gruppe(["(%d, %d)" % t for t in N[d]], 14).lstrip()) + "]" for d in range(9)) + "]\n"
    s += "/-- a function on the page functions with values 0, 1, 2, stored with digits of 2 bits -/\ndef qt : Nat := " + hex(tab) + "\n"
    return s + "end BookCrossing.K9\n"
def vektoren(z, F0, nr):
    V, U, Y = z["V"], z["U"], z["Y"]; r_ = V.shape[1]; o = int(max(np.abs(V).max(), np.abs(U).max(), np.abs(Y).max())) + 1; o = (o + 7) // 8 * 8
    def nx(c, v): return "⟨%d, %d, %d, [%s]⟩" % (c, sum(v) + r_ * o, (v * v).sum(), ", ".join(str(int(a) + o) for a in v))
    def gruppen(T, W): return "[\n" + ",\n".join(" [" + ",\n  ".join(nx(t[1], v) for t, v in zip(T, W) if t[0] == d) + "]" for d in range(9)) + "]\n"
    E = z["E"]; assert E == 65536
    s = "import BookCrossing.Cyclic.Near\n/-! Vectors for the types with 9, 10 and 11 crossings with a triple of the base cluster. -/\nnamespace BookCrossing.K9\nopen BookCrossing.Cyclic\n"
    s += f"/-- scale, shift, dimension, and the bounds for one type with 10 crossings, two types with 10 crossings, and one type with 11 crossings -/\ndef NK : NC := ⟨{E}, {o}, {r_}, {z['b1']}, {z['K1']}, {z['b2']}, {z['K2']}, {z['b3']}, {z['K3']}⟩\n"
    s += "/-- the types with 9 crossings, and the index of the type by which each of them is replaced -/\ndef F0 : List (Ent × Nat) := [\n" + gruppe(["(⟨%d, %d, []⟩, %d)" % (g, c, nr[(g, c)]) for g, c in F0], 7) + "]\n"
    reps = [int(a) for a in z["reps"]]
    s += "/-- the vectors of the remaining types, except for the types of the first part of the base cluster -/\ndef VA : List NA := [\n" + ",\n".join("  ⟨%d, %d, %d, %d, [%s]⟩" % (reps[i], z["w"][i], V[i].sum() + r_ * o, (V[i] ** 2).sum(), ", ".join(str(int(a) + o) for a in V[i])) for i in range(len(V))) + "]\n"
    s += "/-- the types with 10 crossings, for every distance from the first gap -/\ndef XA : List (List NX) := " + gruppen(z["X1"], U)
    s += "/-- the types with 11 crossings -/\ndef YA : List (List NX) := " + gruppen(z["X2"], Y)
    s += "end BookCrossing.K9\n"
    return s
if __name__ == "__main__":
    z, nah, ziel = pickle.load(open(sys.argv[1], "rb")), pickle.load(open(sys.argv[2], "rb")), sys.argv[3]; os.makedirs(ziel, exist_ok=True); F0, X1, X2 = ty.listen(); D, nr = ty.vertreter(os.environ.get("K9", os.path.join(ty.HIER, "..", "..", "..", "BookCrossing", "K9")))
    for name, s in (("Data", daten(z)), ("Opt", optdatei()), ("Short", shortdatei(ty.lmin())), ("Vectors", vektoren(nah, F0, nr))): open(os.path.join(ziel, name + ".lean"), "w", encoding="utf-8").write(s); print(name + ".lean", len(s) // 1000, "kB")
