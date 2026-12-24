import os, sys
HIER = os.path.dirname(os.path.abspath(__file__)); CODE = os.path.join(HIER, ".."); sys.path[:0] = [HIER, CODE]
import sys, pickle
import numpy as np

from typen import kostenmatrix
from merkmale_sym import einseiten_index
from leanfn import *
feat, O, F, g = pickle.load(open("fall1_merkmale.pkl", "rb")); m = 5; _, C, C0 = kostenmatrix(5, 3); sp = einseiten_index(F, g, m); N = len(F); v, mb = int(sys.argv[1]), int(sys.argv[2]); mu = 2 ** mb; o = 2 ** v
Lt, Ls = [], []
ben = np.zeros(160, bool)
for s in sp: ben[s] = True
for art, lam, f in feat:
    f = np.array(f, float)
    if art == "S":
        for gg in range(m): b = f[gg * 32:(gg + 1) * 32]; u = ben[gg * 32:(gg + 1) * 32]; b -= (b[u].max() + b[u].min()) / 2
    f[~ben] = 0; s = (o - 1) / np.abs(f).max(); w = mu * 114 * lam * (1 if art == "T" else 2 / 3); e = int(round(w / s ** 2)); s = (w / e) ** 0.5; a = np.rint(f * s).astype(np.int64); a = np.clip(a, -o, o - 1)
    (Lt if art == "T" else Ls).append((e, a))
P = np.zeros((N, N), dtype=object)
for e, a in Lt: V = sum(a[s] for s in sp).astype(object); P += e * np.outer(V, V)
for e, a in Ls:
    x = [a[s].astype(object) for s in sp]
    for p, q in ((0, 1), (0, 2), (1, 2)): V = x[p] - x[q]; P += e * np.outer(V, V)
D = mu * (114 * C.astype(np.int64) - 71).astype(object) - P; ok = ~O; D = D[np.ix_(ok, ok)]; mn = min(int(x) for x in D.ravel()); print("kleinster Wert", mn, "relativ", mn / (114 * mu), "kleinstes e", min(e for e, _ in Lt + Ls))
wt, ws = (sum(e for e, _ in L) * o * o for L in (Lt, Ls)); M, lam = 114 * mu, 71 * mu; c = 1
while not (lam + 27 * wt + 24 * ws <= 2 ** c and M * 25 + 12 * (wt + ws) < 2 ** c): c += 1
print("c", c, "Funktionen", len(Lt), len(Ls)); assert mn > 0
if len(sys.argv) > 3:
    tab = lambda a: [[[int(a[gg * 32 + S]) + o for S in range(32)] for gg in range(5)]]
    pot = 3 ** np.arange(5); idx = (F @ pot).astype(int); Ol = []
    for gg in range(5):
        w = [0] * 243
        for i in np.flatnonzero(g == gg): w[idx[i]] = int(O[i])
        Ol.append(ziffern(w, 1))
    s = "import BookCrossing.Check.Certificate\n/-! Certificate for `m = 5` without types from the orbit of the type 0|00112. -/\nnamespace BookCrossing.K5\nopen BookCrossing.Check\n" + liste("Lt1", [(e, v, tab(a)) for e, a in Lt]) + liste("Ls1", [(e, v, tab(a)) for e, a in Ls])
    s += f"def C1 : Cert := ⟨5, {c}, {M}, {lam}, Lt1, Ls1⟩\n/-- the orbit: one bit for every page function -/\ndef O5 : Nat → Nat := fun g => [{', '.join(map(hex, Ol))}].getD g 0\nend BookCrossing.K5\n"
    open(sys.argv[3], "w").write(s); print("Lean-Datei", len(s) // 1000, "kB", "Typen in O:", int(O.sum()))
