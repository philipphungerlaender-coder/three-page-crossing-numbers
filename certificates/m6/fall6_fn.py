"""Schreibt das Zertifikat fuer m = 6 (zert6_ganz.pkl) als Lean-Datei. Aufruf: ausgabe.lean"""
import os, sys, pickle
HIER = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, os.path.join(HIER, ".."))
from leanfn import liste
z = pickle.load(open("zert6_ganz.pkl", "rb")); M = z["M"]
def fn(e, a, v): return (int(e), v, [[[int(x) + 2 ** v for x in a[64 * g:64 * g + 64]] for g in range(6)]])
Lt = [fn(e, a, 12) for e, a in zip(z["cT"], z["vT"])]; Ls = [fn(e, a, 16) for e, a in zip(z["cS"], z["vS"])]
wt, ws = (sum(e * 4 ** v for e, v, _ in L) for L in (Lt, Ls)); c = 1
while not (M + 27 * wt + 24 * ws <= 2 ** c and M * 36 + 12 * (wt + ws) < 2 ** c): c += 1
s = "import BookCrossing.Check.Certificate\n/-! Certificate for `m = 6`. -/\nnamespace BookCrossing.K6\nopen BookCrossing.Check\n" + liste("Lt6", Lt) + liste("Ls6", Ls) + f"def C6 : Cert := ⟨6, {c}, {M}, {M}, Lt6, Ls6⟩\nend BookCrossing.K6\n"
open(sys.argv[1], "w").write(s); print("c", c, "Funktionen", len(Lt), len(Ls))
