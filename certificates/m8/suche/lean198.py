"""Lean-Daten zum Zertifikat fuer Listen ohne optimales Tripel, m = 8. Aufruf: z16.pkl Zielordner(K8)"""
import pickle, sys, os
import numpy as np

C, B = 47, 48
def packe(x, b):
    x = [int(a) for a in x]; k = b
    while len(x) > 1: x = [x[2 * i] | (x[2 * i + 1] << k) for i in range(len(x) // 2)]; k *= 2
    return x[0]
def fn(e, v):
    v = np.atleast_2d(np.asarray(v)); o = int(np.abs(v).max()) + 1; s = int(2 * o - 1).bit_length()
    return f"  ⟨{int(e)}, {o}, tab {s} [{', '.join(hex(packe(r + o, s)) for r in v)}]⟩"
def daten(z):
    g = np.array([bin(S).count("1") for S in range(256)]); v1 = g * g - 7
    L = lambda k: "[\n" + ",\n".join(fn(e, v) for e, v in z[k]) + "]\n"
    s = "import BookCrossing.Cyclic.Compact\n/-! Certificate for `m = 8`: integer functions on the one-page types, one packed table over all subsets of the a-vertices for every gap (or one table for all gaps).\nThe numbers are stored with short digits, `wide2` expands them. -/\nnamespace BookCrossing.K8\nopen BookCrossing.Cyclic\n"
    s += f"/-- the tables of a function for the eight gaps, stored with digits of `v` bits -/\nnoncomputable def tab (v : Nat) (L : List Nat) : Nat → Nat := fun r => wide2 v {B} 8 0 (L.getD r 0)\n"
    o = 64; s += f"/-- first function: `|s| ^ 2 - 7` for the set `s` of edges on a page -/\nnoncomputable def v1 : CFn := ⟨{z['e1']}, {o}, tab 7 [{hex(packe(v1 + o, 7))}]⟩\n"
    for n, k in (("rT", "ART"), ("rS", "ARS"), ("kT", "KRT"), ("kS", "KRS")): s += f"noncomputable def {n} : List CFn := " + L(k)
    s += f"noncomputable def C8 : CC := ⟨5, {C}, {z['M']}, {7 * z['M'] // 3}, rT, rS, v1 :: kT, kS⟩\n"
    s += f"/-- weight of the clusters -/\ndef mu : Nat := {z['mu']}\n"
    return s + "end BookCrossing.K8\n"
if __name__ == "__main__":
    z = pickle.load(open(sys.argv[1], "rb")); ziel = sys.argv[2]; os.makedirs(ziel, exist_ok=True); s = daten(z)
    open(os.path.join(ziel, "Data.lean"), "w", encoding="utf-8").write(s); print("Data.lean", len(s) // 1000, "kB")
