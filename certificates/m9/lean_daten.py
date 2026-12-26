"""Lean-Datei mit den Daten eines Zertifikats (Zert aus runde9.py). Aufruf: zert.pkl Data.lean Namensraum Name"""
import sys, pickle
import numpy as np
from runde9 import Zert
def packe(x, b):
    """Zahl mit den Stellen x[s] zu je b Bits"""
    x = [int(a) for a in x]; k = b
    while len(x) > 1: x = [x[2 * i] | (x[2 * i + 1] << k) for i in range(len(x) // 2)]; k *= 2
    return x[0]
def fn(e, a, art, b):
    """a: Tafeln (r x 2^m) ganzzahlig; T: Wert + o, S: Wert - min"""
    a = np.atleast_2d(a)
    if art == "T": o = int(np.abs(a).max()) + 1; x = a + o
    else: x = a - a.min(); o = (int(x.max()) + 2) // 2
    assert x.min() >= 0 and x.max() < 2 * o; t = [hex(packe(r, b)) for r in x]
    return f"  ⟨{e}, {o}, fun _ => {t[0]}⟩" if len(t) == 1 else f"  ⟨{e}, {o}, fun r => [{', '.join(t)}].getD r 0⟩"
if __name__ == "__main__":
    z = pickle.load(open(sys.argv[1], "rb")); aus, ns, name = sys.argv[2:5]; c, wT, wS = z.groesse(); b = c + 1; s = f"import BookCrossing.Cyclic.Eval\n/-! Certificate for `m = {z.m}`: integer functions on the one-page types, one packed table over all subsets of the a-vertices for every gap. -/\nnamespace BookCrossing.{ns}\nopen BookCrossing.Cyclic\n"
    for n, L, art in (("rT", z.rT, "T"), ("rS", z.rS, "S"), ("kT", z.kT, "T"), ("kS", z.kS, "S")): s += f"def {n} : List CFn := [\n" + ",\n".join(fn(e, a, art, b) for e, a in L) + "]\n"
    s += f"def {name} : CC := ⟨{z.m - 3}, {c}, {z.M}, {z.lamM}, rT, rS, kT, kS⟩\nend BookCrossing.{ns}\n"; open(aus, "w").write(s); print("c", c, "M", z.M, "Funktionen", len(z.rT), len(z.rS), len(z.kT), len(z.kS), "Produkte", z.m * (len(z.rT) + len(z.rS)) + len(z.kT) + len(z.kS), "Datei", len(s) // 1000, "kB")
