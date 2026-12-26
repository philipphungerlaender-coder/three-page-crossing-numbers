"""Lean-Datei mit den Daten fuer den Satz mit konstantem Fehler. Aufruf: zert.pkl Data.lean Namensraum Name"""
import sys, pickle, __main__
import numpy as np
import rundeb; __main__.ZertB = rundeb.ZertB
import lean_daten as ld
def liste(name, L):
    """Eintraege (Abstand der Luecke, Nummer der Seitenfunktion)"""
    z = [f"⟨{d}, {f}, []⟩" for d, f in sorted({(int(x[0]), int(x[1])) for x in L})]
    return f"def {name} : List Ent := [\n" + ",\n".join("  " + ", ".join(z[i:i + 8]) for i in range(0, len(z), 8)) + "]\n"
if __name__ == "__main__":
    z = pickle.load(open(sys.argv[1], "rb")); aus, ns, name = sys.argv[2:5]; c, wT, wS = z.groesse(); b = c + 1
    s = f"import BookCrossing.Cyclic.Exact\nimport BookCrossing.Cyclic.Fast\n/-! Certificates for `m = {z.m}`.\n\n`{name}` consists of integer functions on the one-page types, one packed table over all subsets of the a-vertices for every gap (or one table for all gaps).\n`L1` and `L2` are short lists of types around the two optimal types. Every type is given by the distance of its gap and the index of its page function. -/\nnamespace BookCrossing.{ns}\nopen BookCrossing.Cyclic\n"
    s += "/-- first function: 0 on the edge sets of the two optimal types, 1 on all other sets -/\ndef h : CFn :=\n" + ld.fn(z.kT[0][0], z.kT[0][1], "T", b) + "\n"
    for n, L, art in (("rT", z.rT, "T"), ("rS", z.rS, "S"), ("K", z.kT[1:], "T"), ("kS", z.kS, "S")): s += f"def {n} : List CFn := [\n" + ",\n".join(ld.fn(e, a, art, b) for e, a in L) + "]\n"
    s += f"/-- shifts of the functions in `K` -/\ndef al : List Int := [{', '.join(str(int(a)) for a in z.al[1:])}]\ndef {name} : CC := ⟨{z.m - 3}, {c}, {z.M}, {z.lamM}, rT, rS, h :: K, kS⟩\n/-- slack -/\ndef S : Nat := {z.S2M}\n"
    m = z.m; k = m // 3; pot = 3 ** np.arange(m); I = np.repeat([2, 1, 0], k); J = I.copy(); J[0], J[-1] = I[-1], I[0]
    s += f"/-- indices of the two optimal types -/\ndef a1 : Nat := {int(I @ pot)}\ndef a2 : Nat := {int(J @ pot)}\n" + liste("L1", z.listen["I"]) + liste("L2", z.listen["II"]) + f"end BookCrossing.{ns}\n"
    open(aus, "w").write(s); print("Datei", len(s) // 1000, "kB; c", c, "kap", z.kap(), "e_h", z.kT[0][0], "S", z.S2M)
