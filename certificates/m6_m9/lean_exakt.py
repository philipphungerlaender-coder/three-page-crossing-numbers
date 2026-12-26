"""Lean-Datei mit den Daten fuer den Satz mit konstantem Fehler. Aufruf: zert.pkl C2_I.pkl C2_II.pkl Data.lean Namensraum Name"""
import sys, pickle, __main__
import numpy as np
import rundeb; __main__.ZertB = rundeb.ZertB
import lean_daten as ld
def lok(q):
    kl = [int(x) for x in q["kl"]]; e = q["e"]; f1 = [(k == 0) - (k == 1) for k in kl]; f2 = [(k == 0) - (k == 2) for k in kl]; f3 = [(k == 1) - (k == 2) for k in kl]
    ga = [e, e, e] + [int(x) for x in q["ga"]]; vs = [f1, f2, f3] + [[int(x) for x in v] for v in q["vs"]]; g, f = [int(x) for x in q["g"]], [int(x) for x in q["f"]]; o = sorted(range(len(g)), key=lambda i: (g[i], f[i])); return q["E"], ga, [[v[i] for i in o] for v in vs], [g[i] for i in o], [f[i] for i in o]
def loc(name, q):
    E, ga, vs, g, f = lok(q); s = f"def {name} : Loc := ⟨{hex(E)}, {hex(ga[0])}, {hex(ga[1])}, [{', '.join(hex(x) for x in ga[2:])}], [\n"
    return s + ",\n".join(f"  ⟨{g[i]}, {f[i]}, [{', '.join(str(v[i]) for v in vs)}]⟩" for i in range(len(g))) + "]⟩\n"
if __name__ == "__main__":
    z = pickle.load(open(sys.argv[1], "rb")); q1 = pickle.load(open(sys.argv[2], "rb")); q2 = pickle.load(open(sys.argv[3], "rb")); aus, ns, name = sys.argv[4:7]; c, wT, wS = z.groesse(); b = c + 1
    s = f"import BookCrossing.Cyclic.Exact\nimport BookCrossing.Cyclic.Fast\n/-! Certificates for `m = {z.m}`.\n\n`{name}` consists of integer functions on the one-page types, one packed table over all subsets of the a-vertices for every gap (or one table for all gaps).\n`L1` and `L2` are short lists of types around the two optimal types. Every type is given by the distance of its gap, the index of its page function and the values of the functions in the certificate for the list. -/\nnamespace BookCrossing.{ns}\nopen BookCrossing.Cyclic\n"
    s += "/-- first function: 0 on the edge sets of the two optimal types, 1 on all other sets -/\ndef h : CFn :=\n" + ld.fn(z.kT[0][0], z.kT[0][1], "T", b) + "\n"
    for n, L, art in (("rT", z.rT, "T"), ("rS", z.rS, "S"), ("K", z.kT[1:], "T"), ("kS", z.kS, "S")): s += f"def {n} : List CFn := [\n" + ",\n".join(ld.fn(e, a, art, b) for e, a in L) + "]\n"
    s += f"/-- shifts of the functions in `K` -/\ndef al : List Int := [{', '.join(str(int(a)) for a in z.al[1:])}]\ndef {name} : CC := ⟨{z.m - 3}, {c}, {z.M}, {z.lamM}, rT, rS, h :: K, kS⟩\n/-- slack -/\ndef S : Nat := {z.S2M}\n"
    m = z.m; k = m // 3; pot = 3 ** np.arange(m); I = np.repeat([2, 1, 0], k); J = I.copy(); J[0], J[-1] = I[-1], I[0]
    s += f"/-- indices of the two optimal types -/\ndef a1 : Nat := {int(I @ pot)}\ndef a2 : Nat := {int(J @ pot)}\n" + loc("L1", q1) + loc("L2", q2) + f"end BookCrossing.{ns}\n"
    for q, nm in ((q1, "I"), (q2, "II")) if "TEST" not in __import__("os").environ else (): assert set((d, f) for d, f, _ in z.listen[nm]) <= set(zip(map(int, q["g"]), map(int, q["f"])))
    open(aus, "w").write(s); print("Datei", len(s) // 1000, "kB; c", c, "kap", z.kap(), "e_h", z.kT[0][0], "S", z.S2M)
