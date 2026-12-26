"""Writes BookCrossing/Stable/SmallData.lean from kleines_zertifikat.json (33 functions with values from -3 to 3 and integer weights).

The Lean file contains only squares, so every weight is written as a sum of at most four squares.
Call: python3 small_data.py [target directory]"""
import itertools, json, os, sys

NAMES = {"aaabb": "sa", "aabab": "sb", "abbbb": "sc"}                       # the fixed vertices in the order around the circle


def quadrate(w):
    """w as a sum of as few squares as possible"""
    for n in range(1, 5):
        for t in itertools.combinations_with_replacement(range(int(w ** .5) + 1, 0, -1), n):
            if sum(x * x for x in t) == w:
                return t


def liste(L):
    while L and L[-1] == "[]":
        L.pop()
    return "[" + ", ".join(L) + "]"


if __name__ == "__main__":
    Z = json.load(open(os.path.join(os.path.dirname(os.path.abspath(__file__)), "kleines_zertifikat.json")))
    assert Z["A"] % 18 == 0
    T = {w: {} for w in NAMES}
    for q in Z["quadrate"]:
        h = [[0] * (81 if q["wurzel"] == "abbbb" else 27) for _ in range(5)]
        for g, c, x in q["eintraege"]:
            h[g][c] = x
        for s in quadrate(q["gewicht"]):
            T[q["wurzel"]].setdefault(q["muster"], []).append([[s * x for x in z] for z in h])
    zahl = lambda z: "0x%x" % sum((v + 32768) << (16 * i) for i, v in enumerate(z))
    o = ["/-! A second certificate for the patterns in `D3` and `D4`: integer functions on the flags in the same form as in `Flag/Data.lean`, with much smaller tables. -/",
         "namespace BookCrossing.Stable\n", f"def sA : Nat := {Z['A']}", f"def sB : Nat := {Z['A'] // 18}"]
    for w in T:
        for p, R in sorted(T[w].items()):
            o.append(f"def {NAMES[w]}_{p} : List (List Nat) := [\n  " + ",\n  ".join("[" + ", ".join(zahl(z) for z in h) + "]" for h in R) + "]")
    for w, name in (("aaabb", "stab1a"), ("aabab", "stab1b")):
        o.append(f"def {name} : List (List (List (List Nat))) := " + liste([liste([f"{NAMES[w]}_{27 * i + j}" if 27 * i + j in T[w] else "[]" for j in range(27)]) for i in range(9)]))
    o.append("def stab2 : List (List (List Nat)) := " + liste([f"sc_{p}" if p in T["abbbb"] else "[]" for p in range(27)]))
    o.append("end BookCrossing.Stable\n")
    open(os.path.join(sys.argv[1], "SmallData.lean"), "w").write("\n".join(o))
