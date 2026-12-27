"""Writes Stable/Data.lean (the 3032 patterns with equality and the witnesses), Stable/Zero0.lean to Stable/Zero4.lean and Quad/LocalCheck0.lean, Quad/LocalCheck1.lean.

Call: python3 stable_data.py [directory BookCrossing] [target directory with the subdirectories Stable and Quad]
The patterns are computed from BookCrossing/Flag/Data.lean. A witness describes how the doubling of one vertex leads to a pattern that is already done:
kind = 0: the vertices of the first part are named by the permutation s, and s[1], s[2] are the vertex and its copy; kind = 1: the same for the second part with t[2], t[3].
In the larger drawing one vertex is left out, r is the rotation, k2 the cyclic order of the new pattern, s2 and t2 its names, and pq the new names of the pages."""
import itertools, os, sys
import numpy as np
import muster, zertifikat
from muster import EA, EB

WA = [list(x) for x in zertifikat.ORDERS]
WB = [[p for p in range(7) if p not in x] for x in WA]
EDGE = {(EA[e], EB[e]): e for e in range(12)}
P3, P4 = list(itertools.permutations(range(3))), list(itertools.permutations(range(4)))
PAGES = [(p, q) for p in range(3) for q in range(3) if p != q]


def schritt(k, I, kind, s, t):
    """the pattern after the doubling, with normalized pages, and how it is obtained"""
    seite = lambda e: I // 3 ** e % 3
    stelle = [WA[k][s[u]] if u < 3 else WB[k][t[u - 3]] for u in range(7)]
    vor, kopie = (1, 2) if kind == 0 else (5, 6)
    neu = [2 * stelle[vor] + 1 if u == kopie else 2 * stelle[u] for u in range(7)]                       # the copy lies directly behind the vertex
    rang = [sum(y < x for y in neu) for x in neu]
    farbe = lambda a, b: seite(EDGE[(s[1 if kind == 0 and a == 2 else a], t[2 if kind == 1 and b == 3 else b])])
    for r in range(7):
        lage = [(x - r) % 7 for x in rang]
        if sorted(lage[:3]) in WA:
            k2 = WA.index(sorted(lage[:3]))
            s2 = tuple(lage.index(p) for p in WA[k2])
            t2 = tuple(lage.index(p) - 3 for p in WB[k2])
            for p, q in PAGES:
                g = [{p: 0, q: 1}.get(farbe(s2[EA[e]], t2[EB[e]]), 2) for e in range(12)]
                if muster.normiert(g):
                    return k2, sum(c * 3 ** e for e, c in enumerate(g)), s2, t2, r, (p, q)


def zeuge(k, I, fertig):
    for kind, liste in ((0, [(s, P4[0]) for s in P3]), (1, [(P3[0], t) for t in P4])):
        for s, t in liste:
            k2, I2, s2, t2, r, pq = schritt(k, I, kind, s, t)
            if fertig(k2, I2):
                name = P3.index(s) if kind == 0 else P4.index(t)
                return kind + 2 * (name + 24 * (P3.index(s2) + 6 * (P4.index(t2) + 24 * (r + 7 * (k2 + 5 * PAGES.index(pq))))))
    return None


if __name__ == "__main__":
    ordner, ziel = sys.argv[1], sys.argv[2]
    Z = zertifikat.big(os.path.join(ordner, "Flag", "Data.lean"))
    I = muster.alle()
    F = muster.matrizen(I)
    gleich = {(k, int(x)) for k, X in enumerate(zertifikat.ORDERS) for x in I[Z.sums(X, F) == 0]}
    normal = set()
    for u in itertools.combinations_with_replacement(range(3), 3):
        for v in itertools.combinations_with_replacement(range(3), 4):
            folge = sorted([(2 * i, "a") for i in u] + [(2 * j + 1, "b") for j in v])
            normal.add(muster.kanon("".join(x[1] for x in folge), [[(i + j) % 3 for j in v] for i in u]))
    c1 = {z: zeuge(*z, lambda k, i: (k, i) not in gleich) for z in sorted(gleich)}
    D = {1: {z: c for z, c in c1.items() if c is not None}}
    c2 = {z: zeuge(*z, lambda k, i: (k, i) not in gleich or (k, i) in D[1]) for z in sorted(gleich) if z not in D[1]}
    D[2] = {z: c for z, c in c2.items() if c is not None}
    rest = [z for z in sorted(gleich) if z not in D[1] and z not in D[2]]
    D[3], D[4] = {z: 0 for z in rest if muster.typ(*z) not in normal}, {z: 0 for z in rest if muster.typ(*z) in normal}
    print("patterns:", len(gleich), {s: len(D[s]) for s in D})
    text = {1: "patterns that become strict after one step, with their witnesses", 2: "patterns that become a pattern in `D1` or a strict one after one step, with their witnesses", 3: "other patterns that are not normal", 4: "normal patterns"}
    o = ["/-!\nThe patterns of drawings of `K_{3,4}` for which the certificate holds with equality.\n`Di` contains for the cyclic order `k` and the pages `pr` of the edges `8, …, 11` the numbers `r + 6561 c`, where `r` gives the pages of the edges `0, …, 7` and `c` is a witness.\n-/", "namespace BookCrossing.Stable\nset_option maxRecDepth 16384\n"]
    for s in (1, 2, 3, 4):
        for k in range(5):
            zeilen = [[i % 6561 + 6561 * c for (l, i), c in sorted(D[s].items()) if l == k and i // 6561 == pr] for pr in range(81)]
            o.append(f"def D{s}_{k} : List (List Nat) := [\n  " + ",\n  ".join("[" + ", ".join(map(str, z)) + "]" for z in zeilen) + "]")
        o.append(f"/-- {text[s]} -/\ndef D{s} : List (List (List Nat)) := [" + ", ".join(f"D{s}_{k}" for k in range(5)) + "]\n")
    o.append("end BookCrossing.Stable\n")
    open(os.path.join(ziel, "Stable", "Data.lean"), "w").write("\n".join(o))
    # the kernel checks, split into small parts
    seiten = [(0, b, c, d) for b in range(3) for c in range(3) for d in range(3) if muster.normiert([0] * 9 + [b, c, d])]
    for k in range(5):
        o = ["import BookCrossing.Stable.Mask", f"/-! Kernel checks for the cyclic order number {k}: the inequality is strict except for the patterns in the lists. -/", "namespace BookCrossing.Stable", "open BookCrossing BookCrossing.Num BookCrossing.Flag",
             "-- one after the other, because every evaluation needs up to 2 GB of memory", "set_option Elab.async false", ""]
        o += [f"theorem z{k}_{b}{c}{d} : okP (ent (wa {k})) (ent (wb {k})) (env {a} {b} {c} {d}) (all4 {k} {a + 3 * b + 9 * c + 27 * d}) = true := by decide +kernel" for a, b, c, d in seiten]
        open(os.path.join(ziel, "Stable", f"Zero{k}.lean"), "w").write("\n".join(o + ["end BookCrossing.Stable", ""]))
    for k in range(2):
        o = ["import BookCrossing.Quad.Local", "/-! Kernel checks for the inequality for two vertices of each part (all sections, orders and pages, 65124 cases in two files). -/", "namespace BookCrossing.Stable", "-- one after the other, because of the memory", "set_option Elab.async false"]
        o += [f"theorem locQ_{sv}{sw} : okQ {sv} {sw} = true := by decide +kernel" for sv in ((0, 2), (4, 6))[k] for sw in (0, 2, 4, 6)]
        open(os.path.join(ziel, "Quad", f"LocalCheck{k}.lean"), "w").write("\n".join(o + ["end BookCrossing.Stable", ""]))
