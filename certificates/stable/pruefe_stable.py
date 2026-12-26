"""Second check of the finite computations behind the theorem on large m and n, without Lean (NumPy, exact integers).

Reads BookCrossing/Flag/Data.lean, BookCrossing/Stable/Data.lean and BookCrossing/Stable/SmallData.lean and tests:
1. The first certificate holds with equality exactly for the 3032 patterns in the lists D1, ..., D4 of Stable/Data.lean. For all others the sum is at least 1218692.
2. For every pattern in D1, one vertex can be doubled such that the larger drawing contains a K_{3,4} with a positive sum.
   For every pattern in D2, one vertex can be doubled such that the larger drawing contains a K_{3,4} with a positive sum or from D1.
3. The sum of the second certificate is 0 for the patterns in D4 and at least 44 for the patterns in D3.
4. D4 contains exactly the drawings of K_{3,4} that are contained in the drawings of de Klerk, Pasechnik and Salazar.
The programs that were used to find the data are not needed. Call: python3 pruefe_stable.py [directory BookCrossing]"""
import itertools, os, re, sys, time
import numpy as np
import muster, zertifikat

if __name__ == "__main__":
    ordner = sys.argv[1] if len(sys.argv) > 1 else os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "..", "BookCrossing")
    start = time.time()
    ok = True

    def melde(text, gut):
        global ok
        ok = ok and bool(gut)
        print(("ok      " if gut else "FAILURE ") + text, " (%.0f s)" % (time.time() - start), flush=True)

    text = open(os.path.join(ordner, "Stable", "Data.lean")).read()
    D = {}
    for s, k, block in re.findall(r"^def D(\d)_(\d) : List \(List Nat\) := \[\n(.*?)\]\n(?=def|/--)", text, re.M | re.S):
        zeilen = re.findall(r"\[([^\[\]]*)\]", block)
        assert len(zeilen) == 81
        D.setdefault(int(s), set()).update((int(k), int(x) % 6561 + 6561 * pr) for pr, z in enumerate(zeilen) for x in z.split(",") if x.strip())
    alle = set().union(*D.values())
    print("patterns in D1, ..., D4:", [len(D[s]) for s in sorted(D)])
    assert len(alle) == sum(len(x) for x in D.values())

    # 1. all patterns
    Z1, Z2 = zertifikat.big(os.path.join(ordner, "Flag", "Data.lean")), zertifikat.small(os.path.join(ordner, "Stable", "SmallData.lean"))
    I = muster.alle()
    F = muster.matrizen(I)
    gleich, klein = set(), []
    for k, X in enumerate(zertifikat.ORDERS):
        s = Z1.sums(X, F)
        assert s.min() >= 0
        gleich |= {(k, int(x)) for x in I[s == 0]}
        klein.append(int(s[s > 0].min()))
    melde(f"equality exactly for the {len(gleich)} patterns in the lists, otherwise at least {min(klein)} ({5 * len(I)} patterns)", gleich == alle)

    # 2. doubling
    typen = {s: {muster.typ(k, i) for k, i in D[s]} for s in D}
    scharf = set().union(*typen.values())
    print("drawings of K_{3,4} up to symmetry in D1, ..., D4:", [len(typen[s]) for s in sorted(typen)])
    vertreter = {s: {muster.typ(k, i): (k, i) for k, i in sorted(D[s])} for s in D}
    melde("D1: a doubled vertex gives a K_{3,4} with a positive sum", all(any(t not in scharf for t in muster.teile_nach_verdopplung(*z)) for z in vertreter[1].values()))
    melde("D2: a doubled vertex gives a K_{3,4} with a positive sum or from D1", all(any(t not in scharf or t in typen[1] for t in muster.teile_nach_verdopplung(*z)) for z in vertreter[2].values()))

    # 3. second certificate
    werte = {3: [], 4: []}
    for s in (3, 4):
        for k, X in enumerate(zertifikat.ORDERS):
            liste = np.array(sorted(i for l, i in D[s] if l == k), dtype=np.int64)
            if len(liste):
                werte[s] += Z2.sums(X, muster.matrizen(liste)).tolist()
    melde(f"second certificate: at least {min(werte[3])} on D3 ({len(werte[3])} patterns), {sorted(set(werte[4]))} on D4 ({len(werte[4])} patterns)", min(werte[3]) >= 44 and set(werte[4]) == {0} and len(werte[3]) == len(D[3]) and len(werte[4]) == len(D[4]))
    print("functions of the second certificate:", sum(len(x) for x in Z2.rows.values()), " A =", Z2.A, " B =", Z2.B)

    # 4. drawings of K_{3,4} in the drawings of de Klerk, Pasechnik and Salazar: classes A_0 B_0 A_1 B_1 A_2 B_2 around the circle, pages i + j
    normal = set()
    for u in itertools.combinations_with_replacement(range(3), 3):
        for v in itertools.combinations_with_replacement(range(3), 4):
            folge = [(2 * i, "a", i) for i in u] + [(2 * j + 1, "b", j) for j in v]
            folge.sort()
            normal.add(muster.kanon("".join(x[1] for x in folge), [[(i + j) % 3 for j in v] for i in u]))
    melde(f"D4 consists of the {len(normal)} drawings of K_(3,4) in the general construction", normal == typen[4])
    print("all checks passed" if ok else "NOT all checks passed")
    sys.exit(0 if ok else 1)
