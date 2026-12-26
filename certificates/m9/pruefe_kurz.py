"""Second check of the finite computations for the two short lists in the proof of Theorem 1(b) (Section 5 of the paper), without Lean (NumPy, exact integer arithmetic).

Reads the lists L1 and L2 from BookCrossing/K9/Data.lean and the data in BookCrossing/K9/Exact/Data*.lean and Forms*.lean. For each of the two lists it tests:

 1. the numbers of crossings for all pairs of types, computed from the positions of the vertices on the line, are at least the costs of the types in the shorter list;
 2. one type from each of the sets X, Y and Z: pairwise cost 0, together cost at least 9 with every type;
 3. the quadratic forms for the types outside X, outside Y and outside Z;
 4. the least cost of 7 and of 8 types. All multisets of small cost are listed, one size after the other, and equal ones are identified. (The formal proof reaches every
    multiset only once, by a rule for the last element. Here no such rule is used.)

Call: python3 pruefe_kurz.py [directory with Data.lean]     (a few seconds)"""
import os, re, sys, time
from itertools import product
import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
DIR = sys.argv[1] if len(sys.argv) > 1 else os.path.join(HERE, "..", "..", "BookCrossing", "K9")
START = time.time()
good = True


def read(name): return open(os.path.join(DIR, name), encoding="utf-8").read()


def report(what, ok):
    global good
    good &= bool(ok)
    print(("ok    " if ok else "WRONG ") + what + "  (%.0f s)" % (time.time() - START), flush=True)


def types(nr):
    """entries (gap, pages of the nine edges counted from the gap) of the list L1 or L2"""
    s = re.search(r"def L%d : List Ent := \[\n(.*?)\]\n(?=def|end|/--)" % nr, read("Data.lean"), re.S).group(1)
    return [(int(d), [int(c) // 3 ** i % 3 for i in range(9)]) for d, c in re.findall(r"⟨(\d+), (\d+), \[\]⟩", s)]


def number(s, name): return int(re.search(rf"def {name} : Nat := (0x[0-9a-f]+|\d+)", s).group(1), 0)


def numbers(s, name): return [int(x) for x in re.search(rf"def {name} : List Nat := \[([^\]]*)\]", s).group(1).split(",")]


def cross(p, q, r, s):
    """do the edges pq and rs cross, for points on a line?"""
    if len({p, q, r, s}) < 4: return False
    p, q = min(p, q), max(p, q)
    return (p < r < q) != (p < s < q)


def cost(x, y):
    """crossings between the edges at two vertices of the types x and y. The vertex a_i has the position 10 i + 5, gap g begins at 10 g.
    If both vertices lie in the same gap, the better one of the two orders is taken."""
    (d, f), (e, g) = x, y
    values = []
    for u, v in ([(1, 2), (2, 1)] if d == e else [(1, 1)]):
        b, c = 10 * d + u, 10 * e + v
        values.append(sum(f[i] == g[j] and cross(b, 10 * ((d + i) % 9) + 5, c, 10 * ((e + j) % 9) + 5) for i in range(9) for j in range(9)))
    return min(values)


def form(s, name):
    """scale, constant b, weights, and for every type its index, its number w and its vector"""
    m = re.search(rf"def {name} : QC := ⟨(\d+), (\d+), \[([^\]]*)\], \[(.*?)\]⟩\n", s, re.S)
    z = re.findall(r"⟨(\d+), (\d+), \[([^\]]*)\]⟩", m[4] + "]⟩")
    return (int(m[1]), int(m[2]), np.array([int(x) for x in m[3].split(",")], dtype=object), [int(x[0]) for x in z],
            np.array([int(x[1]) for x in z], dtype=object), np.array([[int(v) for v in x[2].split(",")] for x in z], dtype=object))


for nr in (1, 2):
    F, s, forms = types(nr), read(f"Exact/Data{nr}.lean"), read(f"Exact/Forms{nr}.lean")
    R, index, N = number(s, f"R{nr}"), numbers(s, f"ix{nr}"), int(re.search(rf"def A{nr} : Mat := ⟨(\d+), R{nr}⟩", forms).group(1))
    D = np.array([[(R >> (9 * (N * i + j))) & 511 for j in range(N)] for i in range(N)])
    report(f"list {nr}: {len(F)} types, shorter list with {N} types and a symmetric matrix", len(index) == len(F) and max(index) < N and (D == D.T).all() and R < 1 << (9 * N * N))
    # 1. costs
    C = np.array([[cost(x, y) for y in F] for x in F])
    report("1. the costs in the shorter list are not larger", (C == C.T).all() and (D[np.ix_(index, index)] <= C).all())
    # 2. three types that can be removed together
    X, Y, Z = (numbers(s, f"{n}{nr}") for n in "XYZ")
    report(f"2. one type from each of X, Y, Z ({len(X)}, {len(Y)} and {len(Z)} types): pairwise cost 0, together at least 9 with every type",
           all(D[a, b] == D[a, c] == D[b, c] == 0 and (D[a] + D[b] + D[c]).min() >= 9 for a, b, c in product(X, Y, Z)))
    # 3. quadratic forms: 2 <u, v> + w + w' <= 2 K (D - 3) for all pairs, <u, u> + b <= 6 K + 9 w, and 5 b > 2 K
    for c, name, W in zip("abc", "XYZ", (X, Y, Z)):
        K, b, G, idx, w, U = form(forms, f"Q{nr}{c}")
        P, E = (U * G) @ U.T, D[np.ix_(idx, idx)].astype(object)
        ok = (2 * P + w[:, None] + w[None] <= 2 * K * (E - 3)).all() and (np.diag(P) + b <= 6 * K + 9 * w).all() and 5 * b > 2 * K and min(G) > 0 and min(w) >= 0
        report(f"3. quadratic form for the {len(idx)} types outside {name} ({len(G)} functions, K = {K}, b = {b})", ok and sorted(idx + W) == list(range(N)))
    # 4. all multisets of n types with cost at most B[n]. If one element is removed, the cost decreases on average by the fraction 2 / n, so B[n - 1] = floor(B[n] (n - 2) / n) suffices
    B = {8: 62}
    for n in range(8, 2, -1): B[n - 1] = B[n] * (n - 2) // n
    sets, costs, count, least = np.arange(N, dtype=np.uint8)[:, None], np.zeros(N, int), [N], None
    for n in range(2, 9):
        total = sum(D[sets[:, i]] for i in range(sets.shape[1])) + costs[:, None]
        a, t = np.nonzero(total <= B[n])
        new, costs = np.sort(np.c_[sets[a], t.astype(np.uint8)], axis=1), total[a, t]
        if len(new): new, i = np.unique(new, axis=0, return_index=True); costs = costs[i]
        sets = new; count.append(len(sets))
        if n == 7: least = int(costs.min())
    report("4. multisets of 1, ..., 8 types with cost at most %s: %s, for sizes 1 to 7 together %d; least cost of 7 types: %d, 8 types cost at least 63"
           % ([0] + [B[n] for n in range(2, 9)], count, sum(count[:7]), least), least >= 45 and count[7] == 0)
print("All checks passed:", good)
sys.exit(0 if good else 1)
