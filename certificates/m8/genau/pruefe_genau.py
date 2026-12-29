"""Second check of the finite computations about lists from the set F in the proof of the exact value of nu_3(K_{8,n}), without Lean (NumPy, exact integers, about ten seconds).

Reads K8/Short.lean, K8/Exact/Data.lean and K8/Exact/Forms*.lean and tests:
  1. a map from the list F of 249 types to 145 types that never increases the number of crossings
  2. three products X x Y x Z of types whose crossings with every type add up to at least 7
  3. 27 quadratic forms for the lists that contain no type of one factor of every product
  4. the least costs of 4, 5, 6, 7 and 8 types (all multisets of small cost, level by level, duplicates are removed)
Crossings are computed from the positions of the vertices on the line. The other parts of the proof are tested by ../pruefe_k8.py.
Call: python3 pruefe_genau.py [directory BookCrossing/K8]"""
import itertools, os, re, sys, time
import numpy as np

DIR = sys.argv[1] if len(sys.argv) > 1 else os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "..", "..", "BookCrossing", "K8")
START, FINE = time.time(), True


def report(text, ok):
    global FINE
    FINE &= bool(ok)
    print(("ok      " if ok else "ERROR   ") + text, f"({time.time() - START:.0f} s)", flush=True)


def read(name): return open(os.path.join(DIR, name), encoding="utf-8").read()
def fields(x, v, n):
    assert x >> (v * n) == 0
    b = x.to_bytes((v * n + 7) // 8 + 8, "little")
    return [(int.from_bytes(b[(v * i) // 8:(v * i) // 8 + 8 + v // 8], "little") >> ((v * i) % 8)) & ((1 << v) - 1) for i in range(n)]


m = 8
F3 = np.array([f[::-1] for f in itertools.product(range(3), repeat=m)], dtype=np.int64)
def alternate(x, y, u, v): return (min(x, y) < u < max(x, y)) != (min(x, y) < v < max(x, y))
short = read("Short.lean")
F = [(int(d), int(c)) for d, c in re.findall(r"⟨(\d+), (\d+), \[\]⟩", short[short.index("def F"):])]
report(f"the list F contains {len(F)} types", len(F) == len(set(F)) == 249)

# ---------------------------------------------------------------- the short list
def cost(s, t):
    (d, f), (e, h) = s, t; f, h = F3[f], F3[h]; out = []
    for u, v in ([(1, 2), (2, 1)] if d == e else [(1, 1)]):
        b, c = 10 * d + u, 10 * e + v; out.append(sum(f[i] == h[j] and (d + i - e - j) % 8 != 0 and alternate(b, 10 * ((d + i) % 8) + 5, c, 10 * ((e + j) % 8) + 5) for i in range(8) for j in range(8)))
    return min(out)
C = np.array([[cost(s, t) for t in F] for s in F])
data = read("Exact/Data.lean")
def number(name): return int(re.search(rf"def {name} : Nat := (0x[0-9a-f]+|\d+)", data).group(1), 0)
def numbers(name): return [int(x) for x in re.search(rf"def {name} : List Nat := \[([^\]]*)\]", data).group(1).split(",")]
N, R, ix = int(re.search(r"def A : Mat := ⟨(\d+),", data).group(1)), number("Rm"), numbers("ix")
D = np.array([[(R >> (9 * (N * i + j))) & 511 for j in range(N)] for i in range(N)])
report(f"map from {len(F)} to {N} types does not increase the number of crossings", len(ix) == len(F) and max(ix) < N and (D == D.T).all() and (C == C.T).all() and (D[np.ix_(ix, ix)] <= C).all())
PR = [[numbers(f"{s}{i}") for s in "XYZ"] for i in (1, 2, 3)]
for X, Y, Z in PR:
    report(f"product with {len(X)}, {len(Y)}, {len(Z)} types: at least 7 crossings with every type", all(len({x, y, z}) == 3 and (D[x] + D[y] + D[z]).min() >= 7 for x, y, z in itertools.product(X, Y, Z)))
ranks = []
for i, j, k in itertools.product(range(3), repeat=3):
    name = "xyz"[i] + "xyz"[j] + "xyz"[k]; s = read(f"Exact/Forms{'XYZ'[i]}.lean"); q = re.search(rf"def Q{name} : QF := ⟨(\d+), \[([^\]]*)\], \[(.*?)\]⟩\n", s, re.S)
    E, G = int(q[1]), np.array([int(x) for x in q[2].split(",")], dtype=object); z = re.findall(r"⟨(\d+), (\d+), \[([^\]]*)\]⟩", q[3] + "]⟩")
    I, W, U = [int(x[0]) for x in z], np.array([int(x[1]) for x in z], dtype=object), np.array([[int(v) for v in x[2].split(",")] for x in z], dtype=object)
    P = (U * G) @ U.T; o = np.diag(P); K = D[np.ix_(I, I)].astype(object); ranks.append(len(G))
    good = E > 0 and min(G) > 0 and min(W) >= 0 and (2 * P + W[:, None] + W[None] + 14 * E <= 6 * E * K).all() and (o <= 14 * E + 10 * W).all() and (o < 15 * E + 9 * W).all() and (3 * o < 46 * E + 24 * W).all()
    if not (good and set(I) | set(PR[0][i]) | set(PR[1][j]) | set(PR[2][k]) == set(range(N))): report(f"quadratic form {name}", False)
report(f"27 quadratic forms with {min(ranks)} to {max(ranks)} functions", FINE)

# ---------------------------------------------------------------- least costs of 4 to 8 types
def search(n, bound):
    """all multisets with at most n types; removing the element of largest cost multiplies the cost by at most (j - 2) / j"""
    K = {n: bound}
    for j in range(n, 2, -1): K[j - 1] = K[j] * (j - 2) // j
    S, c, sizes = np.arange(N, dtype=np.uint8)[:, None], np.zeros(N, dtype=np.int64), []
    for j in range(2, n + 1):
        new, cn = [], []
        for part in range(0, len(S), 200000):
            T = S[part:part + 200000]; V = sum(D[T[:, i]] for i in range(T.shape[1])) + c[part:part + 200000, None]; q, t = np.nonzero(V <= K[j]); new.append(np.sort(np.c_[T[q], t.astype(np.uint8)], axis=1)); cn.append(V[q, t])
        S, c = np.concatenate(new), np.concatenate(cn)
        if len(S): key = np.ascontiguousarray(S).view(np.dtype((np.void, S.shape[1]))).ravel(); _, i = np.unique(key, return_index=True); S, c = S[i], c[i]
        sizes.append(len(S))
    return [K[j] for j in range(2, n + 1)], sizes
for n, value in ((4, 4), (5, 12), (6, 20), (7, 32), (8, 47)):
    K, sizes = search(n, value - 1); report(f"{n} types cost at least {value}: multisets with 2, ..., {n} types and cost at most {K}: {sizes}", sizes[-1] == 0)
print("everything confirmed" if FINE else "ERROR"); sys.exit(0 if FINE else 1)
