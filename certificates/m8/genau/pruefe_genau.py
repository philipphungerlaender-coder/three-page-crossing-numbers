"""Second check of the finite computations behind the exact value of nu_3(K_{8,n}) for large n, without Lean (NumPy, exact integers, about ten seconds).

Reads K8/Data.lean, K8/Short.lean, K8/Exact/Data.lean and K8/Exact/Forms*.lean and tests:
  1. slack(s, t) = M W(s, t) (3 C(s, t) - 7) - squares is positive for s = t, except for the 72 images of the twelve page functions `reps` under permutations of the pages;
     at these the weight is 2^32 and all functions of second order are 0
  2. every type that has slack 0 with one of the twelve types is in the list F (249 types)
  3. a map from F to 145 types that never increases the number of crossings
  4. three products X x Y x Z of types whose crossings with every type add up to at least 7
  5. 27 quadratic forms for the lists that contain no type of one factor of every product
  6. the least costs of 4, 5, 6, 7 and 8 types (all multisets of small cost, level by level, duplicates are removed)
Crossings are computed from the positions of the vertices on the line.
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


# ---------------------------------------------------------------- the certificate with weights
text = read("Data.lean")
k, _, M, a, l, wm = map(int, re.search(r"def Q8 : WC := ⟨(\d+), (\d+), rT, rS, (\d+), (\d+), (\d+), (\d+), wt, gs⟩", text).groups())
m = k + 4; N2, N3 = 2 ** m, 3 ** m
assert (m, a, l) == (8, 3, 7)
def functions(name):
    out = []
    for line in re.search(r"def " + name + r" : List CFn := \[\n(.*?)\]\n(?=noncomputable|def|end|/--)", text, re.S).group(1).split("\n"):
        if line.strip():
            e, o, v = map(int, re.match(r"\s*⟨(\d+), (\d+), tab (\d+) \[", line).groups())
            out.append((e, o, np.array([fields(int(x, 16), v, N2) for x in re.findall(r"0x[0-9a-f]+", line)], dtype=np.int64)))
    return out
F3 = np.array([f[::-1] for f in itertools.product(range(3), repeat=m)], dtype=np.int64)
SETS = [((F3 == p) << np.arange(m)).sum(1) for p in range(3)]
MEMBER = (np.arange(N2)[:, None] >> np.arange(m)) & 1
v, _, x = re.search(r"def wt : Nat := wide3 (\d+) (\d+) 8 0 (0x[0-9a-f]+)", text).groups(); w = np.array(fields(int(x, 16), int(v), N3), dtype=np.int64)
block = re.search(r"def gs : List \(Nat × Nat\) := \[\n(.*?)\]\n(?=noncomputable|def|end|/--)", text, re.S).group(1)
g = np.array([np.array(fields(int(x, 16), int(v), N3), dtype=np.int64) - int(o) for o, v, x in re.findall(r"\((\d+), wide3 (\d+) \d+ 8 0 (0x[0-9a-f]+)\)", block)])
def alternate(x, y, u, v): return (min(x, y) < u < max(x, y)) != (min(x, y) < v < max(x, y))
def cross(g, h, shift):
    pos = [10 * i for i in range(m)]; b, d = 10 * g - 5, 10 * h - 5 + shift
    return np.array([[(g + i - h - j) % m != 0 and alternate(b, pos[(g + i) % m], d, pos[(h + j) % m]) for j in range(m)] for i in range(m)], dtype=np.int64)
def crossings(h, rows, cols):
    """C(s, t) for the types s = (0, F3[rows]) and t = (h, F3[cols])"""
    def total(x): table = MEMBER @ x @ MEMBER.T; return sum(table[SETS[p][rows]][:, SETS[p][cols]] for p in range(3))
    return total(cross(0, h, 0)) if h else np.minimum(total(cross(0, 0, 1)), total(cross(0, 0, -1)))
FUN = {name: functions(name) for name in ("rT", "rS")}
def squares(h, rows, cols):
    """sum of squares at the types (0, F3[rows]) and (h, F3[cols])"""
    P = np.zeros((len(rows), len(cols)), dtype=np.int64)
    for name, L in FUN.items():
        for e, o, t in L:
            for r in range(m):
                x = [t[r][SETS[p][rows]] for p in range(3)]; y = [t[(r + h) % m][SETS[p][cols]] for p in range(3)]
                if name == "rT": P += e * np.outer(x[0] + x[1] + x[2] - 3 * o, y[0] + y[1] + y[2] - 3 * o)
                else:
                    for p, q in ((0, 1), (0, 2), (1, 2)): P += e * np.outer(x[p] - x[q], y[p] - y[q])
    return P
def slack(h, rows, cols): return M * (w[rows][:, None] + w[cols][None] - g[:, rows].T @ g[:, cols]) * (a * crossings(h, rows, cols) - l) - squares(h, rows, cols)

short = read("Short.lean")
reps = [(int(x), int(y)) for x, y in re.findall(r"\((\d+), (\d+)\)", short[short.index("def reps"):short.index("def F")])]
F = [(int(d), int(c)) for d, c in re.findall(r"⟨(\d+), (\d+), \[\]⟩", short[short.index("def F"):])]
code = {tuple(f): i for i, f in enumerate(F3.tolist())}
optimal = sorted({code[tuple(p[x] for x in F3[c])] for c, _ in reps for p in itertools.permutations(range(3))})
report(f"{len(reps)} page functions with {len(optimal)} images, weight 2^32, functions of second order 0", len(reps) == 12 and len(optimal) == 72 and (w[optimal] == 2 ** 32).all() and (g[:, optimal] == 0).all())
# slack of every type with itself (the gap does not matter)
own = np.zeros(N3, dtype=np.int64)
for name, L in FUN.items():
    for e, o, t in L:
        for r in range(m):
            x = [t[r][SETS[p]] for p in range(3)]; own += e * ((x[0] + x[1] + x[2] - 3 * o) ** 2 if name == "rT" else (x[0] - x[1]) ** 2 + (x[0] - x[2]) ** 2 + (x[1] - x[2]) ** 2)
T1 = MEMBER @ cross(0, 0, 1) @ MEMBER.T; Cself = sum(T1[SETS[p], SETS[p]] for p in range(3)); own = M * (2 * w - (g * g).sum(0)) * (a * Cself - l) - own
rest = np.setdiff1d(np.arange(N3), optimal)
report(f"slack of the other {len(rest)} page functions with themselves at least {own[rest].min()}", own[rest].min() > 0)
FS, found, least = set(F), set(), None
rows = np.array([c for c, _ in reps])
for h in range(m):
    d = slack(h, rows, np.arange(N3)); least = int(d.min()) if least is None else min(least, int(d.min()))
    for i, j in zip(*np.nonzero(d <= 0)): found.add(((h + reps[i][1]) % m, int(j)))
report(f"types with slack 0 to one of the twelve types: {len(found)}, all in the list F ({len(F)} types); least slack {least}", found <= FS and least == 0)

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
