"""Checks the inequalities in the proof of Theorem 8(d) for random examples, with exact integer arithmetic and without Lean.
Everything is counted from the definitions in the paper (positions 0, ..., L - 1 on a line, eps = kind of the vertex, G = edges on one page).
Usage: python3 pruefe_satz_8d.py [number of random examples]"""
import random, sys
from itertools import combinations
from fractions import Fraction
R = random.Random(8)
ANZ = int(sys.argv[1]) if len(sys.argv) > 1 else 400
pos = lambda z: max(0, z)

def cross(e, f):
    a, b = sorted(e); c, d = sorted(f)
    return a < c < b < d or c < a < d < b

# --- Step 1: the inequality for the signs at the two ends -------------------------------------------------------------
def step1(N):
    L = 2 * N
    if R.random() < .5:
        eps = [1] * N + [-1] * N; R.shuffle(eps)
    else:                                                       # blocks
        b = R.randint(1, N); eps = [1 if (i // b) % 2 == 0 else -1 for i in range(L)]
        while sum(eps) > 0: eps[R.choice([i for i in range(L) if eps[i] == 1])] = -1
        while sum(eps) < 0: eps[R.choice([i for i in range(L) if eps[i] == -1])] = 1
    Delta = lambda i: sum(eps[x] != eps[(x + i) % L] for x in range(L))
    De = [Delta(i) for i in range(L)]
    assert sum(De) == L * N and De[0] == 0
    for s in range(L - 1):
        Dp = [sum(eps[(x + i) % L] for i in range(1, s + 1)) for x in range(L)]
        Dm = [sum(eps[(x - i) % L] for i in range(1, s + 1)) for x in range(L)]
        K = sum(2 * N - 2 * De[i] for i in range(1, s + 1))
        assert K == sum(eps[x] * Dp[x] for x in range(L)) == sum(eps[x] * Dm[x] for x in range(L))
        T = sum(abs(Dp[x] + Dm[y]) for x in range(L) for y in range(L) if eps[x] != eps[y])
        assert 2 * T >= abs(K) * De[s + 1]
        if 2 * De[s + 1] >= N and all(2 * De[i] < N for i in range(s + 1)): assert 4 * T >= s * N * N
    for i in range(L):
        for j in range(L - i): assert De[(i + j) % L] <= De[i] + De[j]

# --- a random page on which all edges at a vertex end in one interval ---------------------------------------------------
def page():
    P = R.randint(3, 5); S = R.randint(3, 8); L = P * S
    eps = [R.choice((1, -1)) for _ in range(L)]
    if R.random() < .5:
        b = R.randint(1, S); eps = [1 if (i // b) % 2 == 0 else -1 for i in range(L)]
    iv = lambda x: x // S
    if R.random() < .6:                                         # neighbouring vertices mostly have the same interval
        I = []
        for i in range(P):
            other = [j for j in range(P) if j != i]; cut = sorted(R.randint(0, S) for _ in range(len(other) - 1)); R.shuffle(other)
            I += [other[sum(c <= r for c in cut)] for r in range(S)]
    else: I = [R.choice([j for j in range(P) if j != iv(x)]) for x in range(L)]
    q = R.choice((.3, .6, .9, 1)); G = set()
    for x, y in combinations(range(L), 2):
        if eps[x] != eps[y] and iv(y) == I[x] and iv(x) == I[y] and R.random() < q: G.add((x, y))
    if R.random() < .5:                                         # remove some edges with many crossings
        for e in sorted(G):
            if sum(cross(e, f) for f in G) > R.choice((3, 6, 12)): G.discard(e)
    return P, S, L, eps, iv, I, G

def step3(st):
    P, S, L, eps, iv, I, G = page()
    E = lambda x, y: (min(x, y), max(x, y)) in G
    nb = [[y for y in range(L) if E(x, y)] for x in range(L)]; d = [len(v) for v in nb]
    c = sum(cross(e, f) for e, f in combinations(sorted(G), 2))
    u = [[sum(z < y for z in nb[x]) for y in range(L)] for x in range(L)]
    l = [[sum(z > x for z in nb[y]) for y in range(L)] for x in range(L)]
    B = [(x, y) for x in range(L) for y in range(L) if iv(y) == I[x] and iv(x) == I[y]]
    assert sum(u[x][y] * l[x][y] for x, y in B) <= 2 * c
    for t in (1, 2, 3):
        for rho in (8 * t, 8 * t + 3):
            g = sum(r * r for r in range(1, rho + 1))
            loss = sum(pos(rho - u[x][y] - l[x][y]) ** 2 for x in range(L) for y in nb[x]) + 2 * sum(u[x][y] * l[x][y] for x, y in B if not E(x, y)) + 2 * sum(sum(r * r for r in range(1, pos(rho - d[x]) + 1)) for x in range(L))
            assert 4 * c >= 2 * rho * rho * len(G) - 2 * L * g + loss
            st['loss'] += 1
            for x in range(L):
                for x2 in range(x + 1, min(L, x + t + 1)):
                    if iv(x) == iv(x2) and I[x] == I[x2] and eps[x] != eps[x2] and min(d[x], d[x2]) >= 2 * t:
                        w = sum(pos(rho - u[x][y] - l[x][y]) ** 2 for y in nb[x]) + sum(pos(rho - u[x2][y] - l[x2][y]) ** 2 for y in nb[x2]) + 2 * sum(u[x2][y] * l[x2][y] for y in nb[x]) + 2 * sum(u[x][y] * l[x][y] for y in nb[x2])
                        assert w >= t ** 3; st['pairs'] += 1
    # Step 4
    for i in range(P):
        for A in range(P):
            for D in range(P):
                if len({i, A, D}) == 3 and ((A - i) % P < (D - i) % P):
                    for low in (1, 2, 3):
                        XA = [x for x in range(i * S, i * S + S) if I[x] == A and d[x] >= low]; XB = [x for x in range(i * S, i * S + S) if I[x] == D and d[x] >= low]
                        assert sum(d[x] * d[z] for x in XA for z in XB if x < z) <= c
                        z = sum(1 for x in XA for y in XB if x < y)
                        for w in range(1, S):
                            for W in range(1, S + 2): assert W * sum(1 for x in XA for y in XB if abs(x - y) <= w) <= 2 * w * (z + W * (W + w))
                        st['step 4'] += 1
    # Case 2
    rho = max(1, round(sum(d) / L)) if G else 1
    for x in range(L):
        J = I[x]
        r = [sum(1 for z in nb[v] if (iv(v), iv(z)) in ((iv(x), J), (J, iv(x)))) for v in range(L)]
        RR = [(a, b) if iv(a) == iv(x) else (b, a) for a, b in G if {iv(a), iv(b)} == {iv(x), J}]
        kap = lambda x0, y0: sum((a > x0 and b >= y0) or (a <= x0 and b < y0) for a, b in RR)
        for y in range(J * S, J * S + S):
            if E(x, y): assert kap(x, y) == sum(cross((x, y), f) for f in RR) + sum(1 for a, b in RR if (a == x) != (b == y) and ((a > x and b == y) or (a == x and b < y)))
            for x1 in range(x + 1, (iv(x) + 1) * S):
                j = x1 - x
                if y - j < J * S: continue
                sig = sum(abs(r[x + i] - rho) + abs(r[y - i] - rho) for i in range(1, j + 1))
                y1 = R.randrange(J * S, J * S + S)
                assert rho * abs(sum(eps[x + i] + eps[y - i] for i in range(1, j + 1))) <= 2 * sig + 2 * kap(x, y) + 2 * kap(x1, y1)
                st['fit'] += 1
    # Case 3
    H = [0]
    for x in range(L): H.append(H[-1] + eps[x])
    dev = sum(abs(v - rho) for v in d)
    for x, y in G:
        assert rho * abs(H[y] - H[x + 1]) <= dev + sum(cross((x, y), f) for f in G) + d[x] + d[y]; st['heights'] += 1

# --- Step 2: deleting edges, for a random graph on the circle -----------------------------------------------------------
def step2():
    P = R.randint(3, 6); S = R.randint(2, 6); L = P * S; q = R.random()
    G = [(x, y) for x, y in combinations(range(L), 2) if x // S != y // S and R.random() < q]
    c = sum(cross(e, f) for e, f in combinations(G, 2)); nb = [[] for _ in range(L)]
    for a, b in G: nb[a].append(b); nb[b].append(a)
    for i in range(P):
        for A in range(P):
            for D in range(P):
                if len({i, A, D}) < 3: continue
                mu = [min(sum(y // S == A for y in nb[x]), sum(y // S == D for y in nb[x])) for x in range(i * S, i * S + S)]; M = sum(mu)
                assert M * M <= 2 * c + max(mu) * M

if __name__ == '__main__':
    for _ in range(max(1, ANZ // 8)): step1(R.randint(2, 11))
    print('Step 1: ok')
    for _ in range(ANZ // 4): step2()
    print('Step 2: ok')
    for u in range(25):
        for l in range(25):
            for rho in range(1, 25): assert 2 * u * l + pos(rho - u) ** 2 + pos(rho - l) ** 2 >= rho * rho + pos(rho - u - l) ** 2
    st = {'loss': 0, 'pairs': 0, 'step 4': 0, 'fit': 0, 'heights': 0}
    for _ in range(ANZ): step3(st)
    print('Steps 3 and 4, Cases 1 to 3: ok,', ', '.join(f'{k}: {v}' for k, v in st.items()))
