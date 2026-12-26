"""Stichprobe mit beliebig grossen ganzen Zahlen, Kreuzungen aus den Positionen auf der Linie (unabhaengig von geo8.co)"""
import pickle, sys, random
import numpy as np
zt = pickle.load(open(sys.argv[1], "rb")); random.seed(int(sys.argv[2]) if len(sys.argv) > 2 else 1); m = 8
def alt(x, y, u, v): return (min(x, y) < u < max(x, y)) != (min(x, y) < v < max(x, y))
def kreuz(g, f, h, e, sh):
    a = [10 * i for i in range(m)]; b, d = 10 * g - 5, 10 * h - 5 + sh
    return sum(1 for i in range(m) for j in range(m) if f[i] == e[j] and (g + i) % m != (h + j) % m and alt(b, a[(g + i) % m], d, a[(h + j) % m]))
def C(g, f, h, e): return kreuz(g, f, h, e, 0) if g != h else min(kreuz(g, f, h, e, 1), kreuz(g, f, h, e, -1))
num = lambda f: sum(c * 3 ** i for i, c in enumerate(f)); mk = lambda f: [sum(1 << i for i in range(m) if f[i] == p) for p in range(3)]
rT = [(e, a.tolist()) for e, a in zt["rT"]]; rS = [(e, a.tolist()) for e, a in zt["rS"]]; w = zt["w"]; G = zt["g"].tolist(); BN = zt["BN"]
def P(g, f, h, e):
    s = 0; A, B = mk(f), mk(e)
    for ew, t in rT:
        for r in range(m): s += ew * sum(t[(r + g) % m][x] for x in A) * sum(t[(r + h) % m][x] for x in B)
    for ew, t in rS:
        for r in range(m):
            x = [t[(r + g) % m][q] for q in A]; y = [t[(r + h) % m][q] for q in B]; s += ew * sum((x[p] - x[q]) * (y[p] - y[q]) for p, q in ((0, 1), (0, 2), (1, 2)))
    return s
def D(g, f, h, e):
    a, b = int(BN[num(f)]), int(BN[num(e)]); W = int(w[a]) + int(w[b]) - sum(x * y for x, y in zip(G[a], G[b])); assert W > 0; return zt["M"] * W * (3 * C(g, f, h, e) - 7) - P(g, f, h, e)
E = 3 * zt["M"] * 2 * zt["u"]; mi = 9.0; n = 0
for _ in range(1500):
    g, h = random.randrange(m), random.randrange(m); f = [random.randrange(3) for _ in range(m)]; e = [random.randrange(3) for _ in range(m)] if random.random() < 0.5 else [(x if random.random() < 0.8 else random.randrange(3)) for x in f[h - g:] + f[:h - g]]
    v = D(g, f, h, e); assert v >= 0; mi = min(mi, v / E); n += 1
print("Stichprobe", n, "kleinster Wert", mi)
T = [(0, (2, 2, 1, 1, 1, 0, 0, 0)), (2, (1, 0, 0, 2, 2, 2, 1, 0)), (5, (1, 1, 1, 0, 0, 2, 2, 0))]
print("optimales Tripel:", [[C(*s, *t) for t in T] for s in T], "Werte", [[D(*s, *t) for t in T] for s in T])
