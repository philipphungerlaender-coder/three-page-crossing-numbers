"""Eine einzige falsche Kante zwischen gegenueberliegenden Klassen: Zahl der zusaetzlichen Kreuzungen gegen die Formel des Textes."""
import sys, itertools, random
sys.path.insert(0, __import__('os').path.dirname(__import__('os').path.abspath(__file__)))
from chk import cr
def bau(al, be):
    A = []; B = []; pos = 0; cA = []; cB = []
    for i in range(3):
        for _ in range(al[i]): A.append(pos); cA.append(i); pos += 1
        for _ in range(be[i]): B.append(pos); cB.append(i); pos += 1
    return A, B, [[(cA[s] + cB[v]) % 3 for v in range(len(B))] for s in range(len(A))], cA, cB
rnd = random.Random(5); n = 0
for _ in range(60):
    al = [rnd.randint(2, 4) for _ in range(3)]; be = [rnd.randint(2, 4) for _ in range(3)]
    A, B, P, cA, cB = bau(al, be); c0 = cr(A, B, P)
    for i in range(3):
        X = [s for s in range(len(A)) if cA[s] == i]; Y = [v for v in range(len(B)) if cB[v] == (i + 1) % 3]
        for l, x in enumerate(X):
            for k, y in enumerate(Y):
                r = len(X) - 1 - l; s = len(Y) - 1 - k
                Q = [z[:] for z in P]; Q[x][y] = 2 * i % 3; d1 = cr(A, B, Q) - c0
                Q[x][y] = (2 * i + 2) % 3; d2 = cr(A, B, Q) - c0
                f1 = al[(i + 1) % 3] * be[(i + 2) % 3] - l * k - r * s + be[i] * l + al[(i + 2) % 3] * k
                f2 = al[(i + 2) % 3] * be[i] - l * k - r * s + be[(i + 2) % 3] * r + al[(i + 1) % 3] * s
                assert d1 == f1 and d2 == f2, (al, be, i, l, k, d1, f1, d2, f2); n += 1
print("stimmt genau in", n, "Faellen je Seite")
