"""Prueft die Identitaet (quad) des Textes an Zufallszeichnungen mit beliebigen Klassengroessen und Seiten."""
import random, itertools
T = lambda m: (m - 1) * (m - 2) // 6
def lauf(rnd):
    t = [rnd.randint(1, 4) for _ in range(3)]; u = [rnd.randint(1, 4) for _ in range(3)]      # Klassengroessen
    folge = []
    for i in range(3): folge += [('a', i)] * t[i] + [('b', i)] * u[i]
    # einige vertauschte Nachbarn (beliebige Lage, solange die Reihenfolge innerhalb der Klassen klar ist)
    for _ in range(rnd.randint(0, 6)):
        k = rnd.randrange(len(folge) - 1); folge[k], folge[k + 1] = folge[k + 1], folge[k]
    A = [(p, c) for p, (s, c) in enumerate(folge) if s == 'a']; B = [(p, c) for p, (s, c) in enumerate(folge) if s == 'b']
    m, n = len(A), len(B); a, b = -(-m // 3), -(-n // 3)
    P = {(x, y): rnd.randrange(3) if rnd.random() < .5 else (A[x][1] + B[y][1]) % 3 for x in range(m) for y in range(n)}
    chi = lambda x, x2, y, y2: sum(P[p] == P[q] and ((lambda s, e, f, g: (s < f < e) != (s < g < e))(*sorted((A[p[0]][0], B[p[1]][0])), A[q[0]][0], B[q[1]][0])) for p, q in (((x, y), (x2, y2)), ((x, y2), (x2, y))))
    def Wa(x, x2):   # x vor x2 in derselben Klasse A_i
        i = A[x][1]; return [P[x, y] if B[y][1] == i else (2 * i + 1) % 3 if B[y][1] == (i + 1) % 3 else P[x2, y] for y in range(n)]
    def Wb(y, y2):
        j = B[y][1]; return [P[x, y2] if A[x][1] == j else P[x, y] if A[x][1] == (j + 1) % 3 else (2 * j + 2) % 3 for x in range(m)]
    c = 0; S = 0; Da = Db = 0
    for x, x2 in itertools.combinations(range(m), 2):
        ga = A[x][1] == A[x2][1]; W = Wa(x, x2) if ga else None
        if ga: Da += sum((b - W.count(l)) * (b - W.count(l) - 1) for l in range(3))
        for y, y2 in itertools.combinations(range(n), 2):
            gb = B[y][1] == B[y2][1]; V = Wb(y, y2) if gb else None; h = chi(x, x2, y, y2); c += h
            S += h + (ga and gb) - (ga and W[y] == W[y2]) - (gb and V[x] == V[x2])
    for y, y2 in itertools.combinations(range(n), 2):
        if B[y][1] == B[y2][1]: V = Wb(y, y2); Db += sum((a - V.count(l)) * (a - V.count(l) - 1) for l in range(3))
    t2 = sum((a - k) * (a - k - 1) for k in t); u2 = sum((b - k) * (b - k - 1) for k in u)
    assert 4 * c == 4 * T(m) * T(n) + 2 * Da + 2 * Db + 4 * S - t2 * u2, (t, u)
    return m % 3, n % 3
from collections import Counter
rnd = random.Random(3); print("Identitaet stimmt in allen Faellen, Reste (m,n):", sorted(Counter(lauf(rnd) for _ in range(1500)).items()))
