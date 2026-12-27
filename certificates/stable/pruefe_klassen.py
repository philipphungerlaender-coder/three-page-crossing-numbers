"""Zeichnungen zu Satz 2(a) (nur Python, rund 20 Sekunden): eine Klasse der groesseren Partei hat i Knoten weniger als floor(n/3), i = 0, 1, 2.
1. die Kosten der Typen s_0, ..., s_4, t_z und v und die Aenderung, wenn die Kanten zwischen A_1 und dem letzten Knoten von B_0 oder dem ersten von B_1 auf Seite 0 wandern
2. zufaellige Zeichnungen (auch fuer m = 4): alle Kreuzungen direkt gezaehlt und mit der Formel verglichen
3. alle Zeichnungen fuer m <= 13 und n <= 40: U - g^(i)_{k,l} fuer alle i, k, l
4. die Tabelle mit n_0, n_1, n_2, j, j', t, die Formel fuer n <= 2m + 3 und m = 4: dort ist U - g der Wert von de Klerk, Pasechnik und Salazar"""
import itertools, random

def bino(w): return w * (w - 1) // 2
def U(m, n): return ((m - 1) * (m - 2) // 6) * ((n - 1) * (n - 2) // 6)
def kappa(j, k): return bino(k) if j == 0 else max(k - j, 0) ** 2 // 4
def groessen(n, i):
    n0 = n // 3 - i; n1 = (n - n0) // 2; n2 = n - n0 - n1
    return n0, n1, n2, n2 - n0, n1 - n0, bino(n0) + bino(n1) + bino(n2) - (n - 1) * (n - 2) // 6
def gikl(m, n, i, k, l):
    a = m // 3; n0, n1, n2, j, j2, t = groessen(n, i)
    return (k + l) * n0 - a * (k * (k - j) + l * (l - j2)) - k * l + max(kappa(j, k), kappa(j2, l)) - (a * a + a - 1) * t
def g(m, n):
    """g(m, n) fuer 4 <= m <= n"""
    a = m // 3
    if m % 3 != 1: return 2 * a - 1 if m % 3 == 2 and n % 3 == 1 else 0
    best = max(gikl(m, n, 0, k, l) for k in range(a + 1) for l in range(a + 1))
    for i in (1, 2):
        n0, n1, n2 = groessen(n, i)[:3]
        if n0 >= 0: best = max(best, max(gikl(m, n, i, k, l) for k in range(n2 + 1) for l in range(n1 + 1)))
    return best

class Typen:
    """Typ = (Luecke, Seiten der m Kanten); Luecke g liegt unmittelbar vor a_g"""
    def __init__(self, a):
        self.a, self.m = a, 3 * a + 1; bl = [a - 1, 1, 1, a - 1, 1, a - 1, 1]; self.st = [sum(bl[:i]) for i in range(8)]
        typ = lambda luecke, pg: (self.st[luecke], tuple(p for s, p in zip(bl, pg) for _ in range(s)))
        self.s = [typ(2, (1, 0, 2, 2, 2, 0, 1)), typ(5, (2, 2, 0, 0, 1, 1, 2)), typ(5, (2, 0, 0, 0, 1, 1, 2)), typ(6, (0, 0, 0, 1, 1, 2, 2)), typ(6, (0, 0, 1, 1, 1, 2, 2))]
        self.v = self.um(self.s[0], [self.st[2] + 1], 1)                       # Kante zum zweiten Knoten von A_0 auf Seite 1
    def um(self, t, plaetze, seite):
        f = list(t[1])
        for p in plaetze: f[p] = seite
        return t[0], tuple(f)
    def t(self, z): return self.um(self.s[0], [self.st[2]] + list(range(self.st[3], self.st[3] + z)), 1)
    def null(self, t): return self.um(t, range(self.st[5], self.st[6]), 0)      # Kanten nach A_1 auf Seite 0
    def paar(self, t, u):
        """Kreuzungen der Kanten an zwei Knoten vom Typ t und u, wobei t in derselben Luecke zuerst kommt"""
        p, q = 1000 * t[0] - 500, 1000 * u[0] - 499; c = 0
        for i, j in itertools.permutations(range(self.m), 2):
            if t[1][i] == u[1][j]:
                x, y = sorted((1000 * i, p)); c += (x < 1000 * j < y) != (x < q < y)
        return c
    def zeichnung(self, n, i, k, l, z, gross0):
        """Knoten der groesseren Partei in ihrer Reihenfolge; gross0: B_0 hat n_2 Knoten statt n_1; z Knoten vom Typ v (bei t_z einer)"""
        n0, n1, n2 = groessen(n, i)[:3]; B0, B1 = (n2, n1) if gross0 else (n1, n2); s = self.s
        b2 = [s[0]] * (n0 - z) + [self.v] * z; b0 = [s[1]] * (B0 - l) + [s[2]] * l; b1 = [s[3]] * k + [s[4]] * (B1 - k)
        if i == 2 or i == 1 and gross0: b0[-1] = self.null(b0[-1])
        if i == 2 or i == 1 and not gross0: b1[0] = self.null(b1[0])
        return b2, b0 + b1, B0, B1

def zaehle(T, liste, merk={}):
    c = 0
    for x, y in itertools.combinations(liste, 2):
        if (T.a, x, y) not in merk: merk[T.a, x, y] = T.paar(x, y)
        c += merk[T.a, x, y]
    return c

def teil1():
    for a in range(1, 7):
        T = Typen(a); c = a * (3 * a - 1) // 2; e = bino(a - 1); s = T.s
        kost = lambda x, y: T.paar(x, y) if x[0] != y[0] else min(T.paar(x, y), T.paar(y, x))
        assert [[kost(x, y) for y in s] for x in s] == [[c, 0, a - 1, a - 1, 0], [0, c, c - a, 0, 0], [a - 1, c - a, c, 1, 0], [a - 1, 0, 1, c, c - a], [0, 0, 0, c - a, c]]
        for z in range(a): assert [T.paar(y, T.t(z)) for y in s] == [c - bino(z + 1), 0, a - 1, a - 1 + bino(z), bino(z + 1)]
        assert [T.paar(y, T.v) for y in s] == [c - 1, 0, a - 1, a - 1, 1] and T.paar(T.v, T.v) == c
        for q in (1, 2):                                                       # letzter Knoten von B_0
            assert [T.paar(y, T.null(s[q])) - T.paar(y, s[q]) for y in s[:3]] == [e, -e, -e] and [T.paar(T.null(s[q]), y) - T.paar(s[q], y) for y in s[3:]] == [0, 0]
        for q in (3, 4):                                                       # erster Knoten von B_1
            assert [T.paar(y, T.null(s[q])) - T.paar(y, s[q]) for y in s[:3]] == [e, 0, 0] and [T.paar(T.null(s[q]), y) - T.paar(s[q], y) for y in s[3:]] == [-e, -e]
            for q2 in (1, 2): assert T.paar(T.null(s[q2]), T.null(s[q])) - T.paar(s[q2], s[q]) == e
        for q in range(1, 5): assert T.paar(T.v, T.null(s[q])) - T.paar(s[0], T.null(s[q])) == (q == 4)
    print("1. Kosten der Typen: stimmt fuer m = 4, 7, 10, 13, 16, 19")

def teil2(N):
    rnd = random.Random(1); typen = {a: Typen(a) for a in range(1, 6)}; n4 = 0
    for _ in range(N):
        a = rnd.randint(1, 5); T = typen[a]; i = rnd.randint(0, 2); n = rnd.randint(max(4, 3 * i), 40); n0, n1, n2, j, j2, t = groessen(n, i); gr = rnd.random() < 0.5
        B0, B1 = (n2, n1) if gr else (n1, n2); k, l, z = rnd.randint(0, B1), rnd.randint(0, B0), rnd.randint(0, n0); n4 += a == 1
        b2, rest = T.zeichnung(n, i, k, l, z, gr)[:2]; k1, l1 = B1 - n0, B0 - n0
        soll = U(T.m, n) - (k + l) * n0 + a * (k * (k - k1) + l * (l - l1)) + k * l - z * (k - k1 - z) + (a * a + a - 1) * t
        assert zaehle(T, b2 + rest) == soll, (T.m, n, i, k, l, z)
    print("2. zufaellige Zeichnungen:", N, "(davon", n4, "mit m = 4), alle gleich der Formel")

def teil3():
    N = 0
    for a, nmax in ((1, 40), (2, 40), (3, 40), (4, 40)):
        T = Typen(a); m = T.m
        for n in range(m, nmax + 1):
            for i in range(3):
                n0, n1, n2, j, j2, t = groessen(n, i)
                if n0 < 0: assert m == 4 and n <= 5 and i == 2 and max(gikl(m, n, i, k, l) for k in range(9) for l in range(9)) < 0; continue
                for k in range(0, (a if i == 0 else n2) + 1):
                    for l in range(0, (a if i == 0 else n1) + 1):
                        c = []
                        for gr, x, jx in ((False, k, j), (True, l, j2)):       # Bonus an der Ecke von B_1; im zweiten Fall das Spiegelbild
                            y = l if x == k and not gr else k
                            if jx == 0:
                                z = max(x - 1, 0); b2, rest = T.zeichnung(n, i, x, y, 0, gr)[:2]; b2[-1] = T.t(z)
                            else: b2, rest = T.zeichnung(n, i, x, y, max(x - jx, 0) // 2, gr)[:2]
                            c.append(zaehle(T, b2 + rest))
                        assert min(c) == U(m, n) - gikl(m, n, i, k, l), (m, n, i, k, l, c); N += 1
    print("3. alle Zeichnungen fuer m <= 13 und n <= 40:", N, "Tripel (i, k, l), immer genau U - g^(i)_{k,l}")

def teil4():
    tab = {0: ((0, 0, 0), (1, 0, 0), (1, 1, 0)), 1: ((2, 1, 1), (2, 2, 1), (3, 2, 2)), 2: ((3, 3, 3), (4, 3, 4), (4, 4, 5))}
    for n in range(6, 100):
        for i in range(3): assert groessen(n, i)[3:] == tab[i][n % 3]
    for m in range(4, 62, 3):
        a = m // 3
        for n in range(m, 2 * m + 4):
            b = n // 3; assert g(m, n) == (2 * b - 2 * a - 1, max(b, 2 * b - a - 1), 2 * b - 1)[n % 3]
    for n in range(4, 200): assert U(4, n) - g(4, n) == (n // 4) * (n - 2 * (n // 4 + 1))
    print("4. Tabelle, Formel fuer n <= 2m + 3 (m <= 61) und m = 4 (n < 200): stimmt")

if __name__ == "__main__":
    teil1(); teil2(3000); teil3(); teil4()
    print("alles in Ordnung")
