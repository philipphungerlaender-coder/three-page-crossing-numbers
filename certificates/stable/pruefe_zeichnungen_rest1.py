"""Direct count of the crossings of the drawings of K_{m,n} for m = 3a + 1 (only the Python standard library).

The drawings consist of the five types s_0, ..., s_4 in Section 3 of the paper with different multiplicities. The program counts the crossings by the
definition: two edges cross if they are on the same page and their ends alternate on the line. It compares U(m, n) minus this number with
  b, 2b - a - 1, 2b - 1 and 2b - 2a - 1      for n = 3b + 1 (twice), 3b + 2 and 3b and the multiplicities in the proof of Theorem 2(a),
  3b - 5a - 2, 3b - 3a - 2 and 4b - 4a - 4   for n = 3b, 3b + 1 and 3b + 2 and the multiplicities after Theorem 2, which show that the factors 3 and 2 are best possible."""
import sys
from itertools import combinations

SEITEN = ["1002201", "2200112", "2000112", "0001122", "0011122"]   # pages of the edges to the seven blocks
LUECKE = [2, 5, 5, 6, 6]                                            # the type lies after so many blocks


def zeichnung(a, x):
    """order of the vertices on the line and the pages of the edges"""
    groessen = [a - 1, 1, 1, a - 1, 1, a - 1, 1]
    linie, seiten, na, nb = [], [], 0, 0
    block = []
    for i, g in enumerate(groessen):
        for _ in range(g):
            linie.append(("a", na)); block.append(i); na += 1
        for t in range(5):                                          # s_1 before s_2 and s_3 before s_4
            if LUECKE[t] == i + 1:
                for _ in range(x[t]):
                    linie.append(("b", nb)); seiten.append(t); nb += 1
    return linie, [[int(SEITEN[t][block[p]]) for p in range(na)] for t in seiten]


def kreuzungen(linie, seite):
    pos = {v: i for i, v in enumerate(linie)}
    m, n, summe = len(seite[0]), len(seite), 0
    for s in range(3):
        kanten = [tuple(sorted((pos["a", p], pos["b", q]))) for q in range(n) for p in range(m) if seite[q][p] == s]
        summe += sum(u < x < v < y or x < u < y < v for (u, v), (x, y) in combinations(kanten, 2) if len({u, v, x, y}) == 4)
    return summe


if __name__ == "__main__":
    U = lambda m, n: (m - 1) * (m - 2) // 6 * ((n - 1) * (n - 2) // 6)
    fehler = faelle = 0
    for a in range(1, 6):
        for b in range(2, 3 * a + 5):
            m = 3 * a + 1
            for x, soll in (((b, b, 1, 0, b), b), ((b, b, 1, 1, b), 2 * b - 1), ((b, b - 1, 1, 1, b - 1), 2 * b - 2 * a - 1), ((b, b, 1, 1, b - 1), 2 * b - a - 1),
                            ((b, b - 1, 1, 2, b - 2), 3 * b - 5 * a - 2), ((b, b - 1, 2, 1, b - 1), 3 * b - 3 * a - 2), ((b, b - 1, 2, 2, b - 1), 4 * b - 4 * a - 4)):
                faelle += 1
                ist = U(m, sum(x)) - kreuzungen(*zeichnung(a, x))
                if ist != soll:
                    fehler += 1
                    print("different:", m, sum(x), x, ist, soll)
    print("drawings:", faelle, " different:", fehler)
    sys.exit(1 if fehler else 0)
