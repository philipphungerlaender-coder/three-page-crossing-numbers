"""Drawings of K_{8,n} on three pages with fewer crossings than the construction of de Klerk, Pasechnik and Salazar, for all n >= 4.

The vertices of the second part have seven types (gap, pages of the edges to a_0, ..., a_7), listed in their order on the spine.
Four types occur once, the other three types a, a', b occur equally often up to 1. All crossings are counted from the definition:
two edges cross if they are on the same page and their end points alternate on the spine.
For n = 21, 22 and 23 the file also contains three drawings with 1, 1 and 2 crossings less. They were found by a local search.
Call: python3 zeichnung8.py [largest n]"""
import sys

TYPES = [(0, "00001100"), (0, "00011122"), (0, "01111122"), (3, "11102200"), (6, "22222011"), (6, "22200011"), (6, "22000000")]
BASE = {0: [0, 2, 4, 6], 1: [0, 2, 4, 6, 1], 2: [0, 2, 4, 6, 1, 5]}          # for n = 4, 5, 6; three more vertices: 1, 3, 5

# better drawings: for every gap the pages of the edges at its vertices, in their order on the spine
BETTER = {
    21: {1: "10000111 20000111 20000111 20000111 20001111 20001112 20011112 20011112 20011122 20111122 20111222 20111222 20111222 21111222",
         5: "02220100 02221100 02221100 02221100 02221100 02221100 02221000"},
    22: {2: "20011122 20011122 20011122 20011122 20011122 20011122 20111122",
         6: "11000111 11000211 11000211 11000211 10000211 10002211 10002211 00002211 00022211 00022211 00022210 00222210 00222210 00222210 00222200"},
    23: {2: "00122200 01122200 01122200 01122200 01122200 01122200 01122200 01022200",
         6: "22111122 22111022 22111022 22111022 21111022 21110022 21110022 11110022 11100022 11100022 11100021 11000021 11000021 11000021 11000001"}}


def better(n):
    """the better drawing for n = 21, 22 or 23"""
    step = n + 1
    a = [i * step for i in range(8)]
    b, page = [], []
    for g, stars in BETTER[n].items():
        for r, f in enumerate(stars.split()):
            b.append((g - 1) * step + r + 1)
            page.append([int(c) for c in f])
    assert len(b) == n and len(set(a + b)) == 8 + n
    return a, b, page


def drawing(n):
    """positions of a_0, ..., a_7 and of the n other vertices, and the page of every edge"""
    kinds = sorted(BASE[(n - 4) % 3] + [1, 3, 5] * ((n - 4) // 3))
    step = n + 1
    a = [i * step for i in range(8)]                                        # a vertex in gap g lies between a_(g-1) and a_g
    used, b, page = {}, [], []
    for x in kinds:
        g, f = TYPES[x]
        used[g] = used.get(g, 0) + 1
        b.append((g - 1) * step + used[g])
        page.append([int(c) for c in f])
    assert len(set(a + b)) == 8 + n
    return a, b, page


def crossings(a, b, page):
    edges = [(min(a[i], b[p]), max(a[i], b[p]), page[p][i]) for p in range(len(b)) for i in range(8)]
    c = 0
    for k, (x, y, s) in enumerate(edges):
        for u, v, t in edges[:k]:
            c += s == t and (x < u < y < v or u < x < v < y)
    return c


if __name__ == "__main__":
    for n in range(4, (int(sys.argv[1]) if len(sys.argv) > 1 else 30) + 1):
        c, kps = crossings(*drawing(n)), 7 * ((n - 1) * (n - 2) // 6)
        assert c == kps - (1, 3, 2)[n % 3]
        print(f"n = {n}: {c} crossings, construction of de Klerk, Pasechnik and Salazar: {kps}")
    for n in BETTER:
        print(f"n = {n}, better drawing: {crossings(*better(n))} crossings")
