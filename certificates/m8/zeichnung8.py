"""Drawings of K_{8,n} on three pages with fewer crossings than the construction of de Klerk, Pasechnik and Salazar, for all n >= 4.

The vertices of the second part have seven types (gap, pages of the edges to a_0, ..., a_7), listed in their order on the spine.
Four types occur once, the other three types a, a', b occur equally often up to 1. All crossings are counted from the definition:
two edges cross if they are on the same page and their end points alternate on the spine.
For n = 8, 12, 14, 17, 18, 20, 21, 22 and 23 the file also contains better drawings. They were found by a local search. The one for n = 23 is optimal.
PAPER23 is the drawing for n = 23 in Section 3 of the paper. The formal proof uses this one. It has the same number of crossings.
Call: python3 zeichnung8.py [largest n]"""
import sys

TYPES = [(0, "00001100"), (0, "00011122"), (0, "01111122"), (3, "11102200"), (6, "22222011"), (6, "22200011"), (6, "22000000")]
BASE = {0: [0, 2, 4, 6], 1: [0, 2, 4, 6, 1], 2: [0, 2, 4, 6, 1, 5]}          # for n = 4, 5, 6; three more vertices: 1, 3, 5

# better drawings: for every gap the pages of the edges at its vertices, in their order on the spine
BETTER = {
    8: {1: "11110011 21110022 21100022 20000022",
         6: "02222200 02221100 02211100 12111111"},
    12: {2: "00222200 01222200 01222000 11220000 11220001 11200001 11200011 11100011",
         6: "22111202 22111002 22111002 22111002"},
    14: {0: "20000111 20000112 20000112 20001112 20001112",
         1: "10111122 00111222 00111222 00111222 02111222",
         5: "12222100 12220000 12221000 12221200"},
    17: {2: "10000011 12000011 12000011 12000111 22000111 22001111 22001112 22011112 22011122 22011122 22111122",
         6: "00222210 00222110 00222110 00222110 00222110 00222120"},
    18: {0: "01112221 01112220 01112220 01112220 01112220 21112220",
         4: "00001111 00021111 00021111 00021110 00221110 00221100 02221100 02221100 02221000 22221000 22221000 22222000"},
    20: {2: "00211100 02211100 02211100 02211100 02211100 02211100 02211000",
         3: "22210002 22110002 22110002 22110022 22110022 22110022 22100022",
         6: "11022201 11022201 11022201 11022221 11022021 11022011"},
    21: {1: "10000111 20000111 20000111 20000111 20001111 20001112 20011112 20011112 20011122 20111122 20111222 20111222 20111222 21111222",
         5: "02220100 02221100 02221100 02221100 02221100 02221100 02221000"},
    22: {2: "20011122 20011122 20011122 20011122 20011122 20011122 20111122",
         6: "11000111 11000211 11000211 11000211 10000211 10002211 10002211 00002211 00022211 00022211 00022210 00222210 00222210 00222210 00222200"},
    23: {2: "00122200 01122200 01122200 01122200 01122200 01122200 01122200 01022200",
         6: "22111122 22111022 22111022 22111022 21111022 21110022 21110022 11110022 11100022 11100022 11100021 11000021 11000021 11000021 11000001"}}

# the drawing for n = 23 in Section 3 of the paper
PAPER23 = {4: "11122000 " * 8,
           0: "00002221 " * 4 + "00022221 " + "00022211 " * 2 + "00222211 " + "00222111 " * 2 + "02222111 " + "02221111 " * 3 + "12221111"}


def better(n, gaps=None):
    """the better drawing for the numbers n in BETTER, or the drawing with the given gaps"""
    step = n + 1
    a = [i * step for i in range(8)]
    b, page = [], []
    for g, stars in (gaps or BETTER[n]).items():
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
        c = crossings(*better(n))
        assert c == {8: 46, 12: 124, 14: 179, 17: 275, 18: 313, 20: 396, 21: 439, 22: 486, 23: 535}[n]
        print(f"n = {n}, better drawing: {c} crossings instead of {7 * ((n - 1) * (n - 2) // 6) - (1, 3, 2)[n % 3]}")
    c = crossings(*better(23, PAPER23))
    assert c == 535
    print(f"n = 23, drawing in Section 3 of the paper: {c} crossings")
