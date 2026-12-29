"""Drawings of K_{8,n} on three pages with fewer crossings than the construction of de Klerk, Pasechnik and Salazar, for all n >= 4.

The vertices of the second part are given by their types (gap, pages of the edges to a_0, ..., a_7), listed in their order on the spine.
For all n >= 4 there is a drawing with seven types: four of them occur once, the other three occur equally often up to 1.
For n <= 23 there is also a drawing with nine types, eight of them in one gap. For most of these n it has fewer crossings. The better one of the two drawings is optimal for every n (Theorem 3(c) of the paper).
All crossings are counted from the definition: two edges cross if they are on the same page and their end points alternate on the spine.
Call: python3 zeichnung8.py [largest n]"""
import sys

TYPES = [(0, "00001100"), (0, "00011122"), (0, "01111122"), (3, "11102200"), (6, "22222011"), (6, "22200011"), (6, "22000000")]
BASE = {0: [0, 2, 4, 6], 1: [0, 2, 4, 6, 1], 2: [0, 2, 4, 6, 1, 5]}          # for n = 4, 5, 6; three more vertices: 1, 3, 5

# the nine types and their multiplicities
NINE = [(0, "00002221"), (0, "00022221"), (0, "00022211"), (0, "00222211"), (0, "00222111"), (0, "02222111"), (0, "02221111"), (0, "12221111"), (4, "11122000")]
MULT = {
    4: (1, 0, 0, 1, 0, 0, 0, 1, 1), 5: (1, 0, 0, 1, 0, 0, 0, 1, 2), 6: (1, 1, 0, 0, 0, 1, 0, 1, 2), 7: (1, 1, 0, 1, 0, 0, 1, 1, 2),
    8: (1, 1, 0, 1, 0, 0, 1, 1, 3), 9: (1, 1, 0, 1, 1, 0, 1, 1, 3), 10: (2, 1, 0, 1, 1, 0, 1, 1, 3), 11: (2, 1, 0, 1, 1, 0, 1, 1, 4),
    12: (2, 1, 0, 1, 1, 1, 1, 1, 4), 13: (2, 1, 1, 1, 1, 1, 1, 1, 4), 14: (2, 1, 1, 1, 1, 1, 1, 1, 5), 15: (2, 1, 1, 1, 1, 1, 2, 1, 5),
    16: (3, 1, 1, 1, 1, 1, 2, 1, 5), 17: (3, 1, 1, 1, 1, 1, 2, 1, 6), 18: (3, 1, 2, 1, 1, 1, 2, 1, 6), 19: (3, 1, 2, 1, 1, 1, 3, 1, 6),
    20: (3, 1, 2, 1, 1, 1, 3, 1, 7), 21: (4, 1, 1, 2, 1, 1, 3, 1, 7), 22: (4, 1, 2, 1, 2, 1, 3, 1, 7), 23: (4, 1, 2, 1, 2, 1, 3, 1, 8)}
VALUE = {4: 4, 5: 11, 6: 20, 7: 32, 8: 46, 9: 62, 10: 80, 11: 101, 12: 124, 13: 150, 14: 178, 15: 209, 16: 240, 17: 275, 18: 313, 19: 354, 20: 396, 21: 439, 22: 486, 23: 535}


def place(types):
    """positions of a_0, ..., a_7 and of the other vertices, and the page of every edge; a vertex in gap g lies between a_(g-1) and a_g"""
    step = len(types) + 1
    a = [i * step for i in range(8)]
    used, b, page = {}, [], []
    for g, f in types:
        used[g] = used.get(g, 0) + 1
        b.append((g - 1) * step + used[g])
        page.append([int(c) for c in f])
    assert len(set(a + b)) == 8 + len(types)
    return a, b, page


def drawing(n):
    """the drawing with seven types"""
    return place([TYPES[x] for x in sorted(BASE[(n - 4) % 3] + [1, 3, 5] * ((n - 4) // 3))])


def nine(n):
    """the drawing with nine types"""
    return place([t for t, k in zip(NINE, MULT[n]) for _ in range(k)])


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
        text = f"n = {n}: construction of de Klerk, Pasechnik and Salazar {kps}, drawing with seven types {c}"
        if n in MULT:
            c9 = crossings(*nine(n))
            assert sum(MULT[n]) == n and c9 == VALUE[n] <= c
            text += f", with nine types {c9}"
        print(text)
