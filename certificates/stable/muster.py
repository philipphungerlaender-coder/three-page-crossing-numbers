"""Drawings of K_{3,4} as in BookCrossing/Stable/Data.lean, and drawings of K_{3,4} inside of larger drawings.

A pattern (k, I) consists of the number k of the cyclic order (zertifikat.ORDERS) and the pages: I = sum of f(e) 3^e, where f(e) is the page of the edge e = a_EA[e] b_EB[e].
The vertices are numbered in the order of their positions. Names of the pages: f(8) = 0, and the first page different from 0 among f(9), f(10), f(11) is 1."""
import itertools
import numpy as np
import zertifikat

EA = (0, 2, 1, 1, 2, 0, 1, 2, 0, 0, 1, 2)
EB = (3, 2, 1, 0, 0, 2, 3, 1, 0, 1, 2, 3)


def normiert(f):
    """are the names of the pages chosen as described above?"""
    rest = [c for c in f[9:12] if c != 0]
    return f[8] == 0 and (not rest or rest[0] == 1)


def seiten(I):
    """matrix of the pages of a pattern, row = a, column = b"""
    M = [[0] * 4 for _ in range(3)]
    for e in range(12):
        M[EA[e]][EB[e]] = I // 3 ** e % 3
    return M


def alle():
    """all numbers I with normalized pages"""
    kopf = [sum(c * 3 ** (e + 8) for e, c in enumerate(f)) for f in itertools.product(range(3), repeat=4) if normiert((0,) * 8 + f)]
    return np.array([h + r for h in sorted(kopf) for r in range(3 ** 8)], dtype=np.int64)


def matrizen(I):
    """array of the matrices of the pages for an array of numbers I"""
    F = np.zeros((len(I), 3, 4), np.int64)
    for e in range(12):
        F[:, EA[e], EB[e]] = I // 3 ** e % 3
    return F


def kanon(wort, M):
    """The drawing up to rotation, reflection and names of the pages. wort: letters a and b around the circle, M: pages, rows and columns in this order."""
    n, best = len(wort), None
    nr, za, zb = [], 0, 0
    for w in wort:
        nr.append(za if w == "a" else zb)
        za, zb = za + (w == "a"), zb + (w == "b")
    for richtung in (1, -1):
        for start in range(n):
            q = [(start + richtung * i) % n for i in range(n)]
            namen = {}
            c = (tuple(wort[x] for x in q), tuple(namen.setdefault(M[nr[x]][nr[y]], len(namen)) for x in q if wort[x] == "a" for y in q if wort[y] == "b"))
            if best is None or c < best:
                best = c
    return best


def wort(k):
    return "".join("a" if p in zertifikat.ORDERS[k] else "b" for p in range(7))


def typ(k, I):
    return kanon(wort(k), seiten(I))


def teile_nach_verdopplung(k, I):
    """all drawings of K_{3,4} that contain a vertex and its copy, if one vertex of the pattern is replaced by two neighbouring vertices with the same pages.
    The copies of a vertex are interchangeable, so one of the other vertices of the same part is left out."""
    w, M = wort(k), seiten(I)
    platz = {"a": [p for p in range(7) if w[p] == "a"], "b": [p for p in range(7) if w[p] == "b"]}
    for teil, anzahl in (("a", 3), ("b", 4)):
        for doppelt in range(anzahl):
            for weg in range(anzahl):
                if weg != doppelt:
                    nummern = sorted([i for i in range(anzahl) if i != weg] + [doppelt])
                    if teil == "a":
                        neu = [M[i] for i in nummern]
                        stellen = sorted([(platz["a"][i], "a") for i in nummern] + [(p, "b") for p in platz["b"]])
                    else:
                        neu = [[zeile[j] for j in nummern] for zeile in M]
                        stellen = sorted([(platz["b"][j], "b") for j in nummern] + [(p, "a") for p in platz["a"]])
                    yield kanon("".join(s[1] for s in stellen), neu)
