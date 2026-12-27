"""Writes the two best drawings of K_{m,n} with i = 0 in the proof of Theorem 2(a) of the paper, m = 1 (mod 3), to the files NAME_0 and NAME_1 (starting drawings for nsearch.cpp).
In the first one the type t_z saves crossings with the vertices of type s_3, in the second one with the vertices of type s_2. Call: python3 start.py m n NAME"""
import sys
from gain import corner


def types(a):
    """gap (number of vertices before it) and pages of s_0, ..., s_4"""
    size = [a - 1, 1, 1, a - 1, 1, a - 1, 1]
    out = []
    for row in ("10|22201", "22001|12", "20001|12", "000112|2", "001112|2"):
        before, after = row.split("|")
        out.append((sum(size[:len(before)]), [int(p) for p, s in zip(before + after, size) for _ in range(s)]))
    return out


def drawings(m, n):
    """k, l and the two drawings; one token per vertex in the order of the spine, a or b followed by the pages of the edges"""
    a, b = m // 3, n // 3
    S, y1, y2, out = types(a), b + (n % 3 == 2), b + (n % 3 > 0), []
    g, k, l = max((corner(m, n, k, l), k, l) for k in range(a + 1) for l in range(a + 1))
    for p, q, v, w in ((k, l, y1, y2), (l, k, y2, y1)):
        z = max(p - 1 if w == b else (p - 1) // 2, 0)
        t = (S[0][0], [1 if a <= i <= a + z else x for i, x in enumerate(S[0][1])])
        blocks = [(S[0], b - 1), (t, 1), (S[1], v - q), (S[2], q), (S[3], p), (S[4], w - p)]
        d = []
        for i in range(m + 1):
            for (gap, f), x in blocks:
                if gap == i: d += ["b" + "".join(map(str, f))] * x
            if i < m: d.append("a")
        out.append(d)
    return k, l, out


if __name__ == "__main__":
    m, n = int(sys.argv[1]), int(sys.argv[2])
    k, l, D = drawings(m, n)
    for i, d in enumerate(D): open(f"{sys.argv[3]}_{i}", "w").write(" ".join(d) + "\n")
    print(f"K_{{{m},{n}}}: k = {k}, l = {l}")
