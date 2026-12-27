"""Least number of crossings of the drawings with the types s_0, ..., s_4 in Section 3 of the paper for m = 3a + 1 over all x_0, ..., x_4 with sum n, for n = 1 (mod 3) also with m and n exchanged, minus U(m, n).
Call: python3 five.py m,n m,n ..."""
import sys


def U(m, n):
    return (m - 1) * (m - 2) // 6 * ((n - 1) * (n - 2) // 6)


def five(m, n):
    a = m // 3; c = a * (3 * a - 1) // 2; C = lambda k: k * (k - 1) // 2; best = None
    for y0 in range(n + 1):
        for y1 in range(n + 1 - y0):
            y2 = n - y0 - y1; base = c * (C(y0) + C(y1) + C(y2))
            for x2 in range(y1 + 1):
                for x3 in range(y2 + 1):
                    v = base - a * (x2 * (y1 - x2) + x3 * (y2 - x3)) + (a - 1) * y0 * (x2 + x3) + x2 * x3
                    if best is None or v < best[0]: best = v, (y0, y1 - x2, x2, x3, y2 - x3)
    return best[0] - U(m, n), best[1]


def least(m, n):
    r = [(0, None)]
    if m % 3 == 1: r.append(five(m, n))
    if n % 3 == 1: r.append(five(n, m))
    return min(r, key=lambda t: t[0])


if __name__ == "__main__":
    for z in sys.argv[1:]:
        m, n = map(int, z.split(",")); print(m, n, U(m, n), least(m, n))
