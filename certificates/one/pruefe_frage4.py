"""Check of the argument in Question 4 of Section 15: the constant in Theorem 5 is not optimal for m = 3a + 1 >= 10.

The type t arises from s_2 in Section 3 if all edges to the sixth block are moved to page 0. For a = 2, ..., 12 the program
counts the crossings between t and s_0, ..., s_4 from the definition and tests that they are a(a-1)/2, a^2 - 1, a^2 + a - 1, 1 and 0,
that s_1, s_2, t is an order of the three types in the same gap for which all pairs attain their least cost, that (C w)_i = c D for the
five types, and that (C w)_t = c D - (a-1)(a-2)(3a-2)/2. For fixed blocks all these numbers are polynomials in a: the costs have degree 2
and both sides of the last equation have degree at most 5, so eleven values of a prove them for all a >= 2.
Call: python3 pruefe_frage4.py (less than a second)"""
SIZES = lambda a: [a - 1, 1, 1, a - 1, 1, a - 1, 1]
PAGES = [(2, "1022201"), (5, "2200112"), (5, "2000112"), (6, "0001122"), (6, "0011122"), (5, "2000102")]      # s_0, ..., s_4 and t


def crosses(x, y, u, v): return (min(x, y) < u < max(x, y)) != (min(x, y) < v < max(x, y))


def cost(m, s, t, shift):
    """crossings between vertices of the types s and t; the vertex of type t is moved by `shift`"""
    b, c = 10 * s[0] - 5, 10 * t[0] - 5 + shift
    return sum(i != j and s[1][i] == t[1][j] and crosses(b, 10 * i, c, 10 * j) for i in range(m) for j in range(m))


good = True
for a in range(2, 13):
    m, c, D = 3 * a + 1, a * (3 * a - 1) // 2, (6 * a ** 3 - 5 * a * a + 7 * a - 4) // 2
    types = [(sum(SIZES(a)[:gap]), [int(p) for size, p in zip(SIZES(a), pages) for _ in range(size)]) for gap, pages in PAGES]
    w = [D - 2 * a + 2, D - c + a, c, c, D - c + a]
    least = lambda s, t: min(cost(m, s, t, d) for d in ((1, -1) if s[0] == t[0] else (0,)))
    t = types[5]; costs = [least(s, t) for s in types[:5]]
    ok = costs == [a * (a - 1) // 2, a * a - 1, a * a + a - 1, 1, 0]
    ok &= all(cost(m, types[i], types[j], 1) == least(types[i], types[j]) for i, j in ((1, 2), (1, 5), (2, 5)))
    ok &= all(sum(x * least(s, r) for x, r in zip(w, types[:5])) == c * D for s in types[:5])
    ok &= sum(x * y for x, y in zip(w, costs)) == c * D - (a - 1) * (a - 2) * (3 * a - 2) // 2
    print(f"m = {m}: costs {costs}, (Cw)_t - cD = {sum(x * y for x, y in zip(w, costs)) - c * D}", "ok" if ok else "ERROR"); good &= ok
print("everything confirmed" if good else "ERROR")
raise SystemExit(0 if good else 1)
