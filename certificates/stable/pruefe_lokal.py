"""Second check of the local inequality in BookCrossing/Full/Local.lean, without Lean (only the Python standard library, a few seconds).

Four vertices v, w of the second part (classes B_0, B_1, B_2) and s, t of the first part (A_0, A_1, A_2) of a drawing close to the general construction.
On the line, the classes form the sections B_0 (right part), A_0, B_1, A_1, B_2, A_2, B_0 (left part) with the numbers 0, ..., 6. The edge between B_j and A_i is
normal if it is on page i + j; f is the page minus the normal page. B_j has the right neighbour A_j, the left neighbour A_{j+2} and the opposite class A_{j+1}.
The program tests for all positions of the four vertices, in which two sections with a distance of at least 2 are in the right order, and for all pages that

    [crossings of v s, w t and of v t, w s] + [v, w in the same class] [s, t in the same class] - [equal letters in the word of v, w] - [equal letters in the word of s, t]
        >= psi(v s; w t) + psi(v t; w s) + psi(w s; v t) + psi(w t; v s) - 2 [v s and w t are a bad pair] - 2 [v t and w s are a bad pair],

where a bad pair consists of two wrong edges between opposite classes with v and w in different classes, except for f = 2 at a vertex of B_j and f = 1 at a vertex of B_{j+2}.
Here psi(q p; w t) is 0 unless q p is a wrong edge between opposite classes or q and p are in the wrong order. The words and psi are defined below."""
import collections, itertools, sys

b = int


def psi(jq, jw, ip, it, w_q, q_w, t_p, p_t, fqp, fwt, fwp, fqt, iqp, iwt, iwp, iqt):
    """w_q: w is left of q in the same class, and so on; f..: pages minus normal pages; i..: the pair is in the wrong order"""
    r, falsch = 0, fwt != 0
    if ip == (jq + 1) % 3 and fqp == 2:
        r += b(jw == (jq + 1) % 3 and it == (jq + 2) % 3) - b(w_q and t_p) - b(q_w and p_t)
        r += b(w_q and it == jw) * (1 - 2 * falsch) + b(t_p and jw == (it + 1) % 3) * (1 - 2 * falsch)
        r -= b(q_w and it == (jw + 2) % 3 and fwt == 2) + b(p_t and jw == it and fwt == 2)
    if ip == (jq + 1) % 3 and fqp == 1:                                       # the mirror image
        r += b(jw == (jq + 2) % 3 and it == jq) - b(w_q and t_p) - b(q_w and p_t)
        r += b(q_w and it == (jw + 2) % 3) * (1 - 2 * falsch) + b(p_t and jw == it) * (1 - 2 * falsch)
        r -= b(w_q and it == jw and fwt == 1) + b(t_p and jw == (it + 1) % 3 and fwt == 1)
    if iqp:
        x, y = (jw - jq) % 3, (it - ip) % 3
        r += b(x == 0 and y == 0) * (1 - b(fwp == 0) - b(fqt == 0)) + b(x == y != 0) - b(x == 0 and y != 0 and fwp == y) - b(x != 0 and y == 0 and fqt == x)
        r -= 2 * (b(falsch) + b(iwt) + b(y != 0 and fqt != 0) + b(x != 0 and fwp != 0) + b(iwp) + b(iqt))
    return r


def differenz(sv, sw, ss, st, vw, s_t, vs, vt, ws, wt, f1, f2, f3, f4):
    """left side minus right side without the terms for bad pairs. sv, sw, ss, st: sections; vw, s_t, ...: v is left of w on the line, s is left of t, ...; f1, ..., f4: edges v s, v t, w s, w t"""
    jv, jw, i_s, it = sv // 2 % 3, sw // 2 % 3, ss // 2, st // 2
    v_w, w_v = (sv == sw and vw) or (sv == 6 and sw == 0), (sv == sw and not vw) or (sw == 6 and sv == 0)
    s_l, t_l = ss == st and s_t, ss == st and not s_t
    inv = lambda sb, sa, links: (sa == sb + 1 and not links) or (sb == sa + 1 and links)
    ivs, ivt, iws, iwt = inv(sv, ss, vs), inv(sv, st, vt), inv(sw, ss, ws), inv(sw, st, wt)
    seite = lambda j, i, f: (j + i + f) % 3
    kreuzung = b(((vw == ws) != (vt != s_t)) and seite(jv, i_s, f1) == seite(jw, it, f4)) + b(((vw == wt) != (vs == s_t)) and seite(jv, it, f2) == seite(jw, i_s, f3))
    # letters: for v left of w in B_j the page of v s on the right neighbour, the page of w s on the left one and the normal page on the opposite class, and so on
    wort_b = lambda j, i, fl, fr: seite(j, i, fl if i == j else 0 if i == (j + 1) % 3 else fr)
    wort_a = lambda i, j, fl, fr: seite(j, i, fr if j == i else fl if j == (i + 1) % 3 else 0)
    links = kreuzung + b(v_w or w_v) * b(s_l or t_l)
    links -= b(v_w and wort_b(jv, i_s, f1, f3) == wort_b(jv, it, f2, f4)) + b(w_v and wort_b(jw, i_s, f3, f1) == wort_b(jw, it, f4, f2))
    links -= b(s_l and wort_a(i_s, jv, f1, f2) == wort_a(i_s, jw, f3, f4)) + b(t_l and wort_a(it, jv, f2, f1) == wort_a(it, jw, f4, f3))
    rechts = psi(jv, jw, i_s, it, w_v, v_w, t_l, s_l, f1, f4, f3, f2, ivs, iwt, iws, ivt) + psi(jv, jw, it, i_s, w_v, v_w, s_l, t_l, f2, f3, f4, f1, ivt, iws, iwt, ivs)
    rechts += psi(jw, jv, i_s, it, v_w, w_v, t_l, s_l, f3, f2, f1, f4, iws, ivt, ivs, iwt) + psi(jw, jv, it, i_s, v_w, w_v, s_l, t_l, f4, f1, f2, f3, iwt, ivs, ivt, iws)
    return links - rechts


def schlecht(sv, sw, ss, st, f1, f2, f3, f4):
    """number of bad pairs: two wrong edges only need the correction 2 if v and w are in different classes, and not for f = 2 at B_j and f = 1 at B_{j+2}"""
    jv, jw, i_s, it = sv // 2 % 3, sw // 2 % 3, ss // 2, st // 2
    gegen = lambda j, i, f: i == (j + 1) % 3 and f != 0
    ecken = lambda j1, x1, j2, x2: x1 == 2 and x2 == 1 and j2 == (j1 + 2) % 3
    paar = lambda j1, i1, x1, j2, i2, x2: gegen(j1, i1, x1) and gegen(j2, i2, x2) and j1 != j2 and not ecken(j1, x1, j2, x2) and not ecken(j2, x2, j1, x1)
    return b(paar(jv, i_s, f1, jw, it, f4)) + b(paar(jv, it, f2, jw, i_s, f3))


def rest(*z):
    """left side minus right side"""
    return differenz(*z) + 2 * schlecht(*z[:4], *z[10:])


def lagen():
    """sections and orders of the four vertices"""
    for sv, sw, ss, st in itertools.product((0, 2, 4, 6), (0, 2, 4, 6), (1, 3, 5), (1, 3, 5)):
        abschnitt = dict(v=sv, w=sw, s=ss, t=st)
        for folge in itertools.permutations("vwst"):
            if all(abschnitt[y] - abschnitt[x] > -2 for x, y in itertools.combinations(folge, 2)):
                vor = lambda x, y: folge.index(x) < folge.index(y)
                yield sv, sw, ss, st, vor("v", "w"), vor("s", "t"), vor("v", "s"), vor("v", "t"), vor("w", "s"), vor("w", "t")


if __name__ == "__main__":
    L = list(lagen())
    werte = collections.Counter(rest(*l, *f) for l in L for f in itertools.product(range(3), repeat=4))
    print("positions:", len(L), " cases:", sum(werte.values()), " smallest value:", min(werte), " equality in", werte[0], "cases")
    sys.exit(0 if min(werte) >= 0 else 1)
