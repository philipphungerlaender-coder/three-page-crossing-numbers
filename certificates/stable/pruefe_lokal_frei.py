"""Second check of the local inequality with the additional terms in BookCrossing/Sharp/Local.lean and BookCrossing/Value/Local.lean, without Lean
(only the Python standard library, less than a second).

Notation as in pruefe_lokal.py. The inequality holds with the following terms at the same time:
  -2 for two disjoint wrong edges between opposite classes that are on different pages and whose b-vertices are in different classes,
  +1 for two such edges on the same page whose b-vertices are in different classes,
  +1 if the four vertices are free: v is left of w in B_j, s is left of t in a neighbouring class, no pair is in the wrong order, and the page of the
     outer edge (v t for A_j on the right, w s for A_{j+2} on the left) is different from the pages of v s and w t."""
import collections, itertools, sys
from pruefe_lokal import differenz, lagen


def paare(sv, sw, ss, st, f1, f2, f3, f4):
    """for the pairs v s, w t and v t, w s: is it on the same page? Only if both edges are wrong edges between opposite classes and v and w are in different classes"""
    jv, jw, i_s, it = sv // 2 % 3, sw // 2 % 3, ss // 2, st // 2
    gegen = lambda j, i, f: i == (j + 1) % 3 and f != 0
    if jv != jw and gegen(jv, i_s, f1) and gegen(jw, it, f4):
        yield (jv + i_s + f1 - jw - it - f4) % 3 == 0
    if jv != jw and gegen(jv, it, f2) and gegen(jw, i_s, f3):
        yield (jv + it + f2 - jw - i_s - f3) % 3 == 0


def frei(sv, sw, ss, st, vw, s_t, vs, vt, ws, wt, f1, f2, f3, f4):
    """number of ways in which the four vertices are free (0 or 1)"""
    inv = lambda sb, sa, links: (sa == sb + 1 and not links) or (sb == sa + 1 and links)
    if inv(sv, ss, vs) or inv(sv, st, vt) or inv(sw, ss, ws) or inv(sw, st, wt):
        return 0
    links_b = lambda x, y, vor: (x == y and vor) or (x == 6 and y == 0)
    n = 0
    # both orders of v, w and of s, t; g[x][y] is the page (minus the normal page) of the edge between the x-th b-vertex and the y-th a-vertex
    for bv, b_ok in (((0, 1), links_b(sv, sw, vw)), ((1, 0), links_b(sw, sv, not vw))):
        for av, a_ok in (((0, 1), ss == st and s_t), ((1, 0), ss == st and not s_t)):
            if not (b_ok and a_ok):
                continue
            g = [[(f1, f2), (f3, f4)][x][y] for x in bv for y in av]          # left-left, left-right, right-left, right-right
            j, i = (sv, sw)[bv[0]] // 2 % 3, ss // 2
            if i == j:                                                        # B_j, A_j: the outer edge joins the left b-vertex and the right a-vertex
                n += g[1] != g[0] and g[1] != g[3]
            if i == (j + 2) % 3:                                              # A_{j+2}, B_j: the outer edge joins the right b-vertex and the left a-vertex
                n += g[2] != g[0] and g[2] != g[3]
    return n


if __name__ == "__main__":
    kleinster, faelle, anzahl = collections.Counter(), 0, 0
    for l in lagen():
        for f in itertools.product(range(3), repeat=4):
            q = frei(*l, *f)
            wert = differenz(*l, *f) - sum(1 if seite else -2 for seite in paare(*l[:4], *f)) - q
            kleinster[wert] += 1
            faelle += 1
            anzahl += q
    print("cases:", faelle, " free:", anzahl, " smallest value with all additional terms:", min(kleinster), " equality in", kleinster[0], "cases")
    sys.exit(0 if min(kleinster) >= 0 else 1)
