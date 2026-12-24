"""Naechster Gitterpunkt (Nenner D) zur zentralen Loesung mit u'x_j = 0: ganzzahlige Korrektur ueber kleine Gewichte."""
from raum import *
import json, itertools
start, D, aus = sys.argv[1], int(sys.argv[2]), sys.argv[3]
z = np.load(start); u = z["u"]; T2 = z["T2"]; nam = {name(int(s), sy.F): i for i, s in enumerate(T2)}; f = lambda k: u[nam[k]] * D
a1, ta, m, b1, a3, c1, c2, c3, c4, B, A, z1, z3 = keys = ["L0:00012", "L0:00112", "L0:01112", "L0:01122", "L0:01222", "L2:11022", "L2:21000", "L2:21002", "L2:21022", "L2:22100", "L3:22100", "L3:22102", "L2:02100"]
best = None
def nah(k, w=1): x = f(k); return [int(np.floor(x)) + e for e in range(-w, w + 2)]
for vt_, vm, vb in itertools.product(nah(ta), nah(m, 2), nah(b1)):
    e0 = (vt_ - f(ta)) ** 2 + (vm - f(m)) ** 2 + (vb - f(b1)) ** 2
    e2 = min(((sum((w - f(k)) ** 2 for w, k in zip(ws, (c1, c2, c3, c4))), ws) for ws in itertools.product(nah(c1), nah(c2), nah(c3), nah(c4, 5)) if 35 * vt_ + vm + 33 * ws[0] + 15 * ws[1] + 26 * ws[2] + 4 * ws[3] == 0), default=None)
    if e2 is None: continue
    e1 = min((((w1 - f(a1)) ** 2 + (w2 - f(A)) ** 2 + (-(15 * w1 + 26 * vt_ + 4 * vm + 33 * vb + 35 * w2) - f(z1)) ** 2), (w1, w2)) for w1 in nah(a1, 3) for w2 in nah(A, 2))
    e3 = min((((w1 - f(a3)) ** 2 + (w2 - f(B)) ** 2 + (-(33 * vt_ + 4 * vm + 26 * vb + 15 * w1 + 35 * w2) - f(z3)) ** 2), (w1, w2)) for w1 in nah(a3, 3) for w2 in nah(B, 2))
    e = e0 + e1[0] + e2[0] + e3[0]
    if best is None or e < best[0]: best = (e, dict(zip(keys, (e1[1][0], vt_, vm, vb, e3[1][0], *e2[1], e3[1][1], e1[1][1], -(15 * e1[1][0] + 26 * vt_ + 4 * vm + 33 * vb + 35 * e1[1][1]), -(33 * vt_ + 4 * vm + 26 * vb + 15 * e3[1][0] + 35 * e3[1][1])))))
print("Abstand", best[0] ** .5 / D, {k: (w, round(f(k), 2)) for k, w in best[1].items()}); json.dump({k: f"{w}/{D}" for k, w in best[1].items()}, open(aus, "w"))
