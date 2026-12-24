import os, sys
HIER = os.path.dirname(os.path.abspath(__file__)); CODE = os.path.join(HIER, ".."); sys.path[:0] = [HIER, CODE]
from gramtest import *
g = [("0|002211", 0.5), ("2|212100", -0.5), ("4|110022", 0), ("0|012201", 0), ("2|202011", 0), ("4|001122", 0), ("0|021102", 1), ("2|101022", -0.5)] + [(s, 0) for s in ("1|010221", "3|021210", "5|211002", "1|011220", "3|120201", "1|020112", "3|011220", "5|122001", "1|121002", "3|100221")] + [("0|001122", 2), ("2|112200", -1)]
kk = sorted({kl[y] for y in A.opt}); Gm = np.full((36, 36), np.nan)
for ys, w in g:
    y = code(ys)
    for q in Gr:
        a, b = kk.index(kl[q[X0]]), kk.index(kl[q[y]]); assert np.isnan(Gm[a, b]) or Gm[a, b] == w, (ys, Gm[a, b], w); Gm[a, b] = Gm[b, a] = w
print("unbestimmt", int(np.isnan(Gm).sum())); w, V = np.linalg.eigh(Gm); print("Eigenwerte", np.round(w, 6))
np.savez("gnett.npz", G=Gm, kl=np.array(kk))
nm = lambda x: f"{x//729}|" + "".join(map(str, F[x % 729])); e = [i for i in range(36) if kk[i][0] // 729 % 2 == 0]; print([nm(kk[i][0]) for i in e]); print(Gm[np.ix_(e, e)][:6])
