import os, sys
HIER = os.path.dirname(os.path.abspath(__file__)); CODE = os.path.join(HIER, ".."); sys.path[:0] = [HIER, CODE]
from gramtest import *
import pickle
g = [("0|002211", 0.5), ("2|212100", -0.5), ("4|110022", 0), ("0|012201", 0), ("2|202011", 0), ("4|001122", 0), ("0|021102", 1), ("2|101022", -0.5)] + [(s, 0) for s in ("1|010221", "3|021210", "5|211002", "1|011220", "3|120201", "1|020112", "3|011220", "5|122001", "1|121002", "3|100221")]
rand, mu, sek = float(sys.argv[1]), float(sys.argv[2]), float(sys.argv[3])
P, L, Y, res = lauf(g, sek=sek, rand=rand, mu=mu, delta=1e-5 if mu == 0 else 0.0, takt=500); np.savez(f"g3_{sys.argv[1]}_{sys.argv[2]}.npz", P=P, L=L)
print("Raenge je Block", [(d, int((np.linalg.eigvalsh(M) > 1e-4).sum())) for (d, _, _), M in zip(sy.basen, Y)])
