"""W-Term: +1 fuer Typen im selben Teil eines Clusters, -1 fuer verschiedene Teile desselben Clusters. Als Tabelle ueber (d, f, f')."""
import numpy as np
from cluster import lade, m, n3
T, O, K, name, KT = lade()
kl = {}
for k, v in enumerate(K):
    for i in v: kl[O[i]] = k
nm = {v: k for k, v in name.items()}; cl = {}
for c, t in enumerate(KT):
    for x in t: cl[nm[x]] = c
KL = np.full((8, n3), -1); CL = np.full((8, n3), -1)
for (g, f), k in kl.items(): KL[g, f] = k; CL[g, f] = cl[k]
OPT = np.unique([f for g, f in kl])                                  # optimale Folgen (relativ)
assert all((KL[g] >= 0).nonzero()[0].tolist() == OPT.tolist() for g in range(8)), "optimal haengt von der Luecke ab"
def W(d, fs, ft):
    a, b = KL[0, fs], KL[d % 8, ft]; ca, cb = CL[0, fs], CL[d % 8, ft]
    return np.where((ca >= 0) & (ca == cb), np.where(a == b, 1, -1), 0)
if __name__ == "__main__":
    import sys
    print("optimale Folgen", len(OPT), "Paare mit W != 0 je d:", [int((W(np.full(len(OPT) ** 2, d), np.repeat(OPT, len(OPT)), np.tile(OPT, len(OPT))) != 0).sum()) for d in range(8)])
    # Invarianz unter Drehung: W haengt nur von d ab
    rng = np.random.default_rng(0)
    for _ in range(20000):
        g, h = rng.integers(0, 8, 2); a, b = rng.choice(OPT, 2); x = (0 if CL[g, a] != CL[h, b] else (1 if KL[g, a] == KL[h, b] else -1)); assert x == W((h - g) % 8, a, b)
    for datei in sys.argv[1:]:
        z = np.load(datei, allow_pickle=True); x, k = z["x"], z["keys"]; d, fs, ft = (k // n3 ** 2).astype(int), (k // n3 % n3).astype(int), (k % n3).astype(int); w = W(d, fs, ft)
        print(datei, "lam", z["lam"], "Summe x", x.sum(), "<W,x>", float((w * x).sum() / x.sum()), "Masse W=1", float(x[w == 1].sum()), "W=-1", float(x[w == -1].sum()), "opt-opt", float(x[np.isin(fs, OPT) & np.isin(ft, OPT)].sum()))
