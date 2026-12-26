import pickle
from geo8 import *
T, O, K = pickle.load(open("klassen.pkl", "rb")); pos = {t: i for i, t in enumerate(O)}; kl = {}
for k, v in enumerate(K):
    for i in v: kl[i] = k
# Namen: Klasse = (g, Art, Permutation) mit Grundmuster A: x211100y, A': x221110y, B: x221100y
grund = {"A": "211100", "a": "221110", "B": "221100"}; name = {}
for k, v in enumerate(K):
    g, f = O[v[0]]; mid = fo(f)[1:7]
    for a, q in grund.items():
        for p in itertools.permutations("012"):
            if "".join(p[int(c)] for c in q) == mid: name[k] = (g, a, "".join(p))
print(len(name), len(set(name.values())))
KT = {}
for x in T: KT.setdefault(tuple(sorted(name[kl[pos[t]]] for t in x)), 0); KT[tuple(sorted(name[kl[pos[t]]] for t in x))] += 1
print("Klassentripel", len(KT)); 
rep = {}
for x, c in KT.items():
    b = None
    for r in range(8):
        for p in itertools.permutations("012"):
            y = tuple(sorted(((g + r) % 8, a, "".join(p[int(q)] for q in pi)) for g, a, pi in x)); b = y if b is None else min(b, y)
    rep.setdefault(b, []).append(c)
for b, c in sorted(rep.items()): print(b, len(c), set(c))
pickle.dump((name, KT), open("namen.pkl", "wb"))
