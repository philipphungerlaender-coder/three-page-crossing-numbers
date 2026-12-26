"""Cluster der optimalen Tripel fuer m = 8: Struktur pruefen, Matrix W (gleicher Teil +1, verschiedene Teile desselben Clusters -1) in relativen Koordinaten."""
import sys, os, itertools, pickle

import numpy as np
m = 8; n3 = 3 ** m; dig = (np.arange(n3)[:, None] // 3 ** np.arange(m)) % 3; pot = 3 ** np.arange(m)
def lade():
    """liefert dict typ -> (cluster, teil); typ = (Luecke, relative Folge als Zahl)"""
    d = os.path.dirname(os.path.abspath(__file__)); T, O, K = pickle.load(open(os.path.join(d, "klassen.pkl"), "rb")); name, KT = pickle.load(open(os.path.join(d, "namen.pkl"), "rb"))
    return T, O, K, name, KT
if __name__ == "__main__":
    T, O, K, name, KT = lade()
    print(len(T), len(O), len(K), [len(k) for k in K][:20], O[:3], list(T)[:2] if not isinstance(T, dict) else None)
    print(len(KT), list(KT.items())[:4])
    from collections import Counter
    print(Counter(len(k) for k in K)); print("jede Klasse in wie vielen Tripeln", Counter(Counter(x for t in KT for x in t).values())); print("Tripel je Klassentripel", Counter(KT.values()))
