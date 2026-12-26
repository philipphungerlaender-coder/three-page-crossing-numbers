"""Kurze Liste fuer m = 8: alle Typen, die im Zertifikat (K8/Data.lean) zu einem der zwoelf optimalen Typen einer Klassen-Dreiergruppe Abstand 0 haben, dazu ihre Kosten.
Ausgabe: liste.npz (g Luecke, f Nummer der Seitenfunktion, C Kosten; die zwoelf optimalen Typen zuerst). Aufruf: python3 liste.py <Ordner BookCrossing/K8>"""
import numpy as np, sys, io, contextlib, os
sys.argv = [sys.argv[0]] + sys.argv[1:]
quelle = open(os.path.join(os.path.dirname(os.path.abspath(__file__)), "pruefe_genau.py"), encoding="utf-8").read()
exec(quelle[:quelle.index('short = read("Short.lean")')])                       # Zertifikat lesen, Funktion slack
exec(quelle[quelle.index("def cost(s, t):"):quelle.index("C = np.array([[cost")])
REPS = [(6183, 0), (1811, 0), (6185, 0), (3183, 3), (5370, 3), (997, 3), (5371, 3), (998, 3), (3185, 3), (2424, 6), (238, 6), (2425, 6)]   # (Nummer, Luecke)
T = [(g_, c_) for c_, g_ in REPS]; rows = np.array([c_ for c_, _ in REPS]); neu = set()
for h in range(8):
    d = slack(h, rows, np.arange(N3)); assert d.min() >= 0
    for i, j in zip(*np.nonzero(d == 0)): neu.add(((h + REPS[i][1]) % 8, int(j)))
assert set(T) <= neu; T += sorted(neu - set(T), key=lambda t: (t[0], F3[t[1]].tolist())); C = np.array([[cost(s, t) for t in T] for s in T]); print("Typen", len(T), "je Luecke", np.bincount([t[0] for t in T], minlength=8).tolist())
np.savez("liste.npz", g=np.array([t[0] for t in T]), f=np.array([t[1] for t in T]), C=C)
