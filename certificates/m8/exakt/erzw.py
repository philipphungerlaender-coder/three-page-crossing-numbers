"""Alle erzwungenen Paare (t0, s) mit t0 aus den Klassen A, A', B (Luecke 0, Grundfaerbung), s beliebig. Ausgabe erzw.pkl"""
import pickle
from geo8 import *
T, O, K = pickle.load(open("klassen.pkl", "rb")); name, KT = pickle.load(open("namen.pkl", "rb")); inv = {v: k for k, v in name.items()}; pos = {t: i for i, t in enumerate(O)}
keys = np.load("abschluss8.npz")["keys"]; d = (keys // N3 ** 2).astype(int); f = (keys // N3 % N3).astype(int); h = (keys % N3).astype(int); print("Schluessel", len(keys))
grund = {a: [O[i][1] for i in K[inv[(0, a, "012")]]] for a in "AaB"}; gset = {f_: a for a, L in grund.items() for f_ in L}; print({a: [fo(x) for x in L] for a, L in grund.items()})
aus = {}                                                     # (Klasse, h, f) -> Menge der Kreuzungszahlen
def dazu(t0, s):
    """t0 hat Luecke 0"""
    if t0[1] in gset: aus.setdefault((gset[t0[1]], s[0], s[1]), {}).setdefault(co(t0, s), set()).add(t0[1])
for d_, f_, h_ in zip(d.tolist(), f.tolist(), h.tolist()):
    for a, b in (((0, f_), (d_, h_)), ((1, int(REVF[f_])), ((1 - d_) % 8, int(REVF[h_])))):
        for x, y in ((a, b), (b, a)):
            for p in PERM:
                fx = int(perm(p, x[1]))
                if fx in gset: dazu((0, fx), ((y[0] - x[0]) % 8, int(perm(p, y[1]))))
mehr = [k for k, v in aus.items() if len(v) > 1]; print("Zeilen", len(aus), "mit verschiedenen C:", len(mehr))
opt = set(O); print("davon s optimal", sum((k[1], k[2]) in opt for k in aus)); print({a: sum(k[0] == a for k in aus) for a in "AaB"})
pickle.dump({k: next(iter(v)) for k, v in aus.items()}, open("erzw.pkl", "wb"))
# Mitglieder derselben Klasse: ist die Kostengleichheit immer mit dem kleinsten C?
c = 0
for (a, g, f_), v in aus.items():
    m = min(co((0, x), (g, f_)) for x in grund[a]); c += (m != next(iter(v)))
print("nicht kleinstes C in der Klasse:", c)
