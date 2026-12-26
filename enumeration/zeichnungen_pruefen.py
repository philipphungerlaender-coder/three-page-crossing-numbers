"""Zaehlt die Kreuzungen gespeicherter Buchzeichnungen nach der Definition nach (keine Abhaengigkeit vom uebrigen Code).
Zwei Kanten kreuzen sich genau dann, wenn sie auf derselben Seite liegen, vier verschiedene Endpunkte haben und diese auf dem Spine abwechseln."""
import json, sys
from itertools import combinations
def kreuzungen(spine, seiten):
    a = [i for i, x in enumerate(spine) if x == "A"]; b = [i for i, x in enumerate(spine) if x == "B"]
    E = [(min(p, q), max(p, q), s[j]) for q, s in zip(b, seiten) for j, p in enumerate(a)]
    assert len(b) == len(seiten) and all(len(s) == len(a) for s in seiten)
    return sum(1 for (p, q, s), (u, v, t) in combinations(E, 2) if s == t and len({p, q, u, v}) == 4 and (p < u < q) != (p < v < q)), len(a), len(b)
for datei in sys.argv[1:]:
    gut = schlecht = 0
    for z in map(json.loads, open(datei)):
        c, m, n = kreuzungen(z["spine"], z["seiten"])
        ok = (c, m, n) == (z["kreuzungen"], z["m"], z["n"]) and all(int(x) < z["k"] for s in z["seiten"] for x in s)
        gut += ok; schlecht += not ok
        if not ok: print("ABWEICHUNG", datei, z["n"], c, z["kreuzungen"])
    print(datei, "| richtig:", gut, "| falsch:", schlecht)
