import sys

import wterm, re
pot = [3**i for i in range(8)]
unc = lambda c: [(c // pot[i]) % 3 for i in range(8)]
cod = lambda f: sum(x*p for x, p in zip(f, pot))
swA = {0:1,1:0,2:2}; swB = {0:0,1:2,2:1}
words = [[], [1], [0], [1,0], [0,1], [1,0,1]]
def act(w, x):
    for b in w: x = swA[x] if b else swB[x]
    return x
base = [[6183,1811,6185],[3183,5370,997,5371,998,3185],[2424,238,2425]]
E = []
for c in wterm.OPT.tolist():
    t = [(k, p) for k, w in enumerate(words) for p in range(3) if cod([act(w, x) for x in unc(c)]) in base[p]]
    assert len(t) == 1, (c, t)
    E.append((c, 3*t[0][1], t[0][0], t[0][1]))
if __name__ == "__main__":
    print(len(E)); print(E[:10])
    print("abgeschlossen", all(cod([s[x] for x in unc(c)]) in wterm.OPT for c in wterm.OPT for s in (swA, swB)))
