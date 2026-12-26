"""Counts the crossings of the drawings in zeichnungen_rest.txt from the definition and compares them with U(m, n) and, for m = 1 (mod 3), with the least value of formula (4) of the paper."""
import itertools, os, sys
H = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, os.path.join(H, "search"))
from five import least
def crossings(tokens):
    ia, edges = 0, []
    for t in tokens: ia += t == 'a'
    pa = [i for i, t in enumerate(tokens) if t == 'a']
    for i, t in enumerate(tokens):
        if t != 'a': edges += [(min(i, p), max(i, p), int(c)) for p, c in zip(pa, t[1:])]
    c = 0
    for (x, y, k), (u, v, l) in itertools.combinations(edges, 2):
        if k == l and (x < u < y < v or u < x < v < y): c += 1
    return c
ok = True
for line in open(os.path.join(H, 'zeichnungen_rest.txt')):
    if line.startswith('#'): continue
    head, t = line.split('|'); m, n, c = map(int, head.split()); t = t.split()
    assert t.count('a') == m and len(t) == m + n and all(x == 'a' or (x[0] == 'b' and len(x) == m + 1 and set(x[1:]) <= set('012')) for x in t)
    k = crossings(t); U = (m - 1) * (m - 2) // 6 * ((n - 1) * (n - 2) // 6); ok &= k == c and k < U
    f = least(m, n)[0]; ok &= m % 3 == 2 or k - U < f
    print(f'K_{{{m},{n}}}: {k} crossings, U = {U}, difference {k - U}' + ('' if m % 3 == 2 else f', formula (4) gives {f}'))
print('all drawings confirmed' if ok else 'ERROR')
