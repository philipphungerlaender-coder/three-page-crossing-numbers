"""Counts the crossings of the drawings in zeichnungen_rest.txt from the definition and compares them with U(m, n) - g(m, n) from Theorem 2 of the paper.
For m = 1 (mod 3) and m >= 10 the two numbers are equal. The other drawings (K_{7,7}, m = 11 and m = 14) have fewer crossings, so for these pairs the condition m, n >= N in Theorem 2(b) is necessary."""
import itertools, os, sys
H = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, os.path.join(H, "search"))
from gain import U, gain
def crossings(tokens):
    edges = []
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
    k = crossings(t); value = U(m, n) - gain(m, n); ok &= k == c and (k == value if m % 3 == 1 and m > 7 else k < value)
    print(f'K_{{{m},{n}}}: {k} crossings, U = {U(m, n)}, U - g = {value}')
print('all drawings confirmed' if ok else 'ERROR')
sys.exit(not ok)
