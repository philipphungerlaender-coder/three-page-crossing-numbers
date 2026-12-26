import sys
def h(al, N0, N1, X0, m=9, andere=0.0):
    """Gram-Vorgabe fuer m = 3k: T-Teil al, S-Teil N0 (Moden unabhaengig von i), N1, X0 (Transpositionen); Abstaende, die kein Vielfaches von k sind, erhalten den Wert andere"""
    o = {}; k = m // 3
    id_, c1, c2 = (0, 1, 2), (1, 2, 0), (2, 0, 1); tr = {(2, 1, 0): 1.0, (0, 2, 1): -0.5, (1, 0, 2): -0.5}
    o[0, id_] = al + N0 + N1; o[0, c1] = o[0, c2] = al - (N0 + N1) / 2
    o[k, id_] = -al / 2 + N0 - N1 / 2; o[k, c1] = -al / 2 - (N0 + N1) / 2; o[k, c2] = -al / 2 - N0 / 2 + N1
    for p, w in tr.items(): o[0, p] = al + w * X0; o[k, p] = -al / 2 + w * X0
    for d in range(1, m // 2 + 1):
        if d % k:
            for p in [id_, c1, c2] + list(tr): o[d, p] = andere
    return o
if __name__ == "__main__": print(h(*[float(x) for x in sys.argv[1:5]], m=int(sys.argv[5]) if len(sys.argv) > 5 else 9))
