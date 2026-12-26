"""Dominierte Typen streichen: u ersetzt t, wenn C(u, s) <= C(t, s) fuer alle uebrigen s, C(u, u) <= C(t, t) und C(u, u) <= C(t, u). Ausgabe: gefaltet.npz (ids, phi, C), produkte.json"""
import numpy as np, json
C = np.load("liste.npz")["C"].astype(int); n = len(C); A = list(range(n)); phi = np.arange(n); weiter = True
while weiter:
    weiter = False
    for t in list(A):
        U = np.array([s for s in A if s != t]); best = None
        for u in U:
            if (C[u, U] <= C[t, U]).all() and C[u, u] <= C[t, t] and C[u, u] <= C[t, u]:
                q = C[u, U].sum() + C[u, u]
                if best is None or q < best[0]: best = (q, u)
        if best is not None: phi[phi == t] = best[1]; A.remove(t); weiter = True
assert (C[np.ix_(phi, phi)] <= C).all(); ids = np.array(A); D = C[np.ix_(ids, ids)]; N = len(ids); print("Typen", n, "->", N)
# gute Tripel: Spaltensumme >= 7 mit jedem Typ; drei Produkte X x Y x Z
gut = lambda a, b, c: (D[a] + D[b] + D[c] >= 7).all()
g, f = np.load("liste.npz")["g"][ids], np.load("liste.npz")["f"][ids]; nr = {(int(a), int(b)): i for i, (a, b) in enumerate(zip(g, f))}
def erweitere(S):
    S = [list(s) for s in S]; weiter = True
    while weiter:
        weiter = False
        for t in range(N):
            for i in range(3):
                if any(t in s for s in S): break
                o = [S[j] for j in range(3) if j != i]
                if all(gut(t, b, c) for b in o[0] for c in o[1]): S[i].append(t); weiter = True
    return [sorted(s) for s in S]
opt = [i for i in range(N) if D[i, i] == 7]; tr = [(a, b, c) for a in opt for b in opt for c in opt if a < b < c and D[a, b] == D[a, c] == D[b, c] == 0]; PR = [erweitere([[0], [int(np.where(ids == phi[3])[0][0])], [int(np.where(ids == phi[10])[0][0])]])]
rest = [t for t in tr if not set(t) & set(sum(PR[0], []))]
while rest:
    a, b, c = sorted(rest[0], key=lambda t: g[t]); w = [x for x in (a, b, c) if g[x] == 3][0]; x, z = [y for y in (a, b, c) if y != w]; PR.append([[x], sorted(t for t in range(N) if t not in (x, z) and gut(x, t, z)), [z]]); rest = [t for t in rest if not set(t) & set(sum(PR[-1], []))]
print("Produkte", [[len(s) for s in p] for p in PR]); np.savez("gefaltet.npz", ids=ids, phi=phi, C=D); json.dump(PR, open("produkte.json", "w"), default=int)
