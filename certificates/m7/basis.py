"""K_{7,n}, Fall 2: Typen, Kosten zeilenweise, Bilder der bekannten Loesung (Wert 1581/982), Vertraeglichkeit mit t."""
import itertools, sys, os, time
import numpy as np
m = 7; nf = 3 ** m; N = m * nf; F = np.array(list(itertools.product(range(3), repeat=m)), np.int8); pot = 3 ** np.arange(m - 1, -1, -1); gq = np.arange(N) // nf; FF = F[np.arange(N) % nf]
def nr(s): g, f = s.split(":"); return int(g) * nf + int(f, 3)
def nam(i): return f"{i // nf}:" + "".join(map(str, F[i % nf]))
def Kk(gg, h, i, j): return (i < j < gg) if i < gg else ((h <= i) != (gg <= j < i)) and i != j
KK = np.array([[[[Kk(a, b, i, j) for j in range(m)] for i in range(m)] for b in range(m)] for a in range(m)], np.float32)      # nur a <= b benutzen
ind = np.stack([(FF == p) for p in range(3)], 2).astype(np.float32)                                                              # N x m x 3
def kosten(I, J):
    """C[I, J] (Minimum beider Reihenfolgen in derselben Luecke)"""
    I, J = np.asarray(I), np.asarray(J); A = np.empty((len(I), len(J)), np.float32); gi, gj = gq[I], gq[J]
    for a in range(m):
        x = np.flatnonzero(gi == a)
        if not len(x): continue
        for b in range(m):
            y = np.flatnonzero(gj == b)
            if not len(y): continue
            X = ind[I[x]].reshape(len(x), -1); Y = ind[J[y]].reshape(len(y), -1); M = np.kron(KK[a, b] if a <= b else KK[b, a].T, np.eye(3, dtype=np.float32)); Z = X @ M @ Y.T
            if a == b: Z = np.minimum(Z, X @ np.kron(KK[a, a].T, np.eye(3, dtype=np.float32)) @ Y.T)
            A[np.ix_(x, y)] = Z
    return A
selbst = np.array([sum((ind[i, :, p] @ KK[gq[i], gq[i]] @ ind[i, :, p]) for p in range(3)) for i in range(N)]) if not os.path.exists("/tmp/selbst7.npy") else np.load("/tmp/selbst7.npy")
np.save("/tmp/selbst7.npy", selbst)
gruppe = []
for r in range(m):
    for sp in (0, 1):
        f, g = (FF[:, ::-1], (m - gq) % m) if sp else (FF, gq); f, g = np.roll(f, r, 1), (g + r) % m
        for pi in itertools.permutations(range(3)): gruppe.append(g * nf + np.array(pi)[f] @ pot)
klein = np.min(gruppe, 0)
LOES = {"2:2001112": 267, "2:2001122": 82, "3:0011222": 85, "3:0011220": 263, "6:1120021": 274, "6:0120021": 11}; LAM = 1581 / 982
wl = np.zeros(N, int)
for s, v in LOES.items(): wl[nr(s)] = v
def bilder(t):
    B = {}
    for g in gruppe:
        y = np.zeros(N, int); y[g] = wl
        if y[t]: B[tuple(np.flatnonzero(y))] = y
    return np.array(list(B.values()))
if __name__ == "__main__":
    for ts in ("0:0111220", "2:2001112", "6:1120021", "6:0120021"):
        t = nr(ts); c = kosten([t], range(N))[0]; T2 = np.flatnonzero(2 * c <= selbst + selbst[t]); B = bilder(t); print(ts, "Bahn", (klein == klein[t]).sum(), "C_tt", selbst[t], "vertraeglich", len(T2), "Bilder", len(B), "alle Traeger drin", all(np.isin(np.flatnonzero(b), T2).all() for b in B), "Gewichte von t", B[:, t].tolist())
    I = np.flatnonzero(wl); print(kosten(I, I)); r = kosten(range(N), I) @ wl[I] / 982 - LAM; print("kleinste reduzierte Kosten", np.sort(r)[:12].round(5), "Nullen", (np.abs(r) < 1e-6).sum(), [nam(i) for i in np.flatnonzero(np.abs(r) < 1e-6)])
