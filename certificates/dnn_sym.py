"""DNN-Relaxation des Typenprogramms mit Symmetriereduktion (Diedergruppe der A-Knoten x Seitenpermutationen).

Invariante Matrizen werden nur in den Zeilen je eines Vertreters pro Typenbahn gespeichert.
Der PSD-Kegel zerfaellt in einen Block je irreduzibler Darstellung (Groesse = Vielfachheit).
"""
import itertools, sys, time
import numpy as np
from typen import kostenmatrix

def irreps_dieder(m):
    """Matrizen fuer Rotation^r (r=0..m-1) und Rotation^r*Spiegelung."""
    out = []
    def eins(rho_r, rho_s):
        return {(r, s): np.array([[(rho_r ** r) * (rho_s ** s)]], float) for r in range(m) for s in (0, 1)}
    out.append(eins(1, 1)); out.append(eins(1, -1))
    if m % 2 == 0:
        out.append(eins(-1, 1)); out.append(eins(-1, -1))
    for j in range(1, (m - 1) // 2 + 1):
        D = {}
        S = np.array([[1.0, 0], [0, -1.0]])
        for r in range(m):
            t = 2 * np.pi * j * r / m
            R = np.array([[np.cos(t), -np.sin(t)], [np.sin(t), np.cos(t)]])
            D[(r, 0)] = R; D[(r, 1)] = R @ S
        out.append(D)
    return out

def irreps_sk(k):
    perms = list(itertools.permutations(range(k)))
    def sgn(p):
        s = 1
        for i in range(k):
            for j in range(i):
                if p[j] > p[i]: s = -s
        return s
    if k == 2:
        return perms, [{p: np.eye(1) for p in perms}, {p: np.array([[float(sgn(p))]]) for p in perms}]
    if k == 3:
        B = np.array([[1, -1, 0], [1, 1, -2]], float); B /= np.linalg.norm(B, axis=1)[:, None]
        std = {}
        for p in perms:
            M = np.zeros((k, k))
            for i in range(k): M[p[i], i] = 1
            std[p] = B @ M @ B.T
        return perms, [{p: np.eye(1) for p in perms}, {p: np.array([[float(sgn(p))]]) for p in perms}, std]
    raise ValueError("k nur 2 oder 3")

class Sym:
    def __init__(self, m, k):
        self.m, self.k = m, k
        F, C, C0 = kostenmatrix(m, k)
        self.F, self.Cvoll = F, C
        nf = len(F); N = m * nf; self.N = N
        wert = k ** np.arange(m - 1, -1, -1)
        perms, irS = irreps_sk(k)
        irD = irreps_dieder(m)
        G = {}
        T = np.arange(N); g = T // nf; f = F[T % nf].astype(int)
        for r in range(m):
            for s in (0, 1):
                # Abbildung a -> phi(a): erst Spiegelung a -> -a (falls s), dann Rotation um r
                phi = [((-a if s else a) + r) % m for a in range(m)]
                g2 = ((1 - g if s else g) + r) % m
                f2 = np.zeros_like(f); f2[:, phi] = f
                for p in perms:
                    f3 = np.array(p)[f2]
                    G[(r, s, p)] = g2 * nf + f3 @ wert
        self.G = G
        for key in list(G)[:: max(1, len(G) // 12)]:
            q = G[key]; assert (C[np.ix_(q, q)] == C).all(), "C nicht invariant"
        alle = np.array(list(G.values()))
        klein = alle.min(axis=0)
        reps = np.unique(klein); self.reps = reps
        self.gewicht = np.array([(klein == r).sum() for r in reps], float)
        # Paarbahnen in den Vertreterzeilen (Stabilisator) fuer exakte Invarianz
        self.C = C[reps].astype(float)
        self.basen = []
        gross = len(G)
        rng = np.random.default_rng(0)
        for D in irD:
            for Sg in irS:
                d1 = D[(0, 0)].shape[0]; d2 = next(iter(Sg.values())).shape[0]; d = d1 * d2
                rho = {key: np.kron(D[(key[0], key[1])], Sg[key[2]]) for key in G}
                def proj(i, V):
                    W = np.zeros_like(V)
                    for key, q in G.items():
                        c = rho[key][i, 0]
                        if abs(c) > 1e-14:
                            W[q] += c * V          # (P_g V)[g(t)] = V[t]
                    return W * d / gross
                # Vielfachheit = Spur von P_11
                chi = sum(rho[key][0, 0] * (q == T).sum() for key, q in G.items()) * d / gross
                mult = int(round(chi))
                if mult == 0: continue
                V = proj(0, rng.standard_normal((N, mult + 5)))
                Q, R = np.linalg.qr(V); 
                U, s_, _ = np.linalg.svd(V, full_matrices=False)
                B1 = U[:, :mult]
                assert s_[mult - 1] > 1e-8 and (len(s_) == mult or s_[mult] < 1e-8 * s_[0] + 1e-9), (mult, s_[-7:])
                B = [B1] + [proj(i, B1) for i in range(1, d)]
                self.basen.append((d, B, [b[reps] for b in B]))
        self.blockgroessen = [(d, B[0].shape[1]) for d, B, _ in self.basen]
    def summe(self, X): return float((self.gewicht[:, None] * X).sum())
    def skalar(self, X, Y): return float((self.gewicht[:, None] * X * Y).sum())
    def bloecke(self, X):
        out = []
        for d, B, Br in self.basen:
            M = 0
            for b, br in zip(B, Br):
                M = M + (br * self.gewicht[:, None]).T @ (X @ b)
            M = M / d
            out.append((M + M.T) / 2)
        return out
    def aus_bloecken(self, Y):
        X = np.zeros((len(self.reps), self.N))
        for (d, B, Br), M in zip(self.basen, Y):
            for b, br in zip(B, Br):
                X += br @ M @ b.T
        return X
    def psd_teil(self, X):
        Y = []
        for M in self.bloecke(X):
            w, V = np.linalg.eigh(M); p = w > 0
            Y.append((V[:, p] * w[p]) @ V[:, p].T)
        return self.aus_bloecken(Y)
    def min_eig(self, X): return min(np.linalg.eigvalsh(M)[0] for M in self.bloecke(X))

def admm(sy, sek=120, sig=None, tau=1.6, ausgabe=100, still=False, start=None):
    C, N = sy.C, sy.N
    X = np.zeros_like(C); Z = np.zeros_like(C); S = np.zeros_like(C)
    if start: X, Z, S = [a.copy() for a in start]
    sig = sig or 25.0 / N**2
    nC = np.sqrt(sy.skalar(C, C)); t0 = time.time(); it = 0
    best = (-1e9, None, None)
    while True:
        it += 1
        y = ((1 - sy.summe(X)) / sig + sy.summe(C - Z - S)) / N**2
        S = np.maximum(0, C - y - Z - X / sig)
        Z = sy.psd_teil(C - y - S - X / sig)
        R = y + Z + S - C
        X = X + tau * sig * R
        if it % ausgabe == 0 or time.time() - t0 > sek:
            dr = np.sqrt(sy.skalar(R, R)) / (1 + nC)
            neg = np.minimum(X, 0)
            pr = (np.sqrt(sy.skalar(neg, neg)) + abs(sy.summe(X) - 1) ) / (1 + np.sqrt(sy.skalar(X, X)))
            eps = max(0.0, -sy.min_eig(C - y - S))
            if y - eps > best[0]: best = (y - eps, y, S.copy())
            if not still: print(f"it {it} primal {sy.skalar(C,X):.7f} dual {y:.7f} sicher {y-eps:.7f} pr {pr:.1e} dr {dr:.1e} sig {sig:.1e} {time.time()-t0:.0f}s", flush=True)
            if time.time() - t0 > sek or max(pr, dr) < 1e-9: break
            if pr > 3 * dr: sig /= 1.3
            elif dr > 3 * pr: sig *= 1.3
    return best, (X, Z, S)

if __name__ == "__main__":
    m, k, sek = int(sys.argv[1]), int(sys.argv[2]), float(sys.argv[3])
    t = time.time(); sy = Sym(m, k)
    print("Typen", sy.N, "Bahnen", len(sy.reps), "Bloecke (Grad, Groesse)", sy.blockgroessen, "Summe d*Groesse", sum(d * b for d, b in sy.blockgroessen), round(time.time() - t, 1), "s", flush=True)
    best, st = admm(sy, sek=sek)
    print("beste sichere untere Schranke q >=", best[0], " nu/n^2 >=", best[0] / 2)
    np.savez_compressed(f"dnnsym_{m}_{k}.npz", y=best[1], S=best[2], X=st[0], Z=st[1], reps=sy.reps)
