from geo8 import *
T = tripel(); O = sorted({t for x in T for t in x}); pos = {t: i for i, t in enumerate(O)}; n = len(O)
# Merkmale: T-Teil Summe ueber Seiten, S-Teil Differenzen (zwei Koordinaten: Seite0-Seite1, Seite0+Seite1-2 Seite2)
FT = np.zeros((n, 8 * 256)); F1 = np.zeros((n, 8 * 256)); F2 = np.zeros((n, 8 * 256))
for i, (g, f) in enumerate(O):
    for p, (a, b) in enumerate(((1, 1), (-1, 1), (0, -2))): k = g * 256 + MSK[f, p]; FT[i, k] += 1; F1[i, k] += a; F2[i, k] += b
A = np.zeros((len(T), n))
for j, x in enumerate(T):
    for t in x: A[j, pos[t]] = 1
def rk(M): return np.linalg.matrix_rank(M)
def quot(F):
    R = A @ F; u, s, vt = np.linalg.svd(R, full_matrices=False); r = (s > 1e-9 * s[0]).sum(); V = vt[:r]; G = F - (F @ V.T) @ V; return G, r
for name, F in (("T", FT), ("S", np.hstack([F1 / np.sqrt(2), F2 / np.sqrt(6)]))):
    pass
GT, rT = quot(FT); GS1, r1 = quot(F1); GS2, r2 = quot(F2)
print("Rang F_T", rk(FT), "Bedingungen", rT, "Quotient", rk(GT)); print("Rang F_1", rk(F1), r1, rk(GS1), "F_2", rk(F2), r2, rk(GS2))
# S-Teil als Ganzes (Standarddarstellung): Bedingung ist Summe je Koordinate
G = np.hstack([GT, GS1 / np.sqrt(2), GS2 / np.sqrt(6)]); G = np.round(G, 9); D = np.round(G @ G.T, 8); kl = {}
for i in range(n): kl.setdefault(tuple(D[i]), []).append(i)
print("Klassen", len(kl), sorted(set(len(v) for v in kl.values())))
K = sorted(kl.values()); 
import pickle; pickle.dump((T, O, K), open("klassen.pkl", "wb"))
for v in K:
    if O[v[0]][0] == 0: print([fo(O[i][1]) for i in v])
