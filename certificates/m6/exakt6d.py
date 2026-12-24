"""Schritt 4: netter Teil exakt (T: 4 Quadrate, S: 8 Quadrate), Rest numerisch -> gerundete Einseiten-Merkmale, exakte Pruefung N >= 0 fuer alle Paare."""
import os, sys
HIER = os.path.dirname(os.path.abspath(__file__)); CODE = os.path.join(HIER, ".."); sys.path[:0] = [HIER, CODE]
from gramtest import *
from fractions import Fraction as Fr
import pickle as pk
import scipy.linalg as sl
bg = int(sys.argv[1]) if len(sys.argv) > 1 else 10
w, b = pk.load(open("exakt6c_w.pkl", "rb")); W = np.array([float(x) for x in w]).reshape(3, 384); Wi = np.array([int(x * 2 ** (b + 1)) for x in w], np.int64).reshape(3, 384); s2 = 2 ** (b + 1)
g = np.arange(N) // 729; Fm = F[np.arange(N) % 729].astype(int); Us = np.stack([g * 64 + ((Fm == p) << np.arange(6)).sum(1) for p in range(3)], 1)      # Einseiten-Typ je Seite
u = np.arange(384); h, T = u // 64, u % 64; rot = [None] * 6; rot[0] = u.copy(); eins = ((h + 1) % 6) * 64 + (((T << 1) & 63) | (T >> 5))
for r in range(1, 6): rot[r] = eins[rot[r - 1]]             # rot[r][u] = rho^r u
zurueck = [np.argsort(q) for q in rot]                      # rho^-r u
z = np.load("gnett.npz"); Gm, kk = z["G"], [tuple(k) for k in z["kl"]]
import itertools
perms = list(itertools.permutations(range(3))); ind = {}
for (r, sp_, p), q in sy.G.items():
    if sp_ == 0: ind[(r, p)] = kk.index(kl[q[X0]])
# exakte Pseudoinverse
Gp = np.linalg.pinv(Gm, rcond=1e-9); Gq = [[Fr(x).limit_denominator(1000) for x in row] for row in Gp]; Gf = [[Fr(x) for x in row] for row in Gm]
def mm(A_, B_): return [[sum(a * c for a, c in zip(r, s) if a and c) for s in zip(*B_)] for r in A_]
assert mm(mm(Gf, Gq), Gf) == Gf and mm(mm(Gq, Gf), Gq) == Gq; print("G+ exakt, Nenner", sorted({x.denominator for r in Gq for x in r}))
wt = lambda r, p: np.stack([W[p.index(q)][zurueck[r]] for q in range(3)])    # w^{(r,p)}_q (q = Seite): Seite q traegt w_{p^-1(q)}
psi_k = np.zeros((36, N))
for (r, p), k in ind.items(): t = wt(r, p); psi_k[k] = sum(t[q][Us[:, q]] for q in range(3))
i0 = pos[X0]; P = np.load("g4.npz")["P"]; print("psi der x0-Klasse gegen P-Zeile", np.abs(psi_k[ind[(0, (0, 1, 2))]] - P[i0]).max())
Pn = psi_k.T @ Gp @ psi_k                                    # netter Teil auf 4374 Typen
# T-Teil: (1/9) Summe_r Omega_r Omega_r
om = W.sum(0); Om = np.stack([sum(om[zurueck[r]][Us[:, q]] for q in range(3)) for r in range(6)]); print("Summe gleicher Paritaet", np.abs(Om[0] + Om[2] + Om[4]).max(), np.abs(Om[1] + Om[3] + Om[5]).max())
# S-Teil: Matrix m (18 x 18) exakt
m = [[Fr(0)] * 18 for _ in range(18)]
for (r, p), k in ind.items():
    for (r2, p2), l in ind.items():
        c = Gq[k][l]
        if c:
            i = p.index(0); m[3 * r + i][3 * r2 + p2.index(0)] += c; m[3 * r + i][3 * r2 + p2.index(1)] -= c
mf = np.array([[float(x) for x in row] for row in m]); print("m symmetrisch", np.abs(mf - mf.T).max(), "Eigenwerte", np.round(np.linalg.eigvalsh(mf), 4)[-10:], "Zeilensummen", np.abs(mf.reshape(6, 3, 18).sum(1)).max())
A_ = [row[:] for row in m]; L_ = []                         # exakte Zerlegung in Quadrate
while True:
    d = max(range(18), key=lambda i: A_[i][i])
    if A_[d][d] == 0: break
    assert A_[d][d] > 0; v = [x for x in A_[d]]; c = 1 / A_[d][d]; L_.append((c, v)); A_ = [[A_[i][j] - c * v[i] * v[j] for j in range(18)] for i in range(18)]
assert all(x == 0 for row in A_ for x in row); print("S-Teil: ", len(L_), "Quadrate, Nenner", [(str(c), max(x.denominator for x in v)) for c, v in L_])
base = np.stack([W[i][zurueck[r]] for r in range(6) for i in range(3)])
E = [np.zeros((N, 384)) for _ in range(3)]
for q in range(3): E[q][np.arange(N), Us[:, q]] = 1
def Sform(phi): # (1/3) Summe_{p<q} (phi_p - phi_q)(phi_p - phi_q)
    f = [phi[Us[:, q]] for q in range(3)]; return sum(np.outer(f[a] - f[b_], f[a] - f[b_]) for a, b_ in ((0, 1), (0, 2), (1, 2))) / 3
Pn2 = sum(np.outer(o, o) for o in Om) / 9 + sum(float(c) * Sform(np.array([float(x) for x in v]) @ base) for c, v in L_); print("netter Teil: Zerlegung stimmt bis auf", np.abs(Pn2 - Pn).max())
np.savez("exakt6d_nett.npz", Pn=Pn); pk.dump((L_, Gq, ind), open("exakt6d.pkl", "wb"))
