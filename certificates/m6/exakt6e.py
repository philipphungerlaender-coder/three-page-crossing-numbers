"""Schritt 5: Rest P - P_nett in T- und S-Merkmale zerlegen, auf den Einseiten-Typen der Optimalloesungen zu 0 eichen, runden, exakt pruefen."""
import os, sys
HIER = os.path.dirname(os.path.abspath(__file__)); CODE = os.path.join(HIER, ".."); sys.path[:0] = [HIER, CODE]
import sys; bg = int(sys.argv[1]) if len(sys.argv) > 1 else 10; sys.argv = sys.argv[:1]
exec(open("exakt6d.py").read().split("# T-Teil:")[0])
import pickle as pk
Prow = np.load("g4.npz")["P"]; Pv = np.zeros((N, N)); fert = np.zeros(N, bool)
for q in sy.G.values():
    for i, r in enumerate(sy.reps):
        if not fert[q[r]]: Pv[q[r], q] = Prow[i]; fert[q[r]] = True
Pv = (Pv + Pv.T) / 2; R_ = Pv - Pn
E = [np.zeros((N, 384)) for _ in range(3)]
for q in range(3): E[q][np.arange(N), Us[:, q]] = 1
pp = [np.array([int(g[t]) * 729 + int(np.dot([p[x] for x in Fm[t]], 3 ** np.arange(5, -1, -1))) for t in range(N)]) for p in perms]
RT = sum(R_[np.ix_(q, np.arange(N))] for q in pp) / 6; AT = sum(E); LT = np.linalg.pinv(AT, rcond=1e-9); Tg = LT @ RT @ LT.T
tau = pp[perms.index((1, 0, 2))]; RA = (R_ - R_[tau] - R_[:, tau] + R_[np.ix_(tau, tau)]) / 4; AS = E[0] - E[1]; LS = np.linalg.pinv(AS, rcond=1e-9); Sg = LS @ (2 * RA) @ LS.T
wT, VT = np.linalg.eigh((Tg + Tg.T) / 2); wS, VS = np.linalg.eigh((Sg + Sg.T) / 2); print("T: Eigenwerte", np.round(wT[:3], 5), np.round(wT[-34:], 4)); print("S:", np.round(wS[:3], 5), np.round(wS[-28:], 4))
opt1 = sorted({int(x) for y in A.opt for x in Us[y]}); print("Einseiten-Typen der Optimalloesungen", len(opt1))
def eichT(v):   # v + Summe_i beta_(g,i) ([i in S]) - Summe_i beta /3 je Luecke, sodass v auf opt1 verschwindet
    v = v.copy()
    for gg in range(6):
        o = [x for x in opt1 if x // 64 == gg]; M = np.array([[float((x >> i) & 1) - 1 / 3 for i in range(6)] for x in o]); be = np.linalg.lstsq(M, -v[o], rcond=None)[0]; rest = np.abs(M @ be + v[o]).max()
        assert rest < 3e-2, rest; idx = np.arange(gg * 64, gg * 64 + 64); v[idx] += np.array([[float((x >> i) & 1) - 1 / 3 for i in range(6)] for x in range(64)]) @ be; v[o] = 0
    return v
def eichS(v):
    v = v.copy()
    for gg in range(6):
        o = [x for x in opt1 if x // 64 == gg]; c = v[o].mean(); assert np.abs(v[o] - c).max() < 3e-2; v[gg * 64: gg * 64 + 64] -= c; v[o] = 0
    return v
gr = 1e-3
FT = [eichT(VT[:, i] * wT[i] ** .5) for i in range(384) if wT[i] > 0.1]; FS = [eichS(VS[:, i] * wS[i] ** .5) for i in range(384) if wS[i] > 0.12]; print("Merkmale Rest: T", len(FT), "S", len(FS), "groesste Eintraege", max(np.abs(f).max() for f in FT), max(np.abs(f).max() for f in FS))
FTi = [np.rint(f * 2 ** bg).astype(np.int64) for f in FT]; FSi = [np.rint(f * 2 ** bg).astype(np.int64) for f in FS]
pk.dump((FTi, FSi, bg), open("exakt6e.pkl", "wb"))
C = sy.Cvoll.astype(float); 
def Tf(v): return sum(v[Us[:, q]] for q in range(3)).astype(float)
def Sf(v): f = [v[Us[:, q]].astype(float) for q in range(3)]; return [f[0] - f[1], f[0] - f[2], f[1] - f[2]]
X = np.stack([Tf(v) for v in FTi]); Pr = X.T @ X / 4 ** bg; Y = np.stack([y for v in FSi for y in Sf(v)]); Pr += Y.T @ Y / 4 ** bg / 3
Nn = C - 1 - Pn - Pr; null = np.zeros((N, N), bool)
for a in A.opt: null[a] = np.abs(Nn[a]) < 1e-9; null[:, a] = null[a]
print("kleinstes N", Nn.min(), "ohne exakte Nullen", Nn[~null].min(), "exakte Nullen", int(null.sum()), "| Zeilen der Optimaltypen", Nn[A.opt].min()); np.savez("exakt6e_N.npz", mn=Nn.min())
