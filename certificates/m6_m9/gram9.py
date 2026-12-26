from exakt_ad import *
import sys
datei = sys.argv[1]; z = np.load(datei, allow_pickle=True); m = int(z["m"]); s = ExAd(m, laut=False); s.K = [np.array(a, float) for a in z["K"]]; s.W = [s.funk(b, k) for b, k in enumerate(s.K)]; s.setz(); Z = [np.array(a, float) for a in z["Z"]]; K1, K2 = s.k12(Z); r = s.r; print("t", z["t"], "D", s.D)
pot = 3 ** np.arange(m); k = m // 3; I = np.repeat([2, 1, 0], k); perms = list(itertools.permutations(range(3)))
def fz(f): return int(np.array(f) @ pot)
def II(f): f = np.array(f).copy(); f[0], f[-1] = f[-1], f[0]; return f
nk = set(s.nk.tolist())
print("H(d, pi) = P(e_{0,id}, e_{d,pi}); * = erzwungen")
for d in range(s.nd):
    for p in perms:
        a, b = fz(I), fz(np.array(p)[I]); D = np.array([d], np.int32); A = np.array([a], np.int32); B = np.array([b], np.int32); w = s.werte((D, A, B), K1, K2)[0]; c = [r.cwert(D, np.array([fz(x)]), np.array([fz(y)]))[0] for x in (I, II(I)) for y in (np.array(p)[I], II(np.array(p)[I]))]
        if d == 0: c = [min(u, v) for u, v in zip(c, [r.cwert(D, np.array([fz(y)]), np.array([fz(x)]))[0] for x in (I, II(I)) for y in (np.array(p)[I], II(np.array(p)[I]))])]
        fo = any(int(r.kanon(D, np.array([fz(x)]), np.array([fz(y)]))[0]) in nk for x in (I, II(I)) for y in (np.array(p)[I], II(np.array(p)[I])))
        print(d, p, f"{w:9.4f}", "*" if fo else " ", "C - 3 fuer I/II:", [float(x) - s.lam for x in c])
ew = [np.linalg.eigvalsh(z)[::-1] for z in Z]
for b, e in zip(s.bl, ew): print(b[:3], np.round(e[:12], 4))
