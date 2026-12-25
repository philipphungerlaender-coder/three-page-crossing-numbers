"""K_{7,n}, Fall 1: C - lam >= P auf allen Paaren ohne die Bahn O, P psd im Einseitenraum, symmetrisch reduziert, Spurstrafe mu, Abstand rand.
Y duenn besetzt, P niedriger Rang. Aufruf: lam sek mu rand datei [typ ...]"""
import sys, time, pickle, os, itertools
import numpy as np, scipy.sparse as ss
lam, sek, mu, rand = (float(eval(x)) for x in sys.argv[1:5]); datei = sys.argv[5]; raus = sys.argv[6:]; m = 7; nf = 3 ** m; N = m * nf
reps, gewicht, C, BU, dims = pickle.load(open("basis7.pkl", "rb")); w = gewicht.astype(np.float32); sw = np.sqrt(w)[:, None]
F = np.array([[(i // 3 ** (m - 1 - j)) % 3 for j in range(m)] for i in range(nf)]); pot = 3 ** np.arange(m - 1, -1, -1); G = np.arange(N) // nf; FF = F[np.arange(N) % nf]; klein = np.arange(N)
for r in range(m):
    for sp in (0, 1):
        f, g = (FF[:, ::-1], (m - G) % m) if sp else (FF, G); f, g = np.roll(f, r, 1), (g + r) % m
        for pi in itertools.permutations(range(3)): klein = np.minimum(klein, g * nf + np.array(pi)[f] @ pot)
assert sorted(set(klein.tolist())) == sorted(set(klein[reps].tolist()))
O = np.zeros(N, bool)
for s in raus: g, f = s.split(":"); O |= klein == klein[int(g) * nf + int(f, 3)]
frei = O[reps][:, None] | O[None, :]; print("ausgeschlossen", int(O.sum()), "Bahnen", len(reps), "Bloecke", [(d, x) for d, _, x in dims if x], flush=True)
W0 = C - np.float32(lam); L = np.zeros_like(C); P = np.zeros_like(C); K = [np.zeros((b[0].shape[1],) * 2, np.float32) for _, b, _ in BU]; tau = np.float32(1.6); it = 0; t0 = time.time()
if os.path.exists(datei): z = np.load(datei, allow_pickle=True); L = z["L"]; K = list(z["K"]); P = z["P"]
while True:
    it += 1; X = W0 - P - L; Y = np.maximum(rand - X, 0); Y[frei] = 0; Ys = ss.csr_matrix(Y); rg = 0; sp = 0.0; Pn = np.zeros_like(C); Kn = []
    for (d, B, Br), Mk in zip(BU, K):
        M = sum((br * w[:, None]).T @ (Ys @ b) for b, br in zip(B, Br)) / d; V = Mk - (M + M.T) / 2; e, Q = np.linalg.eigh(V.astype(np.float64)); k = e > mu; e = e[k] - mu; Q = Q[:, k].astype(np.float32); rg += d * int(k.sum()); sp += d * e.sum(); Kn.append(((Q * e.astype(np.float32)) @ Q.T).astype(np.float32))
        if k.any():
            for b, br in zip(B, Br): Pn += ((br @ Q) * e.astype(np.float32)) @ (b @ Q).T
    # L <- L + tau (Pn - (P + L - Y))
    L += tau * (Pn - P - L + Y); P = Pn; K = Kn
    if it % 100 == 0 or time.time() - t0 > sek:
        S = (W0 - P)[~frei]; print(f"lam {lam:.5f} it {it} {time.time()-t0:.0f}s kl. N {S.min():.2e} Rang {rg} Spur {sp:.0f} Y {Ys.nnz/Y.size:.4f} |L| {np.abs(L[~frei]).max():.1f}", flush=True)
        if time.time() - t0 > sek or (S.min() > 0.5 * rand > 0): break
np.savez(datei, P=P, L=L, K=np.array(K, dtype=object), lam=lam, raus=np.array(raus))
