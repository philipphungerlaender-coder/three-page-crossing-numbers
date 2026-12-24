"""Wie fall2_u0, u frei; Mindestwerte boden (EW von P auf dem Komplement) und rand (freie N). Aufruf: sek boden rand datei start"""
from raum import *
lam = LAM; sek, boden, rand = map(float, sys.argv[1:4]); datei, start = sys.argv[4], sys.argv[5]
d = np.diag(C); Gs = 2 * C <= d[:, None] + d[None, :]
T2 = np.flatnonzero(Gs[t]); I = np.ix_(T2, T2); Cf = C[I].astype(float); ft = int(np.flatnonzero(T2 == t)[0]); A0 = Cf - lam; v = Cf[:, ft] - lam; vt = Gs[I]; frei = ~vt; n = len(T2); X3 = bilder[:, T2] / 114; r = np.array([Cf @ x - lam for x in X3])
null = np.zeros((n, n), bool)
for j in range(3): a = X3[j] > 0; z = (np.abs(r[j]) < 1e-9) & vt[:, a].all(1); null |= np.outer(a, z) | np.outer(z, a)
B = ohne(orth(einseiten(T2)), X3.T); vv = v @ v; Pk = np.linalg.pinv(X3) @ X3
def einst(R): return np.where(frei, R, np.where(null, 0, np.maximum(R, rand)))
u = np.zeros(n); P = np.zeros((n, n)); L = P.copy(); tau = 1.6; t0 = time.time(); it = 0
if os.path.exists(start): z = np.load(start); u, P, L = z["u"], z["P"], z["L"] * (0 if start != datei else 1)
while True:
    it += 1; V0 = A0 - P - L
    for _ in range(3):
        R = V0 + (np.outer(v, u) + np.outer(u, v)) / 2; u = u - ((R - einst(R)) @ v) / vv
        for _ in range(2): u = u - Pk @ u; u = np.clip(u, -0.9, 1.5)
    AU = A0 + (np.outer(v, u) + np.outer(u, v)) / 2; NN = einst(AU - P - L)
    V = AU - NN - L; W = B.T @ V @ B; w, Q = sl.eigh((W + W.T) / 2, driver="evd", check_finite=False); BQ = B @ Q; P = (BQ * np.maximum(w, boden)) @ BQ.T
    D = P - AU + NN; L = L + tau * D
    if it % 100 == 0 or time.time() - t0 > sek:
        e = np.abs(D).max(); S = AU - P; print(f"  it {it} {time.time()-t0:.0f}s |D| {e:.1e} kl. N {S[vt & ~null].min():.6f} Null {np.abs(S[null]).max():.1e} Rang {(w > boden * 1.01 + 1e-12).sum()} u [{u.min():.3f},{u.max():.3f}] |L| {np.abs(L).max():.2e}", flush=True)
        if e < 1e-9 or time.time() - t0 > sek: break
np.savez(datei, u=u, P=P, L=L, N=NN, null=null, T2=T2)
