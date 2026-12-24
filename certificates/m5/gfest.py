"""ADMM mit exakt festem Gram-Block auf den 13 Traegertypen (JSON) und optional festen u auf den Nulltypen; Spurstrafe mu nur auf dem Rest. Aufruf: g.json sek mu rand datei start [unull.json]"""
from raum import *
import json
from fractions import Fraction as Fr
gj = json.load(open(sys.argv[1])); sek, mu, rand = map(float, sys.argv[2:5]); datei, start = sys.argv[5], sys.argv[6]; un = json.load(open(sys.argv[7])) if len(sys.argv) > 7 else {}
lam = LAM; d = np.diag(C); Gs = 2 * C <= d[:, None] + d[None, :]
T2 = np.flatnonzero(Gs[t]); I = np.ix_(T2, T2); Cf = C[I].astype(float); ft = int(np.flatnonzero(T2 == t)[0]); A0 = Cf - lam; v = Cf[:, ft] - lam; vt = Gs[I]; frei = ~vt; n = len(T2); X3 = bilder[:, T2] / 114; r = np.array([Cf @ x - lam for x in X3]); nam = {name(int(s), sy.F): i for i, s in enumerate(T2)}
null = np.zeros((n, n), bool)
for j in range(3): a = X3[j] > 0; z = (np.abs(r[j]) < 1e-9) & vt[:, a].all(1); null |= np.outer(a, z) | np.outer(z, a)
sig = np.array([nam[k] for k in gj["K"]]); G0 = np.array(gj["G"], float) / gj["E"]; uf = {**{k: float(Fr(x)) for k, x in gj["u"].items()}, **{k: float(Fr(x)) for k, x in un.items()}}
ui = np.array([nam[k] for k in uf]); uw = np.array(list(uf.values())); S0 = np.ix_(sig, sig); fest = np.zeros((n, n), bool); fest[S0] = True
u = np.zeros(n); u[ui] = uw; NS = (A0 + (np.outer(v, u) + np.outer(u, v)) / 2)[S0] - G0; print("N auf Traegerpaaren (vertraeglich): kleinster Wert", NS[vt[S0]].min())
F = orth(einseiten(T2)); E0 = np.zeros((n, 13)); E0[sig, range(13)] = 1
# Zerlegung: P = c G0^+ c' + Rest, Rest verschwindet auf sig.  Raum B0 = Merkmale, die auf sig verschwinden; zusaetzlich Bild von c.
W = F[sig]; uu, ss, vh = np.linalg.svd(W, full_matrices=True); rk = int((ss > 1e-9).sum()); B0 = F @ vh[rk:].T; Bq = F @ vh[:rk].T; print("Raum", F.shape[1], "Rang auf den Traegertypen", rk, "Rest", B0.shape[1], flush=True)
Gp = np.linalg.pinv(G0, rcond=1e-9)
def einst(R): Z = np.where(frei, R, np.where(null, 0, np.maximum(R, rand))); Z[S0] = NS; return Z
P = np.zeros((n, n)); L = P.copy(); tau = 1.6; t0 = time.time(); it = 0; vv = v @ v; B = ohne(F, X3.T)
if os.path.exists(start): z = np.load(start); u, P, L = z["u"], z["P"], z["L"] * (0 if start != datei else 1); u[ui] = uw
G0h = np.linalg.cholesky(G0 + 0 * np.eye(13)) if False else None
while True:
    it += 1; V0 = A0 - P - L
    for _ in range(3): R = V0 + (np.outer(v, u) + np.outer(u, v)) / 2; u = u - ((R - einst(R)) @ v) / vv; u = np.clip(u, -0.95, 1.5); u[ui] = uw
    AU = A0 + (np.outer(v, u) + np.outer(u, v)) / 2; NN = einst(AU - P - L)
    V = AU - NN - L; W = B.T @ V @ B; w, Q = sl.eigh((W + W.T) / 2, driver="evd", check_finite=False); w2 = np.maximum(w - mu, 0); k = w2 > 0; BQ = B @ Q[:, k]; P = (BQ * w2[k]) @ BQ.T
    D = P - AU + NN; L = L + tau * D
    if it % 100 == 0 or time.time() - t0 > sek:
        e = np.abs(D).max(); S = AU - P; print(f"  it {it} {time.time()-t0:.0f}s |D| {e:.1e} kl. N {S[vt & ~null & ~fest].min():.6f} Null {np.abs(S[null]).max():.1e} Gram {np.abs(P[S0]-G0).max():.1e} Rang {k.sum()} Spur {w2.sum():.2f} u [{u.min():.3f},{u.max():.3f}] |L| {np.abs(L).max():.2e}", flush=True)
        if e < 1e-9 or time.time() - t0 > sek: break
np.savez(datei, u=u, P=P, L=L, N=NN, null=null, T2=T2)
