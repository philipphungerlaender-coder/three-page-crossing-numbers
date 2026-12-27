"""Quadratische Form fuer Listen A u {x}, A in F ohne den Teil p des Grundclusters, x in F1 (m = 8).  vektoren.py p rang, p = 0, 1, 2 ist der fehlende Teil; schreibt vektoren_p_rang.npz"""
import numpy as np, sys, time
from typ8 import *
os.environ.setdefault("EPS", "0")
from scipy.optimize import minimize
p, r = int(sys.argv[1]), int(sys.argv[2]); T_ = 6; G = [t for t in F if t not in TEILE[p]]; C = cmat(G, G); CX = cmat(F1, G); ns, nx = len(G), len(F1); iu = np.triu_indices(ns); C = np.minimum(C, C.T) if (C != C.T).any() else C; print("Teil", p, "Typen", ns, nx, flush=True)
def teil(x): a = ns * r; V = x[:a].reshape(ns, r); w = x[a:a + ns]; U = x[a + ns:a + ns + nx * r].reshape(nx, r); return V, w, U, x[-2], x[-1]
def rest(x):
    V, w, U, b, K1 = teil(x); g = V @ V.T; c1 = (2 * (3 * C - 7) - 2 * g - w[:, None] - w[None]); c2 = 14 + 2 * (3 * CX - 7) - 2 * U @ V.T - (V * V).sum(1)[None] + T_ * w[None] - b; c3 = K1 - (U * U).sum(1); return c1, c2, c3, w
def f(x, rho, eps):
    V, w, U, b, K1 = teil(x); c1, c2, c3, _ = rest(x); h1 = np.maximum(eps - c1, 0); h2 = np.maximum(eps - c2, 0); h3 = np.maximum(-c3, 0); hw = np.maximum(-w, 0); val = K1 + rho * (0.5 * (h1 ** 2).sum() + (h2 ** 2).sum() + (h3 ** 2).sum() + (hw ** 2).sum())
    gV = rho * (4 * h1 @ V + 4 * h2.T @ U + 4 * h2.sum(0)[:, None] * V); gw = np.zeros(ns); gU = rho * (4 * h2 @ V + 4 * h3[:, None] * U); gb = 0.0; gK = 1 - rho * 2 * h3.sum(); return val, np.concatenate([gV.ravel(), gw, gU.ravel(), [gb, gK]])
rng = np.random.default_rng(0); ew, Q = np.linalg.eigh(np.minimum(3 * C - 7, 14)); V = (Q[:, ::-1] * np.sqrt(np.maximum(ew[::-1], 0)))[:, :r] * 0.5; x = np.concatenate([V.ravel(), np.zeros(ns), rng.normal(size=nx * r) * 0.1, [float(os.environ.get("B", 0.2)), 15.0]]); t0 = time.time()
if len(sys.argv) > 3 and sys.argv[3] == "test":
    d = rng.normal(size=len(x)); h = 1e-5; print((f(x + h * d, 3, .02)[0] - f(x - h * d, 3, .02)[0]) / (2 * h), f(x, 3, .02)[1] @ d)
for rho in (0.1, 1, 10, 100, 1000, 10000):
    o = minimize(f, x, args=(rho, float(os.environ["EPS"])), jac=True, method="L-BFGS-B", options=dict(maxiter=1500, maxfun=2000, maxcor=30)); x = o.x; c1, c2, c3, w = rest(x); print("rho", rho, "b %.3f K1 %.3f" % (x[-2], x[-1]), "Reste", [round(float(z.min()), 4) for z in (c1, c2, c3, w)], "%.0f s" % (time.time() - t0), flush=True)
np.savez("vektoren_%d_%d.npz" % (p, r), x=x)
