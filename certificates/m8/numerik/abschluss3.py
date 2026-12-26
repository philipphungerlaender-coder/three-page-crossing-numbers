"""Fortsetzung von abschluss2.py: festgelegte Paare als lineare Funktionen der Gewichte auf dem zulaessigen Unterraum; lineares Programm, welche davon notwendig 0 sind. Ausgabe abschluss8.npz"""
import os; os.environ["ABSCHLUSS"] = "0"; os.environ["OPTFREI"] = "0"
from sqpg import *
from scipy.optimize import linprog
m = 8; s = FaceG(m, 7 / 3); r = s.r; lam = 7 / 3; rng = np.random.default_rng(11); K0 = [u.copy() for u in s.U]; dig = r.dig; fo = lambda f: "".join(map(str, dig[f])); nk = s.nk.copy(); nb = len(s.bvert); opt = np.setdiff1d(np.arange(nb), s.gi)
def zeilen_(k): return np.vstack([s.zeilen(*[a[i:i + 4000] for a in k]) for i in range(0, len(k[0]), 4000)])
def gew(k, c): M = np.zeros((len(c), nb)); i = np.arange(len(c)); np.add.at(M, (i, s.bnr[k[1]]), c / 2); np.add.at(M, (i, s.bnr[k[2]]), c / 2); return M
runde = 0
while True:
    runde += 1; kq = r.aus_schluessel(nk); kand = None
    for wdh in range(2):
        s.K = [k @ np.linalg.qr(rng.normal(size=(k.shape[1], 14)))[0] for k in K0]; s.W = [s.funk(b, k) for b, k in enumerate(s.K)]; s.setz(); A = zeilen_(kq); u, sv, vt = np.linalg.svd(A, full_matrices=True); rg = int((sv > 1e-9 * sv[0]).sum()); V = vt[:rg]; S = rng.normal(size=A.shape[1]); S -= V.T @ (V @ S); S -= V.T @ (V @ S); K1, K2 = s.k12(smat(s, S)); treffer = []; skala = np.abs(K1).max()
        for d in range(s.nd):
            for f in r.reps:
                S_ = r.msk[f]; row = sum((K1[d][S_[q]] + K2[d][S_[(q + 1) % 3]] + K2[d][S_[(q + 2) % 3]])[r.msk[:, q]] for q in range(3)); h = np.flatnonzero(np.abs(row) < 1e-8 * skala)
                if len(h): treffer.append(r.kanon(np.full(len(h), d, np.int32), np.full(len(h), f, np.int32), h.astype(np.int32)))
        t = np.unique(np.concatenate(treffer)); kand = t if kand is None else np.intersect1d(kand, t)
    neu = np.setdiff1d(kand, nk); Cq = r.cwert(*kq) - lam; Gq = gew(kq, Cq); R = u[:, rg:].T @ Gq; R_ = np.hstack([R[:, s.gi]]); print("Runde", runde, "erzwungen", len(nk), "Rang", rg, "festgelegt und nicht erzwungen", len(neu), "| Probe w = 1:", np.abs(R.sum(1)).max(), flush=True)
    uu, sr, vr = np.linalg.svd(R_, full_matrices=True); rr = int((sr > 1e-9 * sr[0]).sum()); N = vr[rr:].T; print("  Bedingungen an die Gewichte:", rr, "freie Gewichte danach", N.shape[1])
    if len(neu) == 0: break
    kn = r.aus_schluessel(neu); B = zeilen_(kn); Yk = B @ np.linalg.pinv(A, rcond=1e-10); print("  groesster Rest", np.abs(Yk @ A - B).max()); Cn = r.cwert(*kn) - lam; G = gew(kn, Cn) - Yk @ Gq; L1 = G.sum(1); H = G[:, s.gi] @ N; H[np.abs(H) < 1e-9] = 0; ab = np.abs(H).max(1, initial=0); immer0 = (np.abs(L1) < 1e-7) & (ab < 1e-7); print("  Abstand bei w = 1: kleinster", L1.min().round(6), "Zahl 0:", int((np.abs(L1) < 1e-7).sum()), "davon immer 0:", int(immer0.sum()), "| Werte > 0, kleinster", L1[L1 > 1e-7].min(initial=9).round(4))
    # LP: gibt es Gewichte (Abweichung von 1 hoechstens 0.5) mit Abstand >= t an allen uebrigen?
    q = ~immer0; Hq = H[q]; lq = L1[q]; n = N.shape[1]; Aub = np.vstack([np.hstack([-Hq, np.ones((len(lq), 1))]), np.hstack([N, np.zeros((len(N), 1))]), np.hstack([-N, np.zeros((len(N), 1))])]); bub = np.concatenate([lq, np.full(2 * len(N), 0.5)]); res = linprog(np.r_[np.zeros(n), -1.0], Aub, bub, bounds=[(None, None)] * n + [(None, 1.0)], method="highs"); print("  LP:", res.message[:40], "groesster gemeinsamer Abstand", round(-res.fun, 6))
    dazu = immer0.copy()
    if -res.fun < 1e-7:
        # notwendig 0: Paare mit positivem Multiplikator (Summe der Multiplikatoren 1)
        mu = -res.ineqlin.marginals[:len(lq)]; dazu[np.flatnonzero(q)[mu > 1e-8]] = True; print("  weitere notwendige Gleichheiten:", int((mu > 1e-8).sum()))
    else: delta = N @ res.x[:n]; print("  Gewichte dazu: ", [(fo(s.bvert[s.gi[j]]), round(1 + delta[j], 3)) for j in np.argsort(-np.abs(delta))[:12]])
    for i in np.flatnonzero(dazu)[:6]: print("     neu erzwungen", kn[0][i], fo(kn[1][i]), fo(kn[2][i]), "C", int(round(Cn[i] + lam)))
    if not dazu.any(): break
    nk = np.union1d(nk, neu[dazu])
np.savez("abschluss8.npz", keys=nk); print("erzwungene Paare insgesamt", len(nk))
