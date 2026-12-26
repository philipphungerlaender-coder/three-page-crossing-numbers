"""Vollstaendiger Abschluss der erzwungenen Paare: ein Paar e, dessen Auswertung P -> P(e) auf dem Raum der zulaessigen Kerne (Einseitenfunktionen, die auf den optimalen Tripeln verschwinden)
Linearkombination der Auswertungen erzwungener Paare ist, hat einen festgelegten Wert. Ist der Abstand W (C - lam) - P dort fuer alle Gewichte 0, so ist e ebenfalls erzwungen.
Suche ueber alle Paare mit zufaelligen Kernen, die an allen erzwungenen Paaren verschwinden. Ausgabe: abschluss8.npz"""
import os; os.environ["ABSCHLUSS"] = "0"; os.environ["OPTFREI"] = "0"
from sqpg import *
m = 8; s = FaceG(m, 7 / 3); r = s.r; lam = 7 / 3; rng = np.random.default_rng(11); K0 = [u.copy() for u in s.U]; dig = r.dig; fo = lambda f: "".join(map(str, dig[f])); nk = s.nk.copy(); opt = np.setdiff1d(np.arange(len(s.bvert)), s.gi)
def zeilen_(k): return np.vstack([s.zeilen(*[a[i:i + 4000] for a in k]) for i in range(0, len(k[0]), 4000)])
runde = 0; bestimmt = {}
while True:
    runde += 1; kq = r.aus_schluessel(nk); kand = None
    for wdh in range(2):
        s.K = [k @ np.linalg.qr(rng.normal(size=(k.shape[1], 14)))[0] for k in K0]; s.W = [s.funk(b, k) for b, k in enumerate(s.K)]; s.setz(); A = zeilen_(kq); u, sv, vt = np.linalg.svd(A, full_matrices=False); g = sv > 1e-9 * sv[0]; V = vt[g]; S = rng.normal(size=A.shape[1]); S -= V.T @ (V @ S); S -= V.T @ (V @ S); Z = ip.smat(s, S) if hasattr(ip, "smat") else smat(s, S); K1, K2 = s.k12(Z); rg = int(g.sum()); treffer = []
        skala = np.abs(K1).max()
        for d in range(s.nd):
            for f in r.reps:
                S_ = r.msk[f]; row = sum((K1[d][S_[q]] + K2[d][S_[(q + 1) % 3]] + K2[d][S_[(q + 2) % 3]])[r.msk[:, q]] for q in range(3)); h = np.flatnonzero(np.abs(row) < 1e-8 * skala)
                if len(h): treffer.append(r.kanon(np.full(len(h), d, np.int32), np.full(len(h), f, np.int32), h.astype(np.int32)))
        t = np.unique(np.concatenate(treffer)); kand = t if kand is None else np.intersect1d(kand, t)
    neu = np.setdiff1d(kand, nk); fehlt = np.setdiff1d(nk, kand); print("Runde", runde, "Rang der erzwungenen Auswertungen", rg, "festgelegte Paare", len(kand), "davon nicht erzwungen", len(neu), "(fehlende bekannte:", len(fehlt), ")", flush=True)
    if len(neu) == 0: break
    # Darstellung und Abhaengigkeit von den Gewichten
    B = zeilen_(r.aus_schluessel(neu)); Ap = np.linalg.pinv(A, rcond=1e-10); Yk = B @ Ap; print("groesster Rest", np.abs(Yk @ A - B).max()); kn = r.aus_schluessel(neu); Cn = r.cwert(*kn) - lam; Cq = r.cwert(*kq) - lam; nb = len(s.bvert)
    def gew(k, c): M = np.zeros((len(c), nb)); i = np.arange(len(c)); np.add.at(M, (i, s.bnr[k[1]]), c / 2); np.add.at(M, (i, s.bnr[k[2]]), c / 2); return M
    G = gew(kn, Cn) - Yk @ gew(kq, Cq); konst = G[:, opt].sum(1); frei = np.abs(G[:, s.gi]).max(1); wert1 = G.sum(1); dazu = (np.abs(konst) < 1e-6) & (frei < 1e-6); print("  neu erzwungen (Abstand 0 fuer alle Gewichte):", int(dazu.sum()), "| Abstand bei Gewicht 1: kleinster", wert1.min().round(6), "| von Gewichten abhaengig:", int((frei >= 1e-6).sum()))
    for i in np.flatnonzero(dazu)[:12]: print("   ", kn[0][i], fo(kn[1][i]), fo(kn[2][i]), "C", int(Cn[i] + lam))
    for i in np.flatnonzero(~dazu & (wert1 < 0.5))[:20]: print("    knapp:", kn[0][i], fo(kn[1][i]), fo(kn[2][i]), "C", int(Cn[i] + lam), "Abstand bei w = 1:", wert1[i].round(4), "Gewichte", [(fo(s.bvert[s.gi[j]]), G[i, s.gi[j]].round(3)) for j in np.flatnonzero(np.abs(G[i, s.gi]) > 1e-6)][:8])
    bestimmt = {int(k): (float(a), float(b)) for k, a, b in zip(neu[~dazu], wert1[~dazu], frei[~dazu])}
    if not dazu.any(): break
    nk = np.union1d(nk, neu[dazu])
np.savez("abschluss8.npz", keys=nk, bestimmt=np.array(sorted(bestimmt))); print("erzwungene Paare insgesamt", len(nk), "festgelegte mit positivem Abstand", len(bestimmt))
