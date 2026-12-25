"""Exakte Daten auf den 48 Sondertypen (14 Traeger, 26 Nulltypen, 8 nahe Typen): U, Gram-Matrix, c-Werte. Aufruf: a.npz aus.pkl ub"""
from nlsa import *
from gitter import *
import pickle
ein, aus, ub = sys.argv[1], sys.argv[2], int(sys.argv[3]); f = Fall(); s = NlsA(f, ein, 0.05); Du = 2 ** ub; E = 1964 * Du; Z = f.Phi @ s.T; u = s.u
tr = [int(x) for x in f.tr]; Xg = f.BX[:, f.S_].astype(int); X14 = [[int(Xg[j, i]) for i in tr] for j in range(4)]; J = {}
for j, (q1, q2) in enumerate(f.null):
    for t in q2: J.setdefault(int(t), []).append(j)
nul = sorted(set(J) - set(tr)); nah = [int(np.flatnonzero(f.S_ == nr(x))[0]) for x in NAH]; sonder = tr + nul + nah; Cx = np.rint(kosten(f.S_[sonder], f.S_[tr])).astype(int); ft = int(np.flatnonzero(f.S_ == f.t)[0]); ct = np.rint(kosten(f.S_[sonder], [f.t]))[:, 0].astype(int); V = {i: 982 * int(ct[a]) - 1581 for a, i in enumerate(sonder)}
M, _ = kern(X14); M = Naechster(M, np.eye(14)); B14 = M.K; print("Gitter M: Rang", len(B14), "groesster Eintrag", max(abs(x) for r in B14 for x in r))
U14, ab = M.punkt([0] * 14, u[tr] * Du); print("u auf den Traegern: Abweichung", ab / Du); U = dict(zip(tr, U14))
for i in nul + nah: U[i] = int(round(u[i] * Du))
soll = lambda a, l: 2 * Du * (982 * int(Cx[a, l]) - 1581) + V[sonder[a]] * U[tr[l]] + V[tr[l]] * U[sonder[a]]            # Einheit 1/E
# Gram-Matrix: G14 = B' H B mit H ganzzahlig symmetrisch (B = B14)
gem = [(a, b) for a in range(14) for b in range(a, 14) if any(X14[j][a] and X14[j][b] for j in range(4))]; ix = [(p, q) for p in range(10) for q in range(p, 10)]
def zeile(a, b): return [B14[p][a] * B14[q][b] + (B14[q][a] * B14[p][b] if p != q else 0) for p, q in ix]
A = [zeile(a, b) for a, b in gem]; rhs = [soll(a, b) for a, b in gem]; KG, BG = kern(A); x0 = loese(BG, rhs); print("Gram: vorgeschrieben", len(gem), "Rang", len(BG), "Kern", len(KG), "Loesung", "ja" if x0 and len(x0) == 55 else x0)
alle = [(a, b) for a in range(14) for b in range(a, 14)]; emb = np.array([zeile(a, b) for a, b in alle], float).T; Gn = Z[tr] @ Z[tr].T * E; ng = Naechster(KG, emb); x, ab = ng.punkt(x0, [Gn[a, b] for a, b in alle]); print("Gram: groesste Abweichung", ab / E)
H = [[0] * 10 for _ in range(10)]
for (p, q), w in zip(ix, x): H[p][q] = H[q][p] = w
G14 = [[sum(B14[p][a] * H[p][q] * B14[q][b] for p in range(10) for q in range(10)) for b in range(14)] for a in range(14)]; assert all(G14[a][b] == soll(a, b) for a, b in gem); assert all(sum(X14[j][a] * G14[a][b] for a in range(14)) == 0 for j in range(4) for b in range(14)); ew = np.linalg.eigvalsh(np.array(G14, float) / E); print("Eigenwerte", ew.round(4))
sb = selbst[f.S_]; frei = [(float(soll(a, b) - G14[a][b]) / E, nam(f.S_[tr[a]]), nam(f.S_[tr[b]])) for a, b in alle if (a, b) not in gem and 2 * Cx[a, b] <= sb[tr[a]] + sb[tr[b]]]; print("freie Traegerpaare", sorted(frei)[:4])
# c-Werte: c14 = B' h, h ganzzahlig
hh = {}; c14 = {}; ab_ = 0; mind = []; ty = lambda x: int(np.flatnonzero(f.S_ == nr(x))[0])
ABH = {ty("6:1120010"): {ty("6:1120001"): 1, ty("6:1120012"): 1, ty("6:1120020"): 1, ty("6:1120002"): -1, ty("6:1120021"): -1}, ty("5:0122020"): {ty("5:0122200"): 1, ty("5:0122010"): 1, ty("5:0122120"): 1, ty("5:0122100"): -1, ty("5:0122210"): -1}}      # Beziehungen der Merkmale
for t, r in ABH.items(): assert not (f.Phi[t] - sum(w * f.Phi[q] for q, w in r.items())).toarray().any()
for a, i in sorted(enumerate(sonder), key=lambda x: x[1] in ABH):
    if i in tr: hh[i] = [sum(H[p][q] * B14[q][a] for q in range(10)) for p in range(10)]; c14[i] = [G14[a][b] for b in range(14)]; continue
    vor = sorted({l for j in J.get(i, []) for l in range(14) if X14[j][l]}); cn = Z[tr] @ Z[i] * E; embh = np.array(B14, float)
    if vor: Kh, Bh = kern([[B14[p][l] for p in range(10)] for l in vor]); x0 = loese(Bh, [soll(a, l) for l in vor]); assert x0 and len(x0) == 10, (nam(f.S_[i]), x0)
    else: Kh, x0 = [[int(p == q) for q in range(10)] for p in range(10)], [0] * 10
    if i in ABH: h = [sum(w * hh[q][p] for q, w in ABH[i].items()) for p in range(10)]; ab = np.abs(np.array(h, float) @ embh - cn).max()
    elif Kh: h, ab = Naechster(Kh, embh).punkt(x0, cn)
    else: h = x0; ab = np.abs(np.array(h, float) @ embh - cn).max()
    hh[i] = h; c14[i] = [sum(B14[p][l] * h[p] for p in range(10)) for l in range(14)]; ab_ = max(ab_, ab); assert all(c14[i][l] == soll(a, l) for l in vor)
    for l in range(14):
        if l not in vor and 2 * Cx[a, l] <= sb[i] + sb[tr[l]]: mind.append((float(soll(a, l) - c14[i][l]) / E, nam(f.S_[i]), nam(f.S_[tr[l]])))
print("c: groesste Abweichung", ab_ / E, "kleinste N (Traeger x Sondertyp)", sorted(mind)[:12])
pickle.dump(dict(ub=ub, E=E, tr=tr, nul=nul, nah=nah, sonder=sonder, U=U, B14=B14, H=H, G14=G14, hh=hh, c14=c14, X14=X14, ABH=ABH, S_=f.S_, ben=f.ben), open(aus, "wb"))
