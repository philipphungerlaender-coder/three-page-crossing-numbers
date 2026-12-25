"""Ganzzahliger Anteil: H = Summe e_k w_k w_k' (10 Spalten W, 45 Paare, 10 Diagonalen), ganzzahlige Werte z_k auf den 48 Sondertypen, Tabellen auf Einseitentypen.
Aufruf: g.pkl b.npz aus.pkl r tW"""
from nlsb import *
from gitter import *
import mpmath as mp
g, ein, aus, r_, tW = sys.argv[1], sys.argv[2], sys.argv[3], int(sys.argv[4]), int(sys.argv[5]); f = Fall(); d = pickle.load(open(g, "rb")); s = NlsB(f, d, ein, 0.05); E = d["E"]; so = [int(i) for i in d["sonder"]]; n = f.n
Hm = fmpz_mat(d["H"]); L_, V_ = Hm.lll(transform=True, rep="gram"); V = [[int(x) for x in r] for r in V_.tolist()]; Vm = fmpz_mat(V); H = Vm * Hm * Vm.transpose(); assert abs(int(Vm.det())) == 1; H = [[int(x) for x in r] for r in H.tolist()]; Hf = np.array(H, float)
hh = {i: [sum(V[p][q] * d["hh"][i][q] for q in range(10)) for p in range(10)] for i in so}; print("H reduziert: Diagonale/E", [round(H[p][p] / E, 3) for p in range(10)], "kleinster EW", np.linalg.eigvalsh(Hf)[0] / E)
def zerlege(rho):
    W = np.rint(np.linalg.cholesky(Hf - rho * np.eye(10))); W = [[int(x) for x in r] for r in W]; R = [[H[i][j] - sum(W[i][k] * W[j][k] for k in range(10)) for j in range(10)] for i in range(10)]; dia = [R[i][i] - sum(abs(R[i][j]) for j in range(10) if j != i) for i in range(10)]; return W, R, dia
rho = np.linalg.eigvalsh(Hf)[0] / 2
while min(zerlege(rho * 0.9)[2]) > 0: rho *= 0.9
W, Rs, dia = zerlege(rho); print("rho/E", rho / E, "Diagonalrest", min(dia), max(dia), "Paare", min(abs(Rs[i][j]) for i in range(10) for j in range(i)), max(abs(Rs[i][j]) for i in range(10) for j in range(i)))
sq = [(1, [W[i][k] for i in range(10)], tW) for k in range(10)]
for i in range(10):
    for j in range(i):
        if Rs[i][j]: w = [0] * 10; w[i] = 1; w[j] = 1 if Rs[i][j] > 0 else -1; sq.append((abs(Rs[i][j]), w, 0))
for i in range(10): w = [0] * 10; w[i] = 1; sq.append((dia[i], w, 0))
assert all(sum(e * w[i] * w[j] for e, w, _ in sq) == H[i][j] for i in range(10) for j in range(10)); K = len(sq); print("Quadrate", K); Lam = E * 4 ** r_
# Werte auf den Sondertypen: Summe e_k 2^t_k w_k z_k = 2^r hh
Vi = fmpz_mat(V).inv(); Vi = [[int(x.p) for x in r] for r in Vi.tolist()]; tr = d["tr"]; zz = {}; Ht = fmpz_mat(H).inv()
for i in tr:
    y = [sum(Ht[p, q] * hh[i][q] for q in range(10)) for p in range(10)]; assert all(x.q == 1 for x in y); y = [int(x.p) for x in y]; zz[i] = [2 ** (r_ - t) * sum(a * b for a, b in zip(w, y)) for e, w, t in sq]
A = [[e * 2 ** t * w[p] for e, w, t in sq] for p in range(10)]; Kn_, Bn_ = kern(A); print("Kern", len(Kn_)); gew = np.array([(e * 4 ** t / Lam) ** 0.5 for e, w, t in sq]); nn = Naechster(Kn_, np.diag(gew)); NAT = np.array([[2.0 ** (r_ - t) * x for x in w] for e, w, t in sq]) @ np.linalg.inv(Hf); ABH = d["ABH"]; mx = 0
for i in so:
    if i in tr or i in ABH: continue
    x0 = loese(Bn_, [2 ** r_ * x for x in hh[i]]); assert x0 and len(x0) == K; ziel = NAT @ np.array(hh[i], float); z, ab = nn.punkt(x0, ziel * gew, 8); assert all(sum(a * b for a, b in zip(A[p], z)) == 2 ** r_ * hh[i][p] for p in range(10)); zz[i] = z; zu = float((((np.array(z, float) - ziel) * gew) ** 2).sum()); mx = max(mx, zu)
for i, rel in ABH.items(): zz[i] = [sum(w * zz[q][k] for q, w in rel.items()) for k in range(K)]
assert all(sum(a * b for a, b in zip(A[p], zz[i])) == 2 ** r_ * hh[i][p] for p in range(10) for i in so); print("Sondertypen: groesster Zusatz zu P(s,s)", mx, "groesster Wert", max(abs(x) for z in zz.values() for x in z[:10]), max(abs(x) for z in zz.values() for x in z[10:]))
# Reihenfolge mit privatem Merkmal (46 unabhaengige Sondertypen)
sp = f.sp; feat = {i: [int(x) for x in sp[i]] for i in so}; Rl = [i for i in so if i not in ABH]; ordn = []
while Rl:
    best = None
    for i in Rl:
        for q in feat[i]:
            if not any(q in feat[t] for t in Rl if t != i) and (best is None or f.G[q, q] < best[0]): best = (f.G[q, q], i, q)
    assert best, "kein privates Merkmal"; ordn.append((best[1], best[2])); Rl.remove(best[1])
ordn = ordn[::-1]; print("private Merkmale: Haeufigkeiten", [int(f.G[q, q]) for _, q in ordn])
def eichen(a):
    """Seitenkonstanten je Luecke: gleiche Mitte auf allen Seiten"""
    v = np.zeros(2688); v[f.ben] = a; b = np.zeros(2688, bool); b[f.ben] = True
    for gg in range(7):
        ix = [slice(896 * p + 128 * gg, 896 * p + 128 * gg + 128) for p in range(3)]; mid = [(v[x][b[x]].max() + v[x][b[x]].min()) / 2 if b[x].any() else 0 for x in ix]; q = sum(mid) / 3
        for p in range(3): v[ix[p]] += q - mid[p]
    return v[f.ben]
def runde(a, k):
    a = [int(round(float(x))) for x in a]
    for i, q in ordn: a[q] += zz[i][k] - sum(a[t] for t in feat[i])
    assert all(sum(a[t] for t in feat[i]) == zz[i][k] for i in so); return a
Tc = s.T[:, :10]; Ch = Tc @ s.Lg.T * E @ np.array(V, float).T                                     # hh-Funktionen in der neuen Basis
TW = Ch @ NAT.T; tab = [runde(eichen(TW[:, k]), k) for k in range(K)]
Tf = np.array(tab, float).T * gew; Zf = f.Phi @ Tf; Za = f.Phi @ Tc; print("Aenderung von P_c: Traeger x alle", np.abs(Zf[tr] @ Zf.T - Za[tr] @ Za.T).max(), "alle x alle", max(np.abs(Zf[a:a + 1000] @ Zf.T - Za[a:a + 1000] @ Za.T).max() for a in range(0, n, 1000)), "Diagonale", float(((Zf ** 2).sum(1) - (Za ** 2).sum(1)).max()))
print("Bits der Tabellen", [max(abs(x) for x in t).bit_length() for t in tab])
pickle.dump(dict(r=r_, Lam=Lam, sq=sq, tab=tab, zz=zz, E=E, ub=d["ub"], U=d["U"], sonder=so, tr=tr, ordn=ordn, gew=gew, S_=f.S_, ben=f.ben), open(aus, "wb")); np.savez(aus + ".npz", Tc=Tf, Tr=s.T[:, 10:], u=s.u)
