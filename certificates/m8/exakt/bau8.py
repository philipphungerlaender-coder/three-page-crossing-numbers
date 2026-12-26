"""Zusammenbau und Pruefung. Aufruf: num.npz aus.pkl [log2u] [k] [log2 eB]"""
from ganz8 import *
def baue(datei, lu=34, k=7, leb=8, laut=True):
    t0 = time.time(); z = np.load(datei, allow_pickle=True); r = Rel(8, laut=False); D = drehfunktionen(trenne(bloecke(r, z["F"]))); D["tA"] = [eichT(f) for f in D["tA"]]; D["tB"] = [eichT(f) for f in D["tB"]]; D["sA"] = [eichS(f) for f in D["sA"]]; D["sB"] = [eichS(f) for f in D["sB"]]; weg = float(os.environ.get("WEG", 2e-4)); D["tB"] = [f for f in D["tB"] if np.abs(f).max() > weg]; D["sB"] = [f for f in D["sB"] if np.abs(f).max() > weg]; assert len(D["tA"]) == 2 and len(D["sA"]) == 4
    u = 2 ** lu; N0 = 2 * u * 2 ** k; M = 9 * 2 ** k; SA = np.sqrt(3 * N0); eB = 2 ** leb; SB = 3 * SA / np.sqrt(eB); G = np.sqrt(2 * u); print(f"u 2^{lu} M {M} S_A 2^{np.log2(SA):.2f} S_B 2^{np.log2(SB):.2f} G 2^{np.log2(G):.2f}  Funktionen B: {len(D['tB'])} T, {len(D['sB'])} S")
    wh = gewichte_exakt(np.array(z["w"], float), u); Gam = np.array(z["Gam"], float); uu, sv, _ = np.linalg.svd(Gam, full_matrices=False); g_ = sv > 1e-6; Gam = uu[:, g_] * sv[g_]; gh = np.zeros((len(BV), Gam.shape[1]), dtype=np.int64); gi = z["gi"]
    # Bahnen in der Numerik (s.bvert) sind dieselben wie BV
    gh[gi] = np.rint(Gam * G).astype(np.int64); assert (gh[OB] == 0).all()
    # ---- Werte des A-Teils auf den optimalen Klassen
    vT = [[int(round(x * SA)) for x in vecT(ausT(f))] for f in D["tA"]]; vS = [[int(round(x * SA)) for x in vecS(ausS(f))] for f in D["sA"]]
    eT = [[int(i == j) for i in range(16)] for j in (0, 8)]; eS = []
    for x in range(2):
        for c in range(3):
            U = [[[0, 0, 0] for _ in range(8)] for _ in range(2)]; U[x][0][c] = 1
            if x == 0: U[0][0] = [a - U[0][0][0] for a in U[0][0]]
            else: U[1][0] = [a - U[1][0][2] for a in U[1][0]]
            eS.append(vecS(U))
    P0 = werteO(eT, eS); ziel = [N0 * a - b for a, b in zip(ZF, P0)]
    # unabhaengige erzwungene Formen
    Mf = np.array([np.concatenate([a.reshape(-1), b.reshape(-1)]) for a, b in QF], float); ua = []
    for i in range(len(QF)):
        if np.linalg.matrix_rank(Mf[ua + [i]]) > len(ua): ua.append(i)
    def jac(vT, vS):
        J = []
        for i in ua:
            QT, QS = QF[i]; J.append([sum(int(QT[a, b]) * v[b] for b in range(16) if QT[a, b]) for v in vT for a in range(16)] + [sum(int(QS[a, b]) * v[b] for b in range(32) if QS[a, b]) for v in vS for a in range(32)])
        return np.array(J, dtype=object).T
    # Rest auf kleine Werte bringen (LLL), Zielrest: Mitte eines Kegels kleiner Quadrate
    W0 = [[int(i == j) for i in range(16)] for j in range(16)]; mitte = [600 * a for a in werteO([W0[0], W0[8]], [])]; vn = [a - b for a, b in zip(W0[3], W0[8 + 5])]; mitte = [a // 2 + 300 * b for a, b in zip(mitte, werteO([vn], []))]; rest = lambda: [a - b for a, b in zip(ziel, werteO(vT, vS))]
    print("erzwungene Werte: Rest nach Rundung", max(abs(a) for a in rest()))
    for it in range(6):
        re = rest(); rho = [re[i] - mitte[i] for i in ua]
        if max(abs(x) for x in rho) < 150: break
        d = babai(jac(vT, vS), rho); print("  LLL", it, "groesste Aenderung", max(abs(x) for x in d), end=" "); p = 0
        for v in vT:
            for a in range(16): v[a] += int(d[p]); p += 1
        for v in vS:
            for a in range(32): v[a] += int(d[p]); p += 1
        print("Rest", max(abs(a) for a in rest()))
    # ---- kleine Quadrate e_j y_j y_j' (nichtnegative ganze Zahlen)
    re = rest(); WB = []
    for j in range(16): WB.append(("t", W0[j]))
    for i in range(16):
        for j in range(i + 1, 16):
            for sg in (1, -1): WB.append(("t", [a + sg * b for a, b in zip(W0[i], W0[j])]))
    e32 = [[int(i == j) for i in range(32)] for j in range(32)]
    for j in range(32): WB.append(("s", e32[j]))
    FW = {}; 
    for art, y in WB: f = tuple(werteO([y], []) if art == "t" else werteO([], [y])); FW.setdefault(tuple(f[i] for i in ua), (art, y, f))
    WL = list(FW.values()); from scipy.optimize import milp, LinearConstraint, Bounds
    AA = np.array([[f[i] for _, _, f in WL] for i in ua], float); bb = np.array([re[i] for i in ua], float); nW = len(WL); c = np.concatenate([np.full(nW, 1e-3), np.ones(nW)]); big = 4 * max(abs(bb)) + 10
    ok = milp(c, constraints=[LinearConstraint(np.hstack([AA, np.zeros_like(AA)]), bb, bb), LinearConstraint(np.hstack([np.eye(nW), -big * np.eye(nW)]), -np.inf, 0)], integrality=np.ones(2 * nW), bounds=Bounds(0, np.concatenate([np.full(nW, big), np.ones(nW)])), options={"time_limit": 60}); assert ok.x is not None, ok.message; ew = np.rint(ok.x[:nW]).astype(int); kl = [(int(e), WL[j]) for j, e in enumerate(ew) if e]; assert all(sum(e * f[i] for e, (_, _, f) in kl) == re[i] for i in range(len(re))); print("kleine Quadrate:", [(e, a, [int(x) for x in y]) for e, (a, y, _) in kl])
    # ---- Tafeln
    rund = lambda f: np.array([[int(round(float(x))) for x in z_] for z_ in f], dtype=object); ns = np.array([x for x in range(256) if x not in SOND])
    AT, AS = [], []
    for f, v in zip(D["tA"], vT): a = tafelT(uT(v)); a[:, ns] = rund(f[:, ns] * SA); AT.append(a)
    for f, v in zip(D["sA"], vS): a = tafelS(uS(v)); a[:, ns] = rund(f[:, ns] * SA); AS.append(a)
    KT = [(9 * e, tafelT(uT(y))) for e, (a, y, _) in kl if a == "t"]; KS = [(9 * e, tafelS(uS(y))) for e, (a, y, _) in kl if a == "s"]; PT = [3 * tafelT(uT(y)) for y in eT]; PS = [3 * tafelS(uS(y)) for y in eS]; print(f"Tafeln ({time.time()-t0:.0f} s)")
    # ---- Restzeilen an den scharfen Typen
    sch = [(a, h, f, int(C)) for (a, h, f), C in E_.items() if (h, f) not in set(O_)]; FT = [(9, a) for a in AT] + KT + [(1, a) for a in PT]; FS = [(9, a) for a in AS] + KS + [(1, a) for a in PS]
    def restz(): return [M * (int(wh[BN[f]]) + u) * (3 * C - 7) - zeilenwert(FT, FS, a, h, f) for a, h, f, C in sch]
    for (a, h, f), C in E_.items():
        if (h, f) in set(O_): assert zeilenwert(FT, FS, a, h, f) == M * 2 * u * (3 * int(C) - 7), (a, h, fo(f))
    R = restz(); assert all(x % 9 == 0 for x in R); R = [x // 9 for x in R]; print("Restzeilen", len(R), "groesste / S_A", max(abs(x) for x in R) / SA)
    def system(R):
        gl = []
        for (a, h, f, C), x in zip(sch, R): zz = {kk: v for kk, v in zeile(a, h, f).items() if kk[3] not in SOND}; gl.append((zz, {}, -x))
        return gl
    def loese(R):
        """kleine ganzzahlige Loesung r der Restgleichungen"""
        gl = system(R); piv, bed, mk = eliminiere(gl); assert not [c for w, c in bed if c], ("Widerspruch", [c for w, c in bed if c][:5]); un = sorted({kk for zz, _, _ in gl for kk in zz}); ix = {kk: i for i, kk in enumerate(un)}; import scipy.sparse as sp, scipy.sparse.linalg as sl
        A = sp.lil_matrix((len(gl), len(un))); b = np.zeros(len(gl))
        for i, (zz, _, c) in enumerate(gl):
            for kk, v in zz.items(): A[i, ix[kk]] = v
            b[i] = -float(c)
        A = A.tocsr(); x = sl.lsqr(A, b, atol=1e-15, btol=1e-15, iter_lim=20000)[0]; print("    kleinste Norm: groesster Wert", np.abs(x).max(), "Rest", np.abs(A @ x - b).max()); xi = [int(round(y)) for y in x]
        for a, bb_, zz, _, c in reversed(piv): xi[ix[a]] = bb_ * (-c - sum(v * xi[ix[kk]] for kk, v in zz.items()))
        for zz, _, c in gl: assert sum(v * xi[ix[kk]] for kk, v in zz.items()) == -c
        return {kk: xi[ix[kk]] for kk in un}
    rr = loese(R); print("  r ganzzahlig: groesster Wert / S_A", max(abs(x) for x in rr.values()) / SA)
    # je Teilmenge S: Aenderung der A-Tafeln, die r(S) moeglichst aufhebt
    jeS = {}
    for (x, p, h, S), v in rr.items(): jeS.setdefault(S, []).append((x, p, h, v))
    dm = 0
    for S, L in jeS.items():
        # Erzeuger: (Funktion, Luecke rho); Wirkung auf q^x_p(h; S)
        Gz = []
        for kk, v in enumerate(vT):
            U = uT(v)
            for rho in range(8): Gz.append([U["Aa".index(x)][(rho - h) % 8] for x, p, h, _ in L])
        for kk, v in enumerate(vS):
            U = uS(v)
            for rho in range(8): Gz.append([3 * U["Aa".index(x)][(rho - h) % 8][p] - sum(U["Aa".index(x)][(rho - h) % 8]) for x, p, h, _ in L])
        d = babai(np.array(Gz, dtype=object), [v for _, _, _, v in L]); dm = max(dm, max(abs(int(a)) for a in d)); i = 0
        for a in AT:
            for rho in range(8): a[rho, S] += int(d[i]); i += 1
        for a in AS:
            for rho in range(8): a[rho, S] += int(d[i]); i += 1
    print("Anpassung der A-Tafeln: groesste Aenderung", dm); R = restz(); assert all(x % 9 == 0 for x in R); R = [x // 9 for x in R]; print("Restzeilen danach: groesste", max(abs(x) for x in R)); rr = loese(R); print("  r: groesster Wert", max(abs(x) for x in rr.values()), "ungleich 0:", sum(1 for x in rr.values() if x), f"({time.time()-t0:.0f} s)")
    for (x, p, h, S), v in rr.items(): PT["Aa".index(x)][h, S] += v; PS[3 * "Aa".index(x) + p][h, S] += v
    assert all(x == 0 for x in restz()), "Restzeilen nicht 0"
    # ---- B-Teil
    BT = [rund(f * SB) for f in D["tB"]]; BS = [rund(f * SB) for f in D["sB"]]
    for b in BT + BS: b[:, SOND] = 0
    rT = [(9, a) for a in AT] + KT + [(1, a) for a in PT] + [(eB, b) for b in BT]; rS = [(9, a) for a in AS] + KS + [(1, a) for a in PS] + [(eB, b) for b in BS]
    zt = dict(M=M, u=u, w=wh, g=gh, rT=rT, rS=rS, BV=BV, BN=BN); print("Funktionen T", len(rT), "S", len(rS), "g", gh.shape[1], f"({time.time()-t0:.0f} s)"); return zt
if __name__ == "__main__":
    zt = baue(sys.argv[1], *[int(x) for x in sys.argv[3:]]); pickle.dump(zt, open(sys.argv[2], "wb"))
