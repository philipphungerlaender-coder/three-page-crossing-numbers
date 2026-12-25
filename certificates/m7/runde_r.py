"""R und u runden, dann exakte Pruefung aller vertraeglichen Paare in 64-Bit-Zahlen. Aufruf: g.pkl w.pkl c.npz aus.pkl eR"""
from nlsc import *
g, wd, ein, aus, eR = sys.argv[1], sys.argv[2], sys.argv[3], sys.argv[4], int(sys.argv[5]); f = Fall(); d = pickle.load(open(g, "rb")); w = pickle.load(open(wd, "rb")); a = np.load(ein); Tr, u = a["Tr"], a["u"]; n, q = f.n, f.q; Lam = w["Lam"]; st = (eR / Lam) ** 0.5; tr, nah, so = d["tr"], d["nah"], d["sonder"]; sp = f.sp; print("Raster 2^", np.log2(st).round(2), "Rang", Tr.shape[1])
feat = {i: [int(x) for x in sp[i]] for i in so}; gesperrt = {t for i in nah for t in feat[i]}; Rl = list(tr); ordn = []
while Rl:
    best = None
    for i in Rl:
        for t in feat[i]:
            if t not in gesperrt and not any(t in feat[x] for x in Rl if x != i) and (best is None or f.G[t, t] < best[0]): best = (f.G[t, t], i, t)
    assert best, "kein privates Merkmal"; ordn.append((best[1], best[2])); Rl.remove(best[1])
ordn = ordn[::-1]; print("private Merkmale der Traeger: Haeufigkeiten", [int(f.G[t, t]) for _, t in ordn])
def eichen(a):
    v = np.zeros(2688); v[f.ben] = a; b = np.zeros(2688, bool); b[f.ben] = True
    for gg in range(7):
        ix = [slice(896 * p + 128 * gg, 896 * p + 128 * gg + 128) for p in range(3)]; mid = [(v[x][b[x]].max() + v[x][b[x]].min()) / 2 if b[x].any() else 0 for x in ix]; m_ = sum(mid) / 3
        for p in range(3): v[ix[p]] += m_ - mid[p]
    return v[f.ben]
rest = []; kor = 0
for k in range(Tr.shape[1]):
    t = [int(round(float(x))) for x in eichen(Tr[:, k] / st)]
    for i, m0 in ordn: c = sum(t[x] for x in feat[i]); t[m0] -= c; kor = max(kor, abs(c))
    assert all(sum(t[x] for x in feat[i]) == 0 for i in tr); rest.append(t)
print("groesste Korrektur (Rasterschritte)", kor, "Bits", max(max(abs(x) for x in t) for t in rest).bit_length()); ub = d["ub"]; Uz = [int(round(float(x) * 2 ** ub)) for x in u]
for i in so: Uz[i] = d["U"][i]
sq = [(e * 4 ** t, tb) for (e, _, t), tb in zip(w["sq"], w["tab"])] + [(eR, t) for t in rest]; T = np.array([t for _, t in sq], dtype=np.int64); e = np.array([x for x, _ in sq], dtype=np.int64)
assert float((e[:, None] * np.abs(T.astype(float)).max(1)[:, None] ** 2).sum()) * 9 < 2 ** 62; S = np.ascontiguousarray(T.T @ (T * e[:, None])); C = np.ascontiguousarray(f.Kn & 31); sb = np.rint(selbst[f.S_]).astype(np.int32); V = np.rint(982 * kosten([f.t], f.S_)[0]).astype(np.int64) - 1581; U = np.array(Uz, dtype=np.int64); aa, bb = Lam // 982, Lam // (1964 * 2 ** ub); assert aa * 982 == Lam and bb * 1964 * 2 ** ub == Lam
lp = ctypes.CDLL(os.path.join(HIER, "libpruef.so")); i64 = fp(np.int64, flags="C"); lp.pruef.argtypes = [I_, I_, u8, i32, i32, i32, i32, i64, i64, i64, ctypes.c_int64, ctypes.c_int64, u8, i64, ctypes.POINTER(I_), ctypes.POINTER(I_)]; mark = np.zeros(n, np.uint8); mark[so] = 1; erg = np.zeros(5, np.int64); bi, bj = I_(), I_(); t0 = time.time()
lp.pruef(n, q, C, sb, *f.s, S, V, U, aa, bb, mark, erg, ctypes.byref(bi), ctypes.byref(bj)); print(f"Paare {erg[0]} negativ {erg[1]} genau null {erg[2]} kleinster Wert {erg[3]} ({erg[3]/Lam:.2e}), ohne Sondertyp x Sondertyp {erg[4]/Lam:.2e} bei {nam(f.S_[bi.value])} {nam(f.S_[bj.value])}, {time.time()-t0:.1f}s; u in [{U.min()/2**ub:.4f}, {U.max()/2**ub:.4f}]")
pickle.dump(dict(Lam=Lam, ub=ub, U=Uz, sq=sq, S_=f.S_, ben=f.ben, t=f.t, kap=bb), open(aus, "wb"))
