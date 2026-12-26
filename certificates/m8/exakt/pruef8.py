import ctypes, os, pickle, sys, time
from funk8 import *
lp = ctypes.CDLL(os.path.join(os.path.dirname(os.path.abspath(__file__)), "pruef8.so")); I8 = np.ctypeslib.ndpointer(np.int64, flags="C"); I4 = np.ctypeslib.ndpointer(np.int32, flags="C"); lp.pruef8.argtypes = [ctypes.c_int, I8, I8, I8, ctypes.c_int, I4, I4, I8, ctypes.c_int, I8, ctypes.c_int64, I8, I4, I8, ctypes.c_int64, ctypes.c_long, I8, I4, I4, I4, I8]
def kerne(L):
    """sum_e e sum_r a(r; S) a(r + d; T) fuer d = 0..4 in int64 (Schranke vorher geprueft)"""
    K = np.zeros((5, 256, 256), np.int64); X = np.stack([np.asarray(a, dtype=object).astype(np.int64) for _, a in L]); e = np.array([e for e, _ in L], np.int64)
    for d in range(5):
        for r in range(8): A = (X[:, r] * e[:, None]).T; K[d] += np.einsum("ik,kj->ij", A, X[:, (r + d) % 8]) if False else A @ X[:, (r + d) % 8]
    return K
def pruefe(zt, schw=0, mx=200000):
    t0 = time.time(); gT = sum(int(e) * int(np.abs(a).max()) ** 2 * 8 for e, a in zt["rT"]); gS = sum(int(e) * int(np.abs(b).max()) ** 2 * 8 for e, b in zt["rS"]); assert 9 * gT + 12 * gS < 2 ** 63, (np.log2(float(9 * gT + 12 * gS)))
    A, B = kerne(zt["rT"]), kerne(zt["rS"]); K1, K2 = A + 2 * B, A - B; w = zt["w"][zt["BN"]].astype(np.int64); g = np.ascontiguousarray(zt["g"][zt["BN"]]).astype(np.int64); r = Rel(8, laut=False); aus = np.zeros(20, np.int64); wo = np.zeros(10, np.int32); mw = np.zeros(1, np.int64); nn = np.zeros(1, np.int64); ld, lf, lh, lv = np.zeros(mx, np.int32), np.zeros(mx, np.int32), np.zeros(mx, np.int32), np.zeros(mx, np.int64)
    ew = 3 * zt["M"] * 2 * zt["u"]; assert zt["M"] * int(np.abs(w).max()) * 2 * 77 < 2 ** 62
    lp.pruef8(5, np.ascontiguousarray(K1), np.ascontiguousarray(K2), np.ascontiguousarray(CD[:5]), len(r.reps), r.reps, np.ascontiguousarray(MSK.astype(np.int32)), w, g.shape[1], g, zt["M"], aus, wo, mw, int(schw * ew), mx, nn, ld, lf, lh, lv); aus = aus.reshape(5, 4); n = min(mx, int(nn[0]))
    return dict(aus=aus, wo=wo.reshape(5, 2), minW=int(mw[0]) / (2 * zt["u"]), einheit=ew, liste=(ld[:n], lf[:n], lh[:n], lv[:n] / ew), zeit=time.time() - t0)
if __name__ == "__main__":
    zt = pickle.load(open(sys.argv[1], "rb")); e = pruefe(zt, 1e-3)
    for d in range(5): print("d", d, "kleinster Wert", e["aus"][d, 0] / e["einheit"], "Nullen", e["aus"][d, 1], "negativ", e["aus"][d, 2], "kleinster positiver", e["aus"][d, 3] / e["einheit"], fo(e["wo"][d, 0]), fo(e["wo"][d, 1]))
    print("kleinstes Paargewicht", e["minW"], "Zeit", round(e["zeit"], 1)); print("GILT" if e["aus"][:, 2].sum() == 0 and e["minW"] > 0 else "VERLETZT", "Nullen", e["aus"][:, 1].sum())
