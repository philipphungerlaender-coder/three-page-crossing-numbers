"""Exakter Teil aus einer Loesung von bordad.py: loesung.npz aus.npz N ; Umgebung GRAM, S2 = Mindestabstand an den nicht erzwungenen Paaren mit einem optimalen Typ"""
from bordad import *
import exq
from fractions import Fraction as Fr
if __name__ == "__main__":
    datei, aus, N = sys.argv[1], sys.argv[2], int(sys.argv[3]); S2 = float(os.environ["S2"]); h = eval(os.environ.pop("GRAM"), {"Fr": Fr}); z = np.load(datei, allow_pickle=True); m = int(z["m"]); b = BA(m, laut=False); b.K = [np.array(a, float) for a in z["K"]]; b.setz(); Z = [np.array(a, float) for a in z["Z"]]; K1, K2 = b.r.k12(b.hoch(Z)); print("kap", z["kap"])
    e = exq.ExAd(m, laut=False); s = exq.Exakt(e, h); q = s.aus_kern(K1, K2); f = np.arange(e.n3); print("Projektion aendert Q um", max(np.abs(s.wert(q, h_, f) - s.wert(s.roh, h_, f)).max() for h_ in range(m))); G = s.gleichungen(); print("Gleichungen", len(G)); r = e.r; alle = np.arange(r.n3, dtype=np.int32); pot = 3 ** np.arange(m); SL = []
    for f0 in (int(s.I @ pot), int(s.II @ pot)):
        F = np.full(r.n3, f0, np.int32)
        for h_ in range(m):
            c = np.minimum(r.cwert(np.zeros(r.n3, np.int32), F, alle), r.cwert(np.zeros(r.n3, np.int32), alle, F)) if h_ == 0 else r.cwert(np.full(r.n3, h_, np.int32), F, alle) if h_ <= m // 2 else r.cwert(np.full(r.n3, m - h_, np.int32), alle, F); fr = np.ones(r.n3, bool)
            for (hh, ff), v in G.items():
                if hh == h_ and c[ff] - e.lam == v: fr[ff] = False
            SL.append((h_, (c.astype(np.int64) - int(e.lam)) * N, fr))
    print("erzwungen je Luecke", [int((~x[2]).sum()) for x in SL], "numerischer Abstand", min(((c / N - s.wert(q, h_, alle))[fr]).min() for h_, c, fr in SL))
    def pruef(qi):
        a = min(int((c - s.wert(qi, h_, alle)).min()) for h_, c, fr in SL); d = min(int((c - s.wert(qi, h_, alle))[fr].min()) for h_, c, fr in SL); return a if a < 0 else min(0, d - int(np.ceil(S2 * N)))
    qi, x0 = s.loese(q, N, G, pruef); print("Q gerundet gegen numerisch", max(np.abs(s.wert(qi / N, h_, f) - s.wert(q, h_, f)).max() for h_ in range(m)), "groesster Eintrag", np.abs(qi).max(), "ggT", np.gcd.reduce(qi), "kleinster freier Abstand * N", min(int((c - s.wert(qi, h_, alle))[fr].min()) for h_, c, fr in SL)); np.savez(aus, qi=qi, N=N, m=m)
