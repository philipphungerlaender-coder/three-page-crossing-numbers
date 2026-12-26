"""Zweite Stufe fuer m = 8 (Zielwert 7/3): alle Funktionen verschwinden auf allen optimalen Tripeln (30 Bahnen, drei8.npy), erzwungene Paare mit Gleichheit; groesster Abstand t an allen uebrigen Paaren.
Aufruf wie exakt_ad.py: 8 gradT0 gradS0 runden neue_Paare neue_Funktionen datei [start]"""
import exakt, exakt_ad
from exakt import *
def optimal8(r):
    m = r.m; pot = 3 ** np.arange(m); T = set()
    for t in np.load(os.path.join(HIER, f"drei{m}.npy")).tolist():
        for sp in (0, 1):
            u = [((1 - g) % m, int(r.revf[f])) if sp else (g, int(f)) for g, f in t]
            for pi in itertools.permutations(range(3)): pi = np.array(pi); w = [(g, int(pi[r.dig[f]] @ pot)) for g, f in u]; T.add(tuple(sorted(w)))
    # Drehungen: kleinster Vertreter
    V = {}
    for t in T: k = min(tuple(sorted(((g + d) % m, f) for g, f in t)) for d in range(m)); V[k] = 1
    return [list(k) for k in V]
def kernbed8(s, T):
    aus = []; e = np.array([[1, -1, 0], [1, 1, -2]]) / np.sqrt([[2], [6]])
    for teil, j, art, n in s.bl:
        E, O = s.F[teil]; th = 2 * np.pi * j / s.m; Z = []
        for t in T:
            for w in ([np.ones(3)] if teil == "t" else [e[0], e[1]]):
                c1 = c2 = 0
                for g, f in t:
                    g_ = g - 0.5; ue = sum(w[p] * E[s.msk[f, p]] for p in range(3)); uo = sum(w[p] * O[s.msk[f, p]] for p in range(3))
                    if art == "E": c1 = c1 + np.cos(th * g_) * ue; c2 = c2 + np.sin(th * g_) * ue
                    elif art == "O": c1 = c1 + np.cos(th * g_) * uo; c2 = c2 + np.sin(th * g_) * uo
                    else: c1 = c1 + np.concatenate([np.cos(th * g_) * ue, -np.sin(th * g_) * uo]); c2 = c2 + np.concatenate([np.sin(th * g_) * ue, np.cos(th * g_) * uo])
                if 2 * j == s.m:                                                                 # Zahlen (-1)^g, der andere Partner ist 0 oder dasselbe
                    c1 = sum((-1) ** g * (sum(w[p] * (E if art == "E" else O)[s.msk[f, p]] for p in range(3))) for g, f in t); c2 = 0 * c1
                Z += [c1, c2]
        Z = np.array(Z); G = Z.T @ Z; ew, Q = np.linalg.eigh(G); r = int((ew > 1e-9 * max(1, ew[-1])).sum()); aus.append((Q[:, len(ew) - r:].T, Q[:, :len(ew) - r].T))
    return aus
class Ex8(exakt_ad.ExAd):
    def __init__(s, m, lam, laut=True):
        s.r = r = Rel(m, None, None, laut=laut); s.m, s.nd, s.n2, s.n3 = m, r.nd, r.n2, r.n3; s.lam = lam; s.T = optimal8(r); print("Tripel bis auf Drehung", len(s.T)); s.nk = erzwungen(r, s.T, s.lam); dat = os.path.join(HIER, f'abschluss{m}.npz'); s.nk = np.union1d(s.nk, np.load(dat)['keys']) if os.path.exists(dat) and os.environ.get('ABSCHLUSS', '1') == '1' else s.nk; s.kq = r.aus_schluessel(s.nk); s.cq = r.cwert(*s.kq) - s.lam
        s.kb = [b[1] for b in kernbed8(r, s.T)]; s.kopf = [(t, j, a) for t, j, a, _ in r.bl]; s.W = [np.zeros((s.n2, 0)) for _ in s.kopf]; s.rv = r.rev; s.setz()
        nr = len(r.reps); s.diag = np.setdiff1d(np.unique(r.kanon(np.zeros(nr, np.int32), r.reps, r.reps)), s.nk); print("Zielwert", s.lam, "erzwungene Paare", len(s.nk), "Bedingungen", [b[3] - len(v) for b, v in zip(r.bl, s.kb)], "frei", [len(v) for v in s.kb], flush=True)
if __name__ == "__main__":
    m, g1, g2, rd, np_, nf_ = [int(a) for a in sys.argv[1:7]]; s = Ex8(m, 7 / 3 if m == 8 else m * (m - 3) / 18)
    exakt_ad.lauf(s, rd, np_, nf_, sys.argv[7], (g1, g2), sys.argv[8] if len(sys.argv) > 8 else None, tolip=float(os.environ.get('TOLIP', 1e-6)), tolz=float(os.environ.get('TOLZ', 1e-6)))
