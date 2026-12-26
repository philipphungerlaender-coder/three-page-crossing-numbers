"""Loesung aus FreiW (voller Funktionenraum) in die Basis von FaceW umrechnen (Funktionen verschwinden auf den optimalen Tripeln). Aufruf: m ein.npz aus.npz [rang_schwelle]"""
from sqpw import *
m = int(sys.argv[1]); z = np.load(sys.argv[2], allow_pickle=True); schw = float(sys.argv[4]) if len(sys.argv) > 4 else 3e-3
a = Wl(m, 2.33, 2.33); Ua = [u.copy() for u in a.U]; s = FaceW(m, 7 / 3 if m == 8 else m * (m - 3) / 18); w = np.array(z["w"], float); f = w[s.fest]; w = w / f; Y = []; leer = lambda L: np.array(L + [None], dtype=object)[:-1]
for b in range(len(s.kopf)):
    y = Ua[b] @ np.array(z["Y"][b], float); yf = s.U[b].T @ (s.Gm[b] @ y) / np.sqrt(f); rest = np.linalg.norm(y / np.sqrt(f) - s.U[b] @ yf); u, sv, _ = np.linalg.svd(yf, full_matrices=False); g = sv > schw; print(s.kopf[b], y.shape, "Rest", round(rest, 5), "Rang", int(g.sum()), "sv", sv[[0, min(5, len(sv) - 1), min(15, len(sv) - 1), min(30, len(sv) - 1), -1]].round(4)); Y.append(u[:, g] * sv[g])
np.savez(sys.argv[3], Y=leer(Y), F=leer([u @ y for u, y in zip(s.U, Y)]), w=w, keys=z["keys"], x=z["x"] * 1.0, lam=s.l0, t=0.0, m=m)
