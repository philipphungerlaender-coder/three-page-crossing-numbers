"""Schreibt die Lean-Dateien im Ordner BookCrossing/K8/Small.
  python3 lean_listen.py ziel aussen s.pkl                          Base und Sep (Zertifikat auf allen Typen, von "zert.py aussen")
  python3 lean_listen.py ziel E26 r26.pkl 26:b26.pkl,b26_2.pkl       ein Ordner E..: Zertifikat auf D (von "zert.py runde") und fuer jede Laenge mit kurzen Listen die Loesungen (von baum.py); bei mehreren Loesungen wird die kleinste genommen
  python3 lean_listen.py ziel low s.pkl 24                          Low.lean: Zusammenbau fuer Listen mit 8 bis 38 Typen
ziel ist der Ordner K8 des Lean-Projekts, geschrieben wird nach ziel/Small."""
import itertools, math, os, pickle, re, sys
import numpy as np
from zert import *
from baum import blaetter
NS = "BookCrossing.K8.Small"; ZIEL = ""
hexz = lambda x: "0x%x" % x
def pack(T, v):
    B = np.zeros(len(T) * v, np.uint8); T = np.asarray(T, dtype=np.int64); assert T.min() >= 0 and T.max() < 2 ** v
    for i in range(v): B[i::v] = (T >> i) & 1
    return int.from_bytes(np.packbits(B, bitorder="little").tobytes(), "little")
def revc(c): return int(REV[c])
PERM = list(itertools.permutations(range(3))); ID = PERM.index((0, 1, 2)); PERM = [PERM[ID]] + [p for p in PERM if p != (0, 1, 2)]
ziff = lambda c: [(c // 3 ** i) % 3 for i in range(8)]
def anw(p, c): return sum(p[z] * 3 ** i for i, z in enumerate(ziff(c)))
verk = lambda p, q: tuple(p[q[z]] for z in range(3))   # erst q, dann p
class Index:
    def __init__(s, R):
        """R: kanonische Folgen (12er-Bahnen). Ordnung: Paare, Spiegelbilder, feste, durch (0 1) vertauschte"""
        A, I, S = [], [], []
        for r in map(int, R):
            z = [p for p in PERM if anw(p, r) == revc(r)]
            if not z: A.append((r, PERM[0]))
            elif z[0] == (0, 1, 2): I.append((r, PERM[0]))
            else:
                a, b = [x for x in range(3) if z[0][x] != x]; c = 3 - a - b; p = [0] * 3; p[a], p[b], p[c] = 0, 1, 2; p = tuple(p); w = anw(p, r); assert anw((1, 0, 2), w) == revc(w); S.append((r, p))
        s.n, s.a = len(A), len(I); s.rep = [(anw(p, r), False, r, p) for r, p in A] + [(revc(r), True, r, p) for r, p in A] + [(anw(p, r), False, r, p) for r, p in I + S]; s.Q = len(s.rep); s.code = [anw(p, x[0]) for p in PERM for x in s.rep]; assert len(set(s.code)) == 6 * s.Q
        s.mA = [PERM.index(verk((1, 0, 2), p)) for p in PERM]; s.mB = [PERM.index(verk((0, 2, 1), p)) for p in PERM]; s.S = [PERM.index(verk(p, (1, 0, 2))) for p in PERM]; s.inv = np.zeros(n3, np.int64); s.inv[s.code] = np.arange(6 * s.Q)
def schreibe(name, zeilen):
    os.makedirs(os.path.dirname(os.path.join(ZIEL, name)), exist_ok=True); p = os.path.join(ZIEL, name + ".lean"); t = "\n".join(zeilen) + "\n"
    if not os.path.exists(p) or open(p, encoding="utf-8").read() != t: open(p, "w", encoding="utf-8").write(t)
KOPF = ["open BookCrossing BookCrossing.Check BookCrossing.Cyclic", "set_option Elab.async false", ""]
def clu_tab():
    kk = {}
    for b, sw in ((0, (1, 0, 2)), (1, (0, 2, 1))):
        q = {}
        for c, (g, k, p) in OPT.items(): g2, k2, p2 = OPT[anw(sw, c)]; assert (g2, p2) == (g, p) and q.setdefault(k, k2) == k2
        kk[b] = [q[k] for k in range(6)]
    return kk
def basis_datei(X):
    N = 6 * X.Q; kk = clu_tab(); Z = np.array([ziff(c) for c in X.code]); aus = sum(1 << c for c in range(n3) if c not in set(X.code))
    s = ["import BookCrossing.Cyclic.DenseFacts", "import BookCrossing.K8.Opt", "/-! The set of page functions that can occur in lists of at most 38 types with few crossings: %d representatives, six permutations of the pages. -/" % X.Q, "namespace " + NS] + KOPF
    s += ["/-- the page functions, with 13 bits each -/", "def cds : Nat := " + hexz(pack(X.code, 13)), "/-- their numbers, with 11 bits for every page function -/", "def inv : Nat := " + hexz(pack(X.inv, 11)), "/-- bits at all page functions outside of the set -/", "def aus : Nat := " + hexz(aus),
          "/-- bits at the elements whose edge `i` is on the page `p` -/", "def ind0 : Nat → Nat → Nat"] + ["  | %s, %s => %s" % (str(i) if i < 7 or p < 2 else "_", str(p) if p < 2 else "_", hexz(pack((Z[:, i] == p) * 1, 1))) for i in range(8) for p in range(3)]
    s += ["noncomputable def ind (t i p : Nat) : Nat := wide2 1 (Nat.mul 16 t) 11 0 (ind0 i p)", "/-- permutations of the six blocks -/", "def mA : List Nat := %s" % X.mA, "def mB : List Nat := %s" % X.mB, "def mS : List Nat := %s" % X.S,
          "/-- numbers of the clusters after exchanges of pages -/", "def KA : List Nat := %s" % kk[0], "def KB : List Nat := %s" % kk[1], "theorem clu : cluT opt 8 KA KB = true := by decide +kernel", "theorem refl8 : Refl 8 := by decide +kernel", "theorem opt3 : ∀ e, e ∈ opt → e.p < 3 := by decide +kernel", "theorem opt8 : ∀ e, e ∈ opt → e.g < 8 ∧ e.k < 6 := by decide +kernel", "theorem geo8 : Geo 8 := by decide +kernel",
          "theorem inv0 : DC.invT %d cds inv = true := by decide +kernel" % N, "theorem actA : DC.actT %d cds mA true = true := by decide +kernel" % X.Q, "theorem actB : DC.actT %d cds mB false = true := by decide +kernel" % X.Q,
          "theorem mark0 : DC.markT %d %d cds (ind %d) = true := by decide +kernel" % (T0, N, T0), "end " + NS]
    schreibe("Base", s)
T0 = 46   # Bits je Ziffer
def pruefe_masse(Z, sup):
    v, w = Z["bits"], Z["w"]; K = Z["V"].shape[1]; L = 2 * K * 8; off = 2 ** (v - 1); M, mu, u = Z["M"], Z["mu"][0], Z["u"]; c = T0 - 1; k0 = 6 * L * off * off
    r1 = max(a * M * 64 + a * off * 2 * 6 * L * 2 ** v + a * off * 6 * L * 2 ** v for a, e, l in sup); r2 = max(a * 2 * 6 * L * 4 ** v + 2 * e * u * 2 ** w + a * (k0 + l) for a, e, l in sup); r3 = max(a * mu for a, e, l in sup)
    assert r1 < 2 ** c and r2 <= 2 ** c and r3 < 2 ** c and 2 * 6 * L * 4 ** v < 2 ** T0, [math.log2(x) for x in (r1, r2, r3)]
    return [round(math.log2(x), 2) for x in (r1, r2, r3)]
def zert_datei(name, Z, X, sup, text):
    v, w = Z["bits"], Z["w"]; K = Z["V"].shape[1]; off = 2 ** (v - 1); m = pruefe_masse(Z, sup); t = T0; C = np.array(X.code); q = Z["qt"][np.searchsorted(Z["R"], kan[C])]; N = 6 * X.Q
    s = ["import BookCrossing.K8.Small.Base", "/-! %s: %d functions, %d bits for every value, 8 values for every element of the set. -/" % (text, K, v), "namespace %s.%s" % (NS, name), ""]
    for k in range(K):
        W = np.stack([Z["V"][g * n3 + C, k] + off for g in range(8)], 1).reshape(-1); s.append("def t%d : Nat := %s" % (k, hexz(pack(W, v))))
    s += ["def qs : Nat := " + hexz(pack(q, w)), "end %s.%s" % (NS, name)]; schreibe(name + "/Data", s)
    fam = ", ".join("DC.fA %d %d t%d, DC.fB %d %d %d %d %d mS t%d" % (v, t, k, v, t, X.Q, X.n, X.a, k) for k in range(K))
    s = ["import BookCrossing.K8.Small.%s.Data" % name, "/-! The certificate and small facts about it. -/", "namespace %s.%s" % (NS, name)] + KOPF + ["noncomputable def E : DC where", "  c := %d" % (t - 1), "  v := %d" % v, "  w := %d" % w, "  Q := %d" % X.Q, "  M := %d" % Z["M"], "  mu := %d" % Z["mu"][0], "  u := %d" % Z["u"], "  fam := [%s]" % fam, "  q := wide2 %d %d 11 0 qs" % (w, 16 * t),
        "  ind := ind %d" % t, "  cds := cds", "  inv := inv", "  mA := mA", "  mB := mB", "  opt := opt"]
    s += ["theorem val : allL (DC.valT E.v E.t E.N) E.fam = true := by decide +kernel", "theorem q1 : DC.qT E.w E.t E.N E.q = true := by decide +kernel", "theorem q2 : DC.qB E.t E.Q E.q = true := by decide +kernel",
          "theorem tE : E.t = %d := by decide +kernel" % t, "theorem nE : E.N = %d := by decide +kernel" % N, "theorem cE : E.cds = cds := rfl", "theorem iE : E.ind = ind %d := by delta E; dsimp only" % t, "theorem vE : E.inv = inv := rfl",
          "theorem m1 : DC.markT E.t E.N E.cds E.ind = true := by rw [tE, nE, cE, iE]; exact mark0", "theorem m2 : DC.invT E.N E.cds E.inv = true := by rw [nE, cE, vE]; exact inv0",
          "theorem facts : E.Facts := DC.facts_of (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) val q1 q2 m1 m2 actA actB (by decide +kernel) opt8 opt3",
          "theorem cap : E.Cap := ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩", "theorem optIn : E.optIn = true := by decide +kernel", "theorem cov : DC.covT E = true := by decide +kernel", "end %s.%s" % (NS, name)]
    schreibe(name + "/Cert", s); return m
# ---------- kurze Listen ----------
def bits(x): return max(1, int(x).bit_length())
def weit(v, t, X):
    """Zahl mit t Bits je Ziffer, geschrieben mit v Bits je Ziffer"""
    return "wide2 %d %d %d 0 0x%x" % (v, t, max(1, (len(X) - 1).bit_length()), sum(int(z) << (v * i) for i, z in enumerate(X)))
def loc_text(name, e, p):
    """LocC fuer ein Blatt e; p: Seitentausch, der auf alle Folgen anzuwenden ist"""
    N = e["N"]; pr = e.get("pr", []); L = [divmod(int(t), n3) for t in e["L"]]; E = [[anw(p, c) for d, c in L if d == k] for k in range(8)]; assert [c for q in E for c in q] == [anw(p, c) for d, c in L]; O = [sum(len(E[i]) for i in range(k)) for k in range(8)]
    h = np.array(e["h"], dtype=object); oh = max(0, -int(min(h))); H = [int(z) + oh for z in h]; S = max(H); G = []; tau = [int(z) for z in e["tau"]]; ges = 0
    for ge, x, a, b in e["co"]:
        if not any(x) and a == b == 0: continue
        o = -min(min(x), 0); v = bits(max(x) + o); G.append((ge, o, v, [z + o for z in x], a, b)); ges += ge * 4 ** v
    u = max([bits(max(la)) for a, la, k in pr] + [0]); gb = sum(ge * o * 2 ** v for ge, o, v, X, a, b in G); c2 = sum(ge * o * o for ge, o, v, X, a, b in G); lc = [(ge * (a + b - 2 * o), v) for ge, o, v, X, a, b in G]; pb = sum(z * 2 ** v for z, v in lc if z > 0); nb = -sum(z * 2 ** v for z, v in lc if z < 0) + sum(2 * k * 2 ** u for a, la, k in pr)
    t = max(bits(max((e["K"] + 1) * 64 + 2 * gb + 2 * (S + oh), ges + len(pr) * 2 ** (u + 1) + 3 * S + c2)) + 1, bits(max(tau)) + 1, bits(pb), bits(nb)); z0 = not any(tau) or not e["k"]; w = lambda v, X: weit(v, t, X)
    return ["noncomputable def %s : LocC where" % name, "  n := %d" % e["n1"], "  N := %d" % N, "  t := %d" % t, "  K := %d" % e["K"], "  k := %d" % (0 if z0 else e["k"]), "  B := %d" % e["B"], "  E := %s" % E, "  O := %s" % O, "  T := %s" % ("0" if z0 else w(bits(max(tau)), tau)), "  H := %s" % w(bits(S), H), "  oh := %d" % oh, "  S := %d" % S,
         "  G := [" + ",\n    ".join("⟨%d, %d, %d, %s, %s, %s⟩" % (ge, o, v, w(v, X), a, b) for ge, o, v, X, a, b in G) + "]", "  P := [" + ",\n    ".join("⟨%s, %s, %d⟩" % (w(1, a), w(bits(max(la)), la), k) for a, la, k in pr) + "]", "  u := %d" % u]
GROSS = 45000   # Typen mal Koordinaten je Satz
def ok_text(k, nm, c0, e):
    """Pruefung eines Zertifikats, bei langen Listen in mehreren Saetzen"""
    N, co = e["N"], len(e["co"]) + 2 * len(e.get("pr", [])) + 12; L = [int(t) // n3 for t in e["L"]]; le = [L.count(d) for d in range(8)]
    if N * co <= GROSS: return ["theorem %s : %s.Ok %d := LocC.okD_sound (by decide +kernel)" % (k, nm, c0)]
    je = max(1, GROSS // co); teile = [[]]; frei = je
    for d in range(8):
        a = 0
        while a < le[d]:
            if frei == 0: teile.append([]); frei = je
            z = min(frei, le[d] - a); teile[-1].append((d, a, z)); a += z; frei -= z
    alle = [x for T in teile for x in T]; zeig = lambda x: next((j, T.index(x)) for j, T in enumerate(teile) if x in T)
    return ["theorem %sf : %s.factD = true := by decide +kernel" % (k, nm)] + ["theorem %s_%d : %s.okR %d %s = true := by decide +kernel" % (k, j, nm, c0, T) for j, T in enumerate(teile)] + ["theorem %s : %s.Ok %d := LocC.okR_sound (Pa := %s) %sf (by decide +kernel) fun q h => by" % (k, nm, c0, alle, k),
        "  simp only [List.mem_cons, List.not_mem_nil, or_false] at h", "  rcases h with " + " | ".join(["rfl"] * len(alle))] + ["  · exact ⟨_, %s, %s_%d⟩" % (mem(zeig(x)[1]), k, zeig(x)[0]) for x in alle]
def flach(e):
    """ein Eintrag je Blatt; Loesungen ohne Baum werden zu einem Blatt"""
    if "baum" not in e: e["baum"] = dict({a: e[a] for a in ("N", "K", "k", "Nu", "tau", "B", "h", "co", "n1")}, pr=[], art="blatt", i=np.arange(len(e["L"])))
    L, X = np.array(e["L"], np.int64), list(e["X"]); aus = []
    for j, b in enumerate(blaetter(e["baum"])):
        i = np.asarray(b["i"]); rest = np.setdiff1d(np.arange(len(L)), i); assert (np.diff(i) > 0).all(); q = dict(b, r=e["r"], p=e["p"], L=L[i].tolist(), X=X + L[rest].tolist(), tot=False, blatt=j); b["nr"] = j; aus.append(q)
    return aus
def menge_lean(A, L, p, mi):
    """Lean-Text der Menge A (Anzeiger auf L) fuer die tatsaechliche Wurzel"""
    T = [divmod(int(L[i]), n3) for i in np.flatnonzero(A)]; d = {x for x, _ in T}
    if len(d) > 1:
        S = [[] for _ in range(8)]
        for x, c in T: S[(8 - x) % 8 if mi else x].append(revc(anw(p, c)) if mi else anw(p, c))
        return "(sA %s)" % [sorted(z) for z in S]
    d = d.pop(); d1 = (8 - d) % 8 if mi else d
    if len(T) == sum(1 for t in L if t // n3 == d): return "(sD %d)" % d1
    return "(sL %d %s)" % (d1, sorted(revc(anw(p, c)) if mi else anw(p, c) for _, c in T))
def mem(k): return "(" + ".tail _ (" * k + ".head _" + ")" * k + ")"
def ex_listen(e, o_code, p, mi):
    """Listen der ausgeschlossenen Folgen je Abstand fuer die tatsaechliche Wurzel"""
    X = [divmod(int(t), n3) for t in e["X"]]; Y = [[] for _ in range(8)]
    for d, c in X:
        c = anw(p, c)
        if mi: Y[(8 - d) % 8].append(revc(c))
        else: Y[d].append(c)
    return Y
nul = lambda e: str(not any(int(z) for z in e["tau"]) or not e["k"]).lower()
nu = lambda e: 1 if nul(e) == "true" else e["Nu"]
def umfang(e): return sum(sum(bits(max(x) - min(min(x), 0)) * b["N"] for ge, x, a, c in b["co"] if any(x)) + sum((1 + bits(max(la))) * b["N"] for a, la, k in b["pr"]) + 38 * b["N"] for b in flach(e))
class Fall:
    """alle Dateien fuer ein Zertifikat"""
    def __init__(s, name, Z, X, lok, text, gr_tot=10, gr_leb=1200):
        """lok: {n: Liste der Loesungen}"""
        s.name, s.Z, s.X = name, Z, X; s.st = Z["st"]; s.lok = lok; s.imp = []; s.text = text; s.gt, s.gl = gr_tot, gr_leb
    def sup(s): return sorted({(q["a"], 1, q[l]) for q in s.st.values() for l in ("l0", "l1", "l2")})
    def kopf(s, extra=()): return ["import BookCrossing.K8.Small.%s.Cert" % s.name] + list(extra) + ["namespace %s.%s" % (NS, s.name)] + KOPF
    def datei(s, n, z, extra=()): extra = list(extra) + (["import BookCrossing.Cyclic.LocTest"] if any("LocC" in q for q in z) else []); schreibe(s.name + "/" + n, s.kopf(extra) + z + ["end %s.%s" % (NS, s.name)]); s.imp.append("import BookCrossing.K8.Small.%s.%s" % (s.name, n))
    def alles(s):
        c = zert_datei(s.name, s.Z, s.X, s.sup(), s.text); X, st = s.X, s.st; leb = {n: set(q["leb"]) for n, q in st.items()}; kano = [r for _, _, r, _ in X.rep]
        # tote Zeilen: Gruppen von Wurzeln mit derselben Menge von n
        gr = {}
        for o, r in enumerate(kano): gr.setdefault(tuple(n for n in sorted(st) if r not in leb[n]), []).append(o)
        s.tot = {}; s.dia = {}; z = []; f = 0; k = 0
        for ns, os_ in gr.items():
            S = [(st[n]["a"], 1, st[n]["l2"]) for n in ns]
            for i in range(0, len(os_), s.gt):
                T = os_[i:i + s.gt]; z += ["theorem d%d : E.deadT %s %s = true := by decide +kernel" % (k, S, T)]
                for o in T:
                    s.dia[o] = (k, T.index(o))
                    for n in ns: s.tot[n, o] = (k, T.index(o), ns.index(n))
                k += 1
                if len(z) == 4: s.datei("Dead%d" % f, z); z = []; f += 1
        if z: s.datei("Dead%d" % f, z)
        s.schluss = {}
        for n, sol in s.lok.items(): s.lebend(n, sol)
        s.ende()
    def lebend(s, n, sol):
        X, q = s.X, s.st[n]; a, l0, l1 = q["a"], q["l0"], q["l1"]; je = {}
        for e in sol:
            assert not e.get("tot"), (n, wort(e["r"])); je.setdefault(e["r"], []).append(e)
        s.teil = {}
        for r_ in je:
            for e in je[r_]: s.teil[e["r"], e["p"]] = flach(e)
        assert set(je) == set(q["leb"]), (n, "fehlend", [wort(r) for r in set(q["leb"]) - set(je)])
        wo = {}
        for o, (code, mi, r, p) in enumerate(X.rep): wo.setdefault(r, []).append((o, code, mi, p))
        lst = sorted((e for T_ in s.teil.values() for e in T_), key=lambda e: (-e["N"], e["r"], e["p"], e.get("blatt", 0))); f = 0; z = []; ze = 0; s.info = {}; dateien = []; s.r_leb = []; s.live = []
        # Dateien: je Loesung Daten, Pruefung; danach Zeilen
        def ab():
            nonlocal z, ze, f
            if z: nm = "L%d_%d" % (n, f); s.datei(nm, z); dateien.append(nm); z = []; ze = 0; f += 1
        for i, e in enumerate(lst):
            nm = "l%d_%d" % (n, i); r = e["r"]; p = wo[r][0][3]; z += loc_text(nm, e, p); c0 = anw(p, r); N = e["N"]; nc = nm
            z += ok_text("k%d_%d" % (n, i), nm, c0, e); paare = []
            for o, code, mi, _ in wo[r]:
                Y = ex_listen(e, code, p, mi); paare.append((o, code, mi, Y)); ex = "fun _ => []" if not any(Y) else "fun d => (%s : List (List Nat)).getD d []" % Y
                z += ["noncomputable def r%d_%d%s : DC.LR := ⟨(%d, 1, %d), (%d, 1, %d), %d, %s.El %s, %s, %s.Ol %s, fun i => Nat.mul %d (dgt %s.t %s.T i), %s⟩" % (n, i, "m" if mi else "", a, l0, a, l1, o, nc, str(mi).lower(), ex, nc, str(mi).lower(), nu(e), nc, nc, nul(e))]
            s.info[r, e["p"], e.get("blatt", -1)] = (nm, i, paare, e); ze += N * (len(e["co"]) + 3) * len(wo[r])
            s.r_leb += [("r%d_%d%s" % (n, i, "m" if mi else ""), i, mi, N * (1 if nul(e) == "true" else 2) + 330) for _, _, mi, Y in paare]
            if ze > 6000: ab()
        ab(); s.v = {}; z = []; g = 0; T = []; imp = ["import BookCrossing.K8.Small.%s.%s" % (s.name, d) for d in dateien]
        for x in s.r_leb + [None]:
            if x is None or (T and sum(y[3] for y in T) + x[3] > s.gl):
                z.append("theorem v%d_%d : E.liveT [%s] = true := by decide +kernel" % (n, g, ", ".join(y[0] for y in T)))
                for j, y in enumerate(T): s.v[y[1], y[2]] = (g, j)
                g += 1; T = []
                if len(z) == 8 or x is None: s.datei("Live%d_%d" % (n, len(s.live)), z, imp); s.live.append("Live%d_%d" % (n, len(s.live))); z = []
            if x is not None: T.append(x)
        # Schluss je Wurzel
        z = []; s.bl = getattr(s, "bl", {})
        def zweig(e, k, o, mi, bed, ex0, exf, tief):
            """Beweis fuer einen Knoten; bed: Bedingungen (Menge, Komplement?, Zahl, Name), ex0: Listen des Teils, exf: Beweis dazu"""
            pa = [x for x in s.info[e["r"], e["p"], blaetter(k)[0]["nr"]][2] if x[0] == o][0]; perm = wo[e["r"]][0][3]
            if k["art"] == "knoten":
                M = menge_lean(np.asarray(k["A"]), e["L"], perm, mi); h = "h%d" % len(bed); sp = "  " * tief
                return "(cnt_split %s %d %d x J hl (by decide)).elim\n%s(fun %s => %s)\n%s(fun %s => %s)" % (M, k["k"], n - 1 - k["k"], sp, h, zweig(e, k["null"], o, mi, bed + [(M, True, n - 1 - k["k"], h)], ex0, exf, tief + 1), sp, h, zweig(e, k["eins"], o, mi, bed + [(M, False, k["k"] + 1, h)], ex0, exf, tief + 1))
            nm, i, paare, q_ = s.info[e["r"], e["p"], k["nr"]]; g, j = s.v[i, mi]; mt = lambda b: "(cpl %s)" % b[0] if b[1] else b[0]; al = [b for b in bed if b[2] == n - 1]; pr = [b for b in bed if b[2] != n - 1]; assert [b[2] for b in pr] == [z_[2] for z_ in q_["pr"]], (bed, [z_[2] for z_ in q_["pr"]])
            Q = "[%s]" % ", ".join(map(mt, pr)); S = "[%s]" % ", ".join(map(mt, al)); hs = "⟨" + "".join("cnt_len hl (by decide) %s, " % b[3] for b in al) + "trivial⟩" if al else "trivial"; hp = "⟨" + "".join("%s, " % b[3] for b in pr) + "trivial⟩" if pr else "trivial"
            Y = [x for x in paare if x[0] == o][0][3]; exp = "(exA_sound (Ex0 := %s) (Ex := %s) (S := %s) (by decide +kernel) %s (cntS_mem (S := %s) %s))" % (ex0, Y, S, exf, S, hs) if any(Y) else "(fun _ _ => List.not_mem_nil)"
            return "DC.bad_leaf geo8 facts cap optIn refl8 (L := %s) %s %s %s k%d_%d (n := %d) (N := %d) (B := %d) (by decide +kernel) rfl (Q := %s) rfl (by decide +kernel) v%d_%d %s (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) x J hI hx %s hD hl (cntP_zip (P := %s.P) (Q := %s) %s) hW hB" % (nm, str(mi).lower(), nul(q_), "(fun _ => rfl)" if nul(q_) == "true" else "(fun h => absurd h (by decide))", n, i, n, nu(q_), q["B"], Q, n, g, mem(j), exp, nm, Q, hp)
        for r in je:
            for o, code, mi, p in wo[r]:
                t = "theorem b%d_%d : E.Bad %d %d (%d, 1, %d) %d := " % (n, o, n, q["B"], a, l0, o)
                if len(je[r]) == 1 and je[r][0]["p"] == 3: z.append(t + "fun x J hI hx _ hD hl hW hB =>\n  " + zweig(je[r][0], je[r][0]["baum"], o, mi, [], "[]", "(fun _ _ => List.not_mem_nil)", 2))
                else:
                    # Teile der tatsaechlichen Wurzel
                    ga, ka, pa = OPT[code]; Ex = {}; fa = {}
                    for e in je[r]:
                        Y = ex_listen(e, code, wo[r][0][3], mi)
                        P = {OPT[c][2] for d in range(8) for c in Y[d]}; assert len(P) <= 1; fa[e["p"]] = (P.pop() if P else None, Y, e)
                    frei = {0, 1, 2} - {pa} - {v[0] for v in fa.values()}
                    for k_, v in list(fa.items()):
                        if v[0] is None: fa[k_] = (frei.pop(), v[1], v[2])
                    for pt, Y, e in fa.values(): Ex[pt] = (Y, e)
                    assert set(Ex) == {0, 1, 2} - {pa}
                    z.append(t + "DC.bad_split facts (a := ⟨%d, %d, %d, %d⟩) (by rfl) (fun p => ([%s] : List (List (List Nat))).getD p []) (by decide +kernel)\n  (fun p hp hne x J hI hx hEx hD hl hW hB => match p, hp, hne, hEx with\n" % (code, ga, ka, pa, ", ".join(str(Ex[i][0]) if i in Ex else "[]" for i in range(3)))
                             + "\n".join("  | %d, _, hne, hEx => " % i + ("absurd rfl hne" if i == pa else zweig(Ex[i][1], Ex[i][1]["baum"], o, mi, [], str(Ex[i][0]), "hEx", 2)) for i in range(3)) + ")")
                s.bl[n, o] = "b%d_%d" % (n, o)
        for i in range(0, len(z), 40): s.datei("Bad%d_%d" % (n, i // 40), ["set_option maxRecDepth 100000"] + z[i:i + 40], ["import BookCrossing.K8.Small.%s.%s" % (s.name, d) for d in s.live])
    def ende(s):
        X, st = s.X, s.st; z = []; imp = list(s.imp)
        for i in range(0, X.Q, 31):
            t = list(range(i, min(i + 31, X.Q))); z.append("theorem dg%d : ∀ o, o < %d → DC.Dg E (%d + o)" % (i // 31, len(t), i)); z += ["  | %d, _ => ⟨_, _, %s, d%d⟩" % (j, mem(s.dia[o][1]), s.dia[o][0]) for j, o in enumerate(t)] + ["  | _ + %d, h => absurd h (by omega)" % len(t)]
        z.append("theorem diag (o : Nat) (h : o < E.Q) : DC.Dg E o := by\n  have h : o < %d := h" % X.Q)
        for i in range(0, X.Q, 31): z.append("  by_cases h%d : o < %d\n  · have := dg%d (o - %d) (by omega); rwa [show %d + (o - %d) = o by omega] at this" % (i // 31, min(i + 31, X.Q), i // 31, i, i, i))
        z.append("  omega")
        for n, q in sorted(st.items()):
            zeil = []
            for o in range(X.Q):
                if (n, o) in s.tot:
                    k, i, j = s.tot[n, o]; zeil.append("DC.bad_dead geo8 facts cap optIn d%d %s %s (by decide +kernel) (by decide +kernel)" % (k, mem(i), mem(j)))
                else: zeil.append(s.bl[n, o])
            teile = [zeil[i:i + 31] for i in range(0, X.Q, 31)]
            for i, t in enumerate(teile):
                z.append("theorem bad%d_%d : ∀ o, o < %d → E.Bad %d %d (%d, 1, %d) (%d + o)" % (n, i, len(t), n, q["B"], q["a"], q["l0"], 31 * i)); z += ["  | %d, _ => %s" % (j, y) for j, y in enumerate(t)] + ["  | _ + %d, h => absurd h (by omega)" % len(t)]
            z.append("theorem bad%d (o : Nat) (h : o < E.Q) : E.Bad %d %d (%d, 1, %d) o := by\n  have h : o < %d := h" % (n, n, q["B"], q["a"], q["l0"], X.Q))
            for i, t in enumerate(teile): z.append("  by_cases h%d : o < %d\n  · have := bad%d_%d (o - %d) (by omega); rwa [show %d + (o - %d) = o by omega] at this" % (i, 31 * i + len(t), n, i, 31 * i, 31 * i, 31 * i))
            z += ["  omega", "/-- lists of %d types -/" % n, "theorem low%d (T : List (Ty 8)) (hT : MissL opt T) (hD : ∀ y, y ∈ T → E.In (code 8 (rel y))) (hl : T.length = %d) : %d < pairs (fun x y => (Ty.co x y : Int)) T :=" % (n, n, q["B"]), "  DC.stage geo8 facts cap clu cov diag (n := %d) (s0 := (%d, 1, %d)) (by decide +kernel) (by decide) bad%d T hT hD hl" % (n, q["a"], q["l0"], n)]
        s.imp = []; schreibe(s.name + "/All", imp + ["/-! Lower bounds for lists of %s types whose page functions belong to the set. -/" % ", ".join(map(str, sorted(st)))] + ["namespace %s.%s" % (NS, s.name)] + KOPF + z + ["end %s.%s" % (NS, s.name)])
# ---------- Zertifikat auf allen Typen ----------
def beste_B(Z):
    """bestmoegliche Schranken fuer die Laengen, fuer die das Zertifikat alle Listen abdeckt"""
    M = Z["M"]
    for n, q in Z["st"].items():
        if q["plain"]:
            a = q["a"]
            while 2 * a * M * (q["B"] + 1) - a * q["l0"] * (n * n - n) < 0: q["B"] += 1
            q["W"] = 2 * a * M * q["B"] - a * q["l0"] * (n * n - n)
def aussen_dateien(Z, X, gr=2, je=18, anf=8):
    v, w = Z["bits"], Z["w"]; K = Z["V"].shape[1]; o = 2 ** (v - 1); M, mu, u = Z["M"], Z["mu"][0], Z["u"]; st = Z["st"]; ns = [n for n in sorted(st) if n >= anf]; assert all(st[n]["ok"] or st[n]["plain"] for n in ns); frei = [n for n in ns if st[n]["plain"]]; aus = [n for n in ns if not st[n]["plain"]]; print("alle Listen", frei, "mit Typ ausserhalb", aus, "fehlt", [n for n in st if n not in ns])
    beste_B(Z)
    S = {}
    for n in ns: q = st[n]; a = q["a"]; S[n] = ((a, 1, q["l0"]), (a, 1, q["la"]), (a, 1, q["lb"]))
    sup = sorted({s for t in S.values() for s in t}); L = 2 * K * 8; Zm = M * 64 + 2 * o * 6 * L * 2 ** v; J = 6 * L * o * o; c = 8
    while not (all(a * Zm < 2 ** c and a * (J + l) + 2 * e * u * 2 ** w <= 2 ** c for a, e, l in sup) and 6 * L * 4 ** v < 2 ** (c + 1) and Zm < 2 ** (c + 1)): c += 1
    b = c + 1; qf = Z["qt"][np.searchsorted(Z["REPS"], kan)]; NSS = NS + ".Sep"
    s = ["import BookCrossing.K8.Small.Base", "/-! Tables of the certificate for all types: %d functions, %d bits for every value. -/" % (K, v), "namespace " + NSS, ""]
    for k in range(K):
        s.append("def f%d : Nat → Nat" % k)
        for g in range(8): s.append("  | %s => %s" % (str(g) if g < 7 else "_", hexz(pack(Z["V"][g * n3:(g + 1) * n3, k] + o, v))))
    s += ["def qs : Nat := " + hexz(pack(qf, w)), "end " + NSS]; schreibe("Sep/Data", s)
    R = sorted({min(anw(p, c_) for p in PERM) for c_ in range(n3)}); fam = ", ".join("w1 %d %d f%d, w2 %d %d f%d" % (v, b, k, v, b, k) for k in range(K)); trip = "[" + ",\n  ".join("(%s, %s, %s)" % S[n] for n in ns) + "]"
    s = ["import BookCrossing.K8.Small.Sep.Data", "import BookCrossing.K8.Cert", "/-! A certificate for all types. Lists that contain a type outside of the set have more crossings than needed. -/", "namespace " + NSS] + KOPF + ["noncomputable def E : FC where", "  k := 5", "  c := %d" % c, "  v := %d" % v, "  M := %d" % M, "  mu := %d" % mu, "  fam := [%s]" % fam, "  u := %d" % u, "  w := %d" % w, "  qt := wide3 %d %d 8 0 qs" % (w, b), "  opt := opt", "  sup := [" + ", ".join(map(str, sup)) + "]"]
    s += ["/-- the inequalities for lists of %s types -/" % ", ".join(map(str, ns)), "def S : List ((Nat × Nat × Nat) × (Nat × Nat × Nat) × (Nat × Nat × Nat)) := " + trip, "/-- representatives of all page functions -/", "def R : List Nat := [", ",\n".join("  " + ", ".join(map(str, R[i:i + 25])) for i in range(0, len(R), 25)) + "]", "/-- marks outside of the set -/", "noncomputable def dm : Nat := E.bitM aus"]
    s += ["theorem cap : E.Cap where"] + ["  %s := by decide +kernel" % f for f in ("v0", "vb", "wb", "n1", "n2", "n3", "n4", "n5")] + ["theorem facts : E.Facts where", "  k2 := by decide +kernel", "  cap := cap"] + ["  %s := by decide +kernel" % f for f in ("geo", "q1", "q2", "closed", "opt", "mask")]
    s += ["theorem closed : FC.closedM E dm = true := by decide +kernel", "theorem cover : FC.coverT E R = true := by decide +kernel", "theorem ins : allI (fun c => or (E.mark dm c) (and (Nat.blt (dgt 11 inv c) %d) (Nat.beq (dgt 13 cds (dgt 11 inv c)) c))) 8 0 = true := by decide +kernel" % (6 * X.Q), "end " + NSS]; schreibe("Sep/Cert", s)
    T = [R[i:i + gr] for i in range(0, len(R), gr)]; dat = []
    for f in range(0, len(T), je):
        z = ["import BookCrossing.K8.Small.Sep.Cert", "namespace " + NSS] + KOPF
        for i in range(f, min(f + je, len(T))): z += ["theorem t%d : allL (fun r => FC.sepT E S dm (E.comp dm) r) %s = true := by decide +kernel" % (i, T[i])]
        schreibe("Sep/T%d" % (f // je), z + ["end " + NSS]); dat.append("import BookCrossing.K8.Small.Sep.T%d" % (f // je))
    D = [R[i:i + 10] for i in range(0, len(R), 10)]; z = ["import BookCrossing.K8.Small.Sep.Cert", "namespace " + NSS] + KOPF + ["theorem g%d : FC.diagT E %s = true := by decide +kernel" % (i, q) for i, q in enumerate(D)] + ["end " + NSS]; schreibe("Sep/Diag", z)
    # alle Zeilen
    def kette(namen, je=40):
        """Beweis von  fuer alle Listen der Reihe nach  in Stuecken"""
        return [namen[i:i + je] for i in range(0, len(namen), je)]
    z = dat + ["import BookCrossing.K8.Small.Sep.Diag", "/-! The bounds that follow from the certificate for all types. -/", "namespace " + NSS] + KOPF
    z += ["theorem cons_ {P : List Nat → Prop} {L : List Nat} {M : List (List Nat)} (h : P L) (h' : ∀ X, X ∈ M → P X) : ∀ X, X ∈ L :: M → P X := fun X hX => by", "  rcases List.mem_cons.mp hX with e | e", "  · rw [e]; exact h", "  · exact h' X e",
          "theorem nil_ {P : List Nat → Prop} : ∀ X, X ∈ ([] : List (List Nat)) → P X := fun _ h => absurd h List.not_mem_nil",
          "theorem app_ {P : List Nat → Prop} {A B : List (List Nat)} (h : ∀ X, X ∈ A → P X) (h' : ∀ X, X ∈ B → P X) : ∀ X, X ∈ A ++ B → P X := fun X hX => (List.mem_append.mp hX).elim (h X) (h' X)",
          "theorem allL_flat {p : Nat → Bool} : ∀ {M : List (List Nat)}, (∀ X, X ∈ M → allL p X = true) → allL p M.flatten = true", "  | [], _ => rfl", "  | L :: M, h => by", "    have h1 := h L List.mem_cons_self", "    have h2 := allL_flat (M := M) fun X hX => h X (List.mem_cons_of_mem _ hX)", "    have key : ∀ A : List Nat, allL p A = true → allL p (A ++ M.flatten) = true := by", "      intro A", "      induction A with", "      | nil => intro _; exact h2", "      | cons a A ih =>", "        intro h3", "        have h3 : (p a && allL p A) = true := h3", "        rw [Bool.and_eq_true] at h3", "        show (p a && allL p (A ++ M.flatten)) = true", "        rw [Bool.and_eq_true]; exact ⟨h3.1, ih h3.2⟩", "    exact key L h1",
          "/-- all inequalities hold for the representatives in a list -/", "def Row (L : List Nat) : Prop := allL (fun r => FC.sepT E S dm (E.comp dm) r) L = true", "def Dia (L : List Nat) : Prop := FC.diagT E L = true"]
    ch = kette(list(range(len(T))))
    for i, c_ in enumerate(ch):
        z.append("def R%d : List (List Nat) := %s" % (i, [T[j] for j in c_])); z.append("theorem p%d : ∀ X, X ∈ R%d → Row X :=\n  %snil_%s" % (i, i, "".join("cons_ (P := Row) t%d (" % j for j in c_), ")" * len(c_)))
    ket = lambda f, n_: " ++ (".join(f % j for j in range(n_)) + ")" * (n_ - 1); kep = lambda f, n_: "".join("app_ %s (" % (f % j) for j in range(n_ - 1)) + f % (n_ - 1) + ")" * (n_ - 1)
    z += ["theorem hR : R = List.flatten (%s) := by decide +kernel" % ket("R%d", len(ch)), "theorem rows : ∀ r, r ∈ R → FC.sepT E S dm (E.comp dm) r = true := fun r hr => by", "  rw [hR] at hr", "  obtain ⟨L, h1, h2⟩ := List.mem_flatten.mp hr", "  have h3 : Row L := (%s) L h1" % kep("p%d", len(ch)), "  exact allL_sound h3 r h2"]
    z += ["def DD : List (List Nat) := %s" % D, "theorem dd : ∀ X, X ∈ DD → Dia X :=\n  %snil_%s" % ("".join("cons_ (P := Dia) g%d (" % j for j in range(len(D))), ")" * len(D)), "theorem hD : R = DD.flatten := by decide +kernel", "theorem diag : FC.diagT E R = true := by", "  unfold FC.diagT; rw [hD]; exact allL_flat fun X hX => dd X hX"]
    for n in ns:
        q = st[n]; i = ns.index(n)
        if q["plain"]: z.append("/-- lists of %d types -/\ntheorem all%d (T : List (Ty 8)) (hT : MissL opt T) (hl : T.length = %d) : %d < pairs (fun x y => (Ty.co x y : Int)) T :=\n  FC.sep_all' facts clu opt3 closed cover diag rows (n := %d) (a := %d) (e := 1) (l0 := %d) (l1 := %d) (l2 := %d) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel) T hT hl" % (n, n, n, q["B"], n, q["a"], q["l0"], q["la"], q["lb"]))
        else: z.append("/-- lists of %d types that contain a type outside of the set -/\ntheorem out%d (T : List (Ty 8)) (hT : MissL opt T) (hl : T.length = %d) (hz : ∃ z, z ∈ T ∧ E.mark dm (code 8 (rel z)) = true) : %d < pairs (fun x y => (Ty.co x y : Int)) T :=\n  FC.sep_bound facts clu opt3 closed cover diag rows (n := %d) (a := %d) (e := 1) (l0 := %d) (l1 := %d) (l2 := %d) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel) T hT hl hz" % (n, n, n, q["B"], n, q["a"], q["l0"], q["la"], q["lb"]))
    schreibe("Sep/All", z + ["end " + NSS]); print("c", c, "Vertreter", len(R), "Saetze", len(T), "Dateien", len(dat))
# ---------- Zusammenbau ----------
FAELLE = {"E38": [36, 37, 38], "E35": [33, 34, 35], "E32": [32], "E31": [30, 31], "E29": [29], "E28": [27, 28], "E26": [26], "E25": [25], "E24": [24], "E23": [23], "E22": [22], "E21": [15, 16, 17, 18, 19, 20, 21]}   # Ordner und Laengen
woerter = lambda ns: "%s types" % (", ".join(map(str, ns[:-1])) + " and %d" % ns[-1] if len(ns) > 1 else ns[0])
def low_datei(S, n1):
    beste_B(S); st = S["st"]; wo = {n: k for k, ns in FAELLE.items() for n in ns}; z = []
    for n in range(8, 39):
        q = st[n]; B = q["B"] if q["plain"] else cmax(n1, n); assert B >= cmax(n1, n) and q["B"] == B and (q["plain"] or q["ok"]), n
        if q["plain"]: z.append("  | %d, _, hl => fin (B := %d) (Small.Sep.all%d T h hl) hl (by decide)" % (n - 8, B, n))
        else: k = wo[n]; z.append("  | %d, _, hl => fin (B := %d) (split (Small.Sep.out%d T h hl) fun hD => Small.%s.low%d T h (fun y hy => in_of Small.%s.vE Small.%s.cE Small.%s.nE (hD y hy)) hl) hl (by decide)" % (n - 8, B, n, k, n, k, k, k))
    ziel_ = "LB T.length ≤ 6 * co T - 7 * ((T.length : Int) * T.length) + 21 * T.length"; ziel_n = "LB %s ≤ 6 * co T - 7 * ((T.length : Int) * T.length) + 21 * T.length"
    s = ["import BookCrossing.K8.Low", "import BookCrossing.K8.Small.Sep.All"] + ["import BookCrossing.K8.Small.%s.All" % k for k in FAELLE] + ["/-!", "Better lower bounds for lists of 8 to 38 types that miss a part of every cluster.", "The certificate `Small.Sep` excludes all lists with few crossings that contain a type outside of the set of `Small/Base.lean`. The other lists are treated in `Small/E*`.", "-/", "namespace BookCrossing.K8", "open BookCrossing BookCrossing.Check BookCrossing.Cyclic", "",
         "/-- a page function without a mark belongs to the set -/", "theorem in_set (y : Ty 8) (h : ¬Small.Sep.E.mark Small.Sep.dm (code 8 (rel y)) = true) : dgt 11 Small.inv (code 8 (rel y)) < 1302 ∧ dgt 13 Small.cds (dgt 11 Small.inv (code 8 (rel y))) = code 8 (rel y) := by",
         "  have h1 := allI_sound _ 8 0 Small.Sep.ins (rel y) (rel_lt y)", "  rw [Nat.zero_add, Bool.or_eq_true, Bool.and_eq_true] at h1", "  obtain ⟨h2, h3⟩ := h1.resolve_left h", "  exact ⟨Nat.le_of_ble_eq_true h2, Nat.eq_of_beq_eq_true h3⟩",
         "theorem in_of {C : DC} (hi : C.inv = Small.inv) (hc : C.cds = Small.cds) (hN : C.N = 1302) {e : Nat} (h : dgt 11 Small.inv e < 1302 ∧ dgt 13 Small.cds (dgt 11 Small.inv e) = e) : C.In e := by", "  unfold DC.In DC.ix DC.cdA; rw [hi, hc, hN]; exact h",
         "/-- either there is a type outside of the set, or all types belong to it -/", "theorem split {T : List (Ty 8)} {B : Int} (h1 : (∃ z, z ∈ T ∧ Small.Sep.E.mark Small.Sep.dm (code 8 (rel z)) = true) → B < co T)", "    (h2 : (∀ y, y ∈ T → dgt 11 Small.inv (code 8 (rel y)) < 1302 ∧ dgt 13 Small.cds (dgt 11 Small.inv (code 8 (rel y))) = code 8 (rel y)) → B < co T) : B < co T := by",
         "  by_cases hz : ∃ z, z ∈ T ∧ Small.Sep.E.mark Small.Sep.dm (code 8 (rel z)) = true", "  · exact h1 hz", "  · exact h2 fun y hy => in_set y fun e => hz ⟨y, hy, e⟩",
         "theorem fin {T : List (Ty 8)} {B : Int} {n : Nat} (h : B < co T) (hl : T.length = n) (ht : LB n ≤ 6 * (B + 1) - 7 * ((n : Int) * n) + 21 * n) : %s := by" % (ziel_n % "n"), "  rw [hl]; omega",
         "theorem low_set (T : List (Ty 8)) (h : Miss T) : ∀ i : Nat, i < 31 → T.length = 8 + i → %s" % (ziel_n % "(8 + i)")] + z + ["  | _ + 31, h, _ => absurd h (by omega)",
         "/-- the lower bound for all lists that miss a part of every cluster -/", "theorem low (T : List (Ty 8)) (h : Miss T) : %s := by" % ziel_, "  by_cases h1 : 8 ≤ T.length ∧ T.length < 39", "  · have := low_set T h (T.length - 8) (by omega) (by omega)", "    rwa [show 8 + (T.length - 8) = T.length by omega] at this", "  · exact low_far T h (by omega)", "end BookCrossing.K8"]
    schreibe("Low", s)
if __name__ == "__main__":
    ZIEL, art = os.path.join(sys.argv[1], "Small"), sys.argv[2]; lies_ = lambda p: pickle.load(open(p, "rb"))
    if art == "aussen": Z = lies_(sys.argv[3]); X = Index(sorted(set(int(kan[a]) for a in Z["D"]))); basis_datei(X); aussen_dateien(Z, X)
    elif art == "low": low_datei(lies_(sys.argv[3]), int(sys.argv[4]))
    else:
        Z = lies_(sys.argv[3]); ns = FAELLE[art]; Z["st"] = {n: Z["st"][n] for n in ns}; X = Index(Z["R"]); L = {}
        for x in sys.argv[4:]:
            n, fs = x.split(":"); d = {}
            for e in (e for f in fs.split(",") for e in lies_(f)):
                k = (int(e["r"]), int(e["p"])); u = umfang(e)
                if k not in d or u < d[k][0]: d[k] = (u, e)
            L[int(n)] = [e for _, e in d.values()]
        F = Fall(art, Z, X, L, "Tables of the certificate for " + woerter(ns)); F.alles(); print(art, {n: len(v) for n, v in L.items()}, "Listen,", sum(len(v) for v in L.values()), "Loesungen")
