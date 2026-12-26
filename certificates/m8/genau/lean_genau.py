"""Schreibt die Lean-Dateien zum genauen Wert fuer m = 8 und grosse n: Short, Near1-4, Diag_*, Exact/Data, Facts, Forms*, Run*, Parts.
Aufruf: python3 lean_genau.py <Zielordner BookCrossing/K8>   (vorher g++ -O3 -o gew8 gew8.cpp; liest liste.npz, gefaltet.npz, produkte.json, zert27.json)"""
import numpy as np, json, sys, os, subprocess
ziel = sys.argv[1]; Z = os.path.join(ziel, "Exact"); os.makedirs(Z, exist_ok=True); z = np.load('liste.npz'); g, f, C = z['g'].astype(int), z['f'].astype(int), z['C'].astype(int); y = np.load('gefaltet.npz'); ids, phi = y['ids'], y['phi']; N = len(ids)
D0 = C[np.ix_(ids, ids)]
ordn = np.argsort(np.exp(-D0 / 2.0).sum(1), kind="stable"); D = D0[np.ix_(ordn, ordn)]; neu = np.empty(N, int); neu[ordn] = np.arange(N)   # neue Nummer des Typs i der gefalteten Liste
pos = {int(t): i for i, t in enumerate(ids)}; folge = np.lexsort((f, g)); ix = [int(neu[pos[int(phi[i])]]) for i in folge]; assert (D[np.ix_(ix, ix)] <= C[np.ix_(folge, folge)]).all(); assert (D == D.T).all() and D.max() <= 18
def pk(v): return sum(int(x) << (9 * i) for i, x in enumerate(v))
def tab(N):
    for p in range(N, 5000):
        r = [pow(2, 9 * s + 8, p) for s in range(N)]
        if len(set(r)) == N: return p, sum(s << (8 * x) for s, x in enumerate(r))
p, TB = tab(N); O = pk([1] * N); Rm = sum(pk(D[t]) << (9 * N * t) for t in range(N)); E = pk(255 + np.diag(D)); PR = [[sorted(int(neu[t]) for t in s) for s in q] for q in json.load(open('produkte.json'))]
def lst(xs, je=24, ein="  "): xs = [str(x) for x in xs]; return "[" + (",\n" + ein).join(", ".join(xs[i:i + je]) for i in range(0, len(xs), je)) + "]"
KOPF = "/-! Created by `certificates/m8/genau/lean_genau.py`. -/\n"; NS = "namespace BookCrossing.K8.Exact\nopen BookCrossing.Finite\n"
R = [(int(f[i]), int(g[i])) for i in range(12)]
open(os.path.join(ziel, "Short.lean"), "w").write(f'''import BookCrossing.Cyclic.Local
/-!
The short list for `m = 8`, computed by a program: in a long list of types with the least number of crossings all types belong to this list, up to a rotation and a permutation of the pages.

* `reps`: twelve optimal page functions with the distances of their gaps from a common gap.
* `F`: the {len(g)} types of the list, each with the distance of its gap from this gap and the index of its page function.
-/
namespace BookCrossing.K8
open BookCrossing.Cyclic

def reps : List (Nat × Nat) := {lst([f"({a}, {b})" for a, b in R], 6)}
def F : List Ent := {lst([f"⟨{g[i]}, {f[i]}, []⟩" for i in folge], 12)}
end BookCrossing.K8
''')
open(os.path.join(Z, "Data.lean"), "w").write("import BookCrossing.Finite.Sound\n" + KOPF + NS + f'''/-- the costs of the {N} types that remain from the short list: rows of a matrix, with digits of 9 bits -/
def Rm : Nat := {Rm:#x}
def A : Mat := ⟨{N}, Rm⟩
/-- index of every type of the short list among the {N} types -/
def ix : List Nat := {lst(ix)}
def w : Nat := {9 * N}
def p : Nat := {p}
def TB : Nat := {TB:#x}
def O : Nat := {O:#x}
def H : Nat := {256 * O:#x}
def M : Nat := {2 ** (9 * N) - 1:#x}
def E : Nat := {E:#x}
''' + "".join(f"/-- three lists of types; one type of each list can be removed together -/\ndef X{i + 1} : List Nat := {q[0]}\ndef Y{i + 1} : List Nat := {q[1]}\ndef Z{i + 1} : List Nat := {q[2]}\n" for i, q in enumerate(PR)) + "end BookCrossing.K8.Exact\n")
print("Typen", len(g), "->", N, "p", p, "groesste Kosten", D.max())
# Formen
if True:
    ZE = json.load(open('zert27.json')); nam = "XYZ"
    for a in range(3):
        s = "import BookCrossing.K8.Exact.Facts\nimport BookCrossing.Finite.Bound8\n" + f"/-! Quadratic forms for all lists without a type from `{nam[a]}1`. Created by `certificates/m8/genau/lean_genau.py`. -/\n" + NS + "set_option Elab.async false\n"
        for b in range(3):
            for c in range(3):
                q = ZE[str(9 * a + 3 * b + c)]; n_ = f"{nam[a]}{nam[b]}{nam[c]}".lower(); S = [int(neu[t]) for t in q["S"]]; U = np.array(q["U"]); r = U.shape[1]; o = 1
                while o <= np.abs(U).max(): o *= 2
                DD = D[np.ix_(S, S)]; W = np.array(q["W"]); EE = q["E"]; G = U @ U.T; assert (2 * G + W[:, None] + W[None] + 14 * EE <= 6 * EE * DD).all() and (np.diag(G) <= 14 * EE + 10 * W).all() and (np.diag(G) < 15 * EE + 9 * W).all() and (3 * np.diag(G) < 46 * EE + 24 * W).all()
                od = np.argsort(S); s += f"def Q{n_} : QF := ⟨{EE}, {[1] * r}, [\n" + ",\n".join(f"  ⟨{S[i]}, {W[i]}, {U[i].tolist()}⟩" for i in od) + f"]⟩\ntheorem {n_} : Leaf A ({nam[a]}1 ++ ({nam[b]}2 ++ {nam[c]}3)) := leaf_of (Q := Q{n_}) (o := {o}) par (by decide +kernel) (by decide +kernel)\n"
        open(os.path.join(Z, f"Forms{nam[a]}.lean"), "w").write(s + "end BookCrossing.K8.Exact\n")
# Suche
open('ord145.bin', 'wb').write(np.array([N], dtype=np.int32).tobytes() + D.astype(np.int32).tobytes())
def teile(B, grenze):
    a = np.array([[int(x) for x in l.split()] for l in subprocess.run(["./gew8", "ord145.bin"] + [str(b) for b in B], capture_output=True, text=True).stdout.split("\n") if l]); W = np.zeros((N, N), int); W[a[:, 0], a[:, 1]] = a[:, 2]; ch, akt, s = [], [], 0
    for t in range(N):
        q = W[t].sum()
        if q <= grenze:
            if s + q > grenze: ch.append(akt); akt, s = [], 0
            akt.append((t, 0, N)); s += q
        else:
            if akt: ch.append(akt); akt, s = [], 0
            lo, q = 0, 0
            for u in range(N):
                if q + W[t, u] > grenze and u > lo: ch.append([(t, lo, u)]); lo, q = u, 0
                q += W[t, u]
            akt, s = [(t, lo, N)], q
    if akt: ch.append(akt)
    return ch, W
gr = 40000; ch, W = teile([1, 4, 9, 16, 24, 34], gr); print("Mengen", W.sum(), "Teile", len(ch), "groesster", max(sum(int(W[t, a:b].sum()) for t, a, b in c) for c in ch)); arg = "w p TB O H M Rm E 32 47 34 1 [4, 9, 16, 24]"; je = 6; mods = []
for i in range(0, len(ch), je):
    mod = f"Run{i // je}"; mods.append(mod); s = "import BookCrossing.K8.Exact.Data\n" + KOPF + NS + "set_option Elab.async false\n"
    for k in range(i, min(i + je, len(ch))): s += f"theorem r{k} : parts {arg} [{', '.join(f'({a}, {b}, {c})' for a, b, c in ch[k])}] = true := by decide +kernel\n"
    open(os.path.join(Z, mod + ".lean"), "w").write(s + "end BookCrossing.K8.Exact\n")
term = f"r{len(ch) - 1}"
for k in range(len(ch) - 2, -1, -1): term = f"parts_app r{k} ({term})"
L3 = " ++ (".join("[" + ", ".join(f"({a}, {b}, {c})" for a, b, c in c_) + "]" for c_ in ch) + ")" * (len(ch) - 1); alle = "[" + ", ".join(f"({t}, 0, {N})" for t in range(N)) + "]"
open(os.path.join(Z, "Parts.lean"), "w").write("import BookCrossing.Finite.Sets\n" + "".join(f"import BookCrossing.K8.Exact.{m}\n" for m in mods) + KOPF + NS + f'''attribute [local irreducible] parts
/-- pairs of a first element and a range for the second element -/
def list3 : List (Nat × Nat × Nat) :=
  {L3}
theorem all3 : parts {arg} list3 = true := by
  unfold list3
  exact {term}
end BookCrossing.K8.Exact
''')
open(os.path.join(Z, "Facts.lean"), "w").write("import BookCrossing.K8.Exact.Data\nimport BookCrossing.K8.Short\nimport BookCrossing.Finite.Bound8\nimport BookCrossing.Finite.Costs8\n/-! Small facts about the matrix of the costs, and the two short searches. -/\n" + NS + f'''set_option Elab.async false
def list0 : List (Nat × Nat × Nat) := (List.range {N}).map fun t => (t, 0, {N})
theorem par : Par A w O H M E := par_of (by decide +kernel)
theorem good1 : good7 A X1 Y1 Z1 = true := by decide +kernel
theorem good2 : good7 A X2 Y2 Z2 = true := by decide +kernel
theorem good3 : good7 A X3 Y3 Z3 = true := by decide +kernel
theorem red : red A 8 (F.zip ix) = true := by decide +kernel
theorem chain0 : chain {N} list0 0 0 = true := by decide +kernel
theorem all1 : parts w p TB O H M Rm E 0 4 1 0 [] list0 = true := by decide +kernel
theorem all2 : parts w p TB O H M Rm E 12 20 12 1 [3, 7] list0 = true := by decide +kernel
end BookCrossing.K8.Exact
''')
print("Run-Dateien", mods)
# Zeilen der zwoelf optimalen Typen und Diagonale
G = 4
for t in range(G):
    s = f'''import BookCrossing.K8.Data
import BookCrossing.K8.Short
import BookCrossing.Cyclic.WNear
/-! All types that have slack 0 with an optimal type are in the short list, part {t + 1}. -/
namespace BookCrossing.K8
open BookCrossing.Cyclic
set_option Elab.async false
'''
    for i in range(3 * t, 3 * t + 3):
        for e in range(9): s += f"theorem n{i}_{e} : Q8.near {R[i][0]} {R[i][1]} F {e} = true := by decide +kernel\n"
        s += f"theorem near{i} (d : Nat) (h : d ≤ 8) : Q8.near {R[i][0]} {R[i][1]} F d = true := by\n  match d, h with\n" + "".join(f"  | {e}, _ => exact n{i}_{e}\n" for e in range(9))
    open(os.path.join(ziel, f"Near{t + 1}.lean"), "w").write(s + "end BookCrossing.K8\n")
for x, y, w in [(0, 0, 0), (0, 0, 1), (0, 1, 0), (0, 1, 1), (0, 1, 2)]:
    c0 = x * 3 ** 7 + y * 3 ** 6 + w * 3 ** 5; nm = f"{x}{y}{w}"
    s = f'''import BookCrossing.K8.Data
import BookCrossing.K8.Short
import BookCrossing.Cyclic.WNear
/-! A type that is not optimal has positive slack with itself; the last three a-vertices are on the pages {x}, {y}, {w}. -/
namespace BookCrossing.K8
open BookCrossing.Cyclic
set_option Elab.async false
'''
    for i in range(3):
        for j in range(3): s += f"theorem e{nm}_{i}{j} : allI (Q8.diagT (reps.map Prod.fst)) 3 {c0 + 81 * i + 27 * j} = true := by decide +kernel\n"
        s += f"theorem e{nm}_{i} : allI (Q8.diagT (reps.map Prod.fst)) 4 {c0 + 81 * i} = true := allI_join e{nm}_{i}0 e{nm}_{i}1 e{nm}_{i}2\n"
    s += f"theorem diag_{nm} : allI (Q8.diagT (reps.map Prod.fst)) 5 {c0} = true := allI_join e{nm}_0 e{nm}_1 e{nm}_2\nend BookCrossing.K8\n"
    open(os.path.join(ziel, f"Diag_{nm}.lean"), "w").write(s)
