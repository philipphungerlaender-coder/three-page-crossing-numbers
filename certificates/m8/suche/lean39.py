"""Erzeugt den Ordner BookCrossing/K8 aus zwei exakten Zertifikaten: RA fuer lange Listen (und kurze), RB fuer Listen mit 37 bis 44 Typen.  Aufruf: lean39.py lang.pkl kurz.pkl Zielordner"""
import sys, os, pickle, shutil, re
HIER = os.path.dirname(os.path.abspath(__file__))
import numpy as np
from lean8n import gepackt, hexz
from basis import *
from grenzen import grenzen, r8
RA, RB = (pickle.load(open(p, "rb")) for p in sys.argv[1:3]); Z = sys.argv[3]; os.makedirs(Z, exist_ok=True)
def schreibe(name, t): open(os.path.join(Z, name), "w").write(t)
def masse(R):
    v = R["bits"]; o = 2 ** (v - 1); Kb = R["V"].shape[1]; J = 6 * 2 * Kb * m; w = R["w"]; Zm = R["M"] * m * m + 2 * o * J * 2 ** v; H = max([N * Zm for N, e, l in R["sup"]] + [N * (J * o * o + l) + 2 * e * R["u"] * 2 ** w for N, e, l in R["sup"]] + [Zm, J * 4 ** v]); return dict(c=int(H).bit_length(), v=v, w=w, Kb=Kb, J=J, o=o)
def daten(R, name, f, q, text):
    D = masse(R); V = R["V"]; REPS = np.flatnonzero(kan == np.arange(n3)); qt = R["qt"][np.searchsorted(REPS, kan)]
    s = ["import BookCrossing.Cyclic.FullRow", "/-! %s: %d functions on the types, one table for every gap, with %d bits for every page function. The numbers of the table `%s` belong to the diagonal. -/" % (text, D["Kb"], D["v"], q), "namespace BookCrossing.K8", ""]
    for k in range(D["Kb"]): s.append("def %s%d : Nat → Nat" % (f, k)); s += ["  | %s => %s" % (str(g) if g < m - 1 else "_", hexz(gepackt(V[g * n3:(g + 1) * n3, k] + D["o"], D["v"]))) for g in range(m)]
    s += ["def %s : Nat := %s" % (q, hexz(gepackt(qt, D["w"]))), "end BookCrossing.K8"]; schreibe(name, "\n".join(s) + "\n"); print(name, os.path.getsize(os.path.join(Z, name)), D); return D
DA, DB = daten(RA, "Data1.lean", "fn", "qs", "Tables of the certificate for long lists"), daten(RB, "Data2.lean", "gn", "rs", "Tables of the certificate for lists with 37 to 44 types")
laengen = lambda R: ", ".join(str(N // 2 + 1) for N, e, l in R["sup"] if e)
def fc(name, R, D, f, q): return '''noncomputable def %s : FC where
  k := 5
  c := %d
  v := %d
  M := %d
  mu := %d
  fam := [%s]
  u := %d
  w := %d
  qt := wide3 %d %d 8 0 %s
  opt := opt
  sup := [%s]
''' % (name, D["c"], D["v"], R["M"], R["mu"][0], ", ".join("w1 %d %d %s%d, w2 %d %d %s%d" % (D["v"], D["c"] + 1, f, k, D["v"], D["c"] + 1, f, k) for k in range(D["Kb"])), R["u"], D["w"], D["w"], D["c"] + 1, q, ", ".join("(%d, %d, %d)" % s for s in R["sup"]))
schreibe("Cert.lean", '''import BookCrossing.K8.Data1
import BookCrossing.K8.Data2
import BookCrossing.K8.Opt
import BookCrossing.Cyclic.Reverse
import BookCrossing.Cyclic.FullBound
/-!
The two certificates for `m = 8`. The functions of `Data1.lean` and `Data2.lean` are used together with their reflections, in all rotations and with all permutations of the pages.
They give lower bounds for lists of types without a good triple: `C8` contains one inequality for `n → ∞` and inequalities for the lengths %s,
and `D8` contains inequalities for the lengths %s.
-/
namespace BookCrossing.K8
open BookCrossing BookCrossing.Cyclic
/-- the tables of a function with values of `v` bits, as digits of `b` bits -/
noncomputable def w1 (v b : Nat) (t : Nat → Nat) (g : Nat) : Nat := wide3 v b 8 0 (t g)
/-- the tables of the reflected function -/
noncomputable def w2 (v b : Nat) (t : Nat → Nat) (g : Nat) : Nat := wide3 v b 8 0 (rev3 v 8 (t (Nat.mod (Nat.sub 8 g) 8)))
%s%send BookCrossing.K8
''' % (laengen(RA), laengen(RB), fc("C8", RA, DA, "fn", "qs"), fc("D8", RB, DB, "gn", "rs")))
schreibe("Facts.lean", '''import BookCrossing.K8.Cert
/-! Small facts about the certificates for `m = 8`. -/
namespace BookCrossing.K8
open BookCrossing BookCrossing.Cyclic
set_option Elab.async false

''' + "".join('''theorem cap%s : %s.Cap where
''' % (x, x) + "".join("  %s := by decide +kernel\n" % f for f in ("v0", "vb", "wb", "n1", "n2", "n3", "n4", "n5")) + '''theorem facts%s : %s.Facts where
  k2 := by decide +kernel
  cap := cap%s
''' % (x, x, x) + "".join("  %s := by decide +kernel\n" % f for f in ("geo", "q1", "q2", "closed", "opt", "mask")) for x in ("C8", "D8")) + "end BookCrossing.K8\n")
pat = [0, 1, 3, 4, 5]; ZR = 6; NZ = 72 // ZR
for x, y in (("C", "c"), ("D", "d")):
    for d in range(5):
        for p in pat: schreibe("%s_%d_%d.lean" % (x, d, p), "import BookCrossing.K8.Cert\nnamespace BookCrossing.K8\nset_option Elab.async false\n" + "".join("theorem %s_%d_%d : %s8.blkT %d %d = true := by decide +kernel\n" % (y, d, 27 * p + a, x, d, 27 * p + a) for a in range(27)) + "end BookCrossing.K8\n")
        schreibe("%s_rows_%d.lean" % (x, d), "import BookCrossing.K8.Cert\nnamespace BookCrossing.K8\nset_option Elab.async false\n" + "".join("theorem %sr_%d_%d : ((opt.drop %d).take %d).all (fun e => %s8.rowO %d e.c) = true := by decide +kernel\n" % (y, d, i, ZR * i, ZR, x, d) for i in range(NZ)) + "end BookCrossing.K8\n")
imp = "".join("import BookCrossing.K8.%s_%d_%d\n" % (x, d, p) for x in "CD" for d in range(5) for p in pat) + "".join("import BookCrossing.K8.%s_rows_%d\n" % (x, d) for x in "CD" for d in range(5))
schreibe("Tests.lean", "import BookCrossing.K8.Facts\n" + imp + '''/-! All tests of the two certificates. -/
namespace BookCrossing.K8
open BookCrossing BookCrossing.Check BookCrossing.Cyclic

theorem split_opt (p : Opt → Bool) %s :
    ∀ e, e ∈ opt → p e = true := by
  intro e he
  have h : opt = %s := rfl
  rw [h] at he
  simp only [List.mem_append] at he
  rcases he with %s
  %s
theorem five (P : Nat → Prop) (h0 : ∀ a, a < 27 → P (0 * 27 + a)) (h1 : ∀ a, a < 27 → P (1 * 27 + a)) (h3 : ∀ a, a < 27 → P (3 * 27 + a)) (h4 : ∀ a, a < 27 → P (4 * 27 + a)) (h5 : ∀ a, a < 27 → P (5 * 27 + a)) :
    ∀ p, p ∈ [0, 1, 3, 4, 5] → ∀ a, a < 27 → P (p * 27 + a) := by
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl
  · exact h0
  · exact h1
  · exact h3
  · exact h4
  · exact h5
theorem all27 (P : Nat → Prop) %s : ∀ a, a < 27 → P a
  %s
  | _ + 27, h => absurd h (by omega)
''' % (" ".join("(h%d : ((opt.drop %d).take %d).all p = true)" % (i, ZR * i, ZR) for i in range(NZ)), " ++ (".join("(opt.drop %d).take %d" % (ZR * i, ZR) for i in range(NZ)) + ")" * (NZ - 1), " | ".join("h" for i in range(NZ)), "\n  ".join("· exact List.all_eq_true.mp h%d e h" % i for i in range(NZ)), " ".join("(h%d : P %d)" % (i, i) for i in range(27)), " ".join("| %d, _ => h%d" % (i, i) for i in range(27))) + "".join("".join('''theorem tests%s%d : %s8.Tests %d where
  blocks := five (fun a => %s8.blkT %d a = true)%s
  rows := split_opt (fun e => %s8.rowO %d e.c) %s
''' % (x, d, x, d, x, d, "".join("\n    (all27 _ %s)" % " ".join("%s_%d_%d" % (y, d, 27 * p + a) for a in range(27)) for p in pat), x, d, " ".join("%sr_%d_%d" % (y, d, i) for i in range(NZ))) for d in range(5)) + '''theorem tests%s (d : Nat) (h : 2 * d ≤ %s8.m) : %s8.Tests d := by
  have h' : 2 * d ≤ 8 := h
  match d, h' with
%s''' % (x, x, x, "".join("  | %d, _ => exact tests%s%d\n" % (d, x, d) for d in range(5))) for x, y in (("C", "c"), ("D", "d"))) + "end BookCrossing.K8\n")
# ---------- Zahlen ----------
N1 = RA["sup"][1][0]; gr = N1 // 2 + 1; LA = {n: grenzen(RA, n) if n else 0 for n in range(0, 4000)}; rest = min(LA[n] for n in range(gr, 4000)); LB_ = {n: grenzen(RB, n) if n else 0 for n in range(0, gr)}; wahl = {n: ("D" if LB_[n] > LA[n] and 37 <= n < 45 else "C") for n in range(gr)}; tab = [LB_[n] if wahl[n] == "D" else LA[n] for n in range(gr)]
LB = lambda n: tab[n] if n < gr else rest; print("ab", gr, "gilt 6E >=", rest, "Tabelle", {n: (LA[n], LB_[n]) for n in range(30, gr)})
def schwelle():
    for n1 in range(24, 100):
        if all(LB(j) + 12 * max(0, -(-(n1 - j) // 3)) >= r8(j) - 11 for j in range(0, 400)) and all(LB(j) >= r8(j) - 11 for j in range(n1, 400)): return n1
n1 = schwelle(); print("genau ab", n1, "kleinster Wert", min(tab)); C0 = -min(tab); L0_, M = RA["sup"][0][2], RA["M"]; al = 12 * L0_ - 28 * M; be = 84 * M + 6 * (N1 * RA["sup"][1][2] - (2 + N1) * L0_)
def ineqs(name, x, R): S = R["sup"]; return '''/-- the inequalities of the certificate `%s8` -/
theorem %s (T : List (Ty 8)) (h : Miss T) : ∃ Q : Int, 0 ≤ Q ∧ Q ≤ %d * T.length''' % (x, name, R["u"] * 2 ** R["w"]) + "".join(''' ∧
    %d * (%d * ((T.length : Int) * T.length - T.length)) + (2 * (%d * ((T.length : Int) - 1)) - %d) * Q ≤ 2 * (%d * (%d * co T))''' % (N, l, e, N, N, R["M"]) for N, e, l in S) + ''' := by
  have key := fun s hs => FC.list_bound facts%s8 tests%s T (om_nonneg T h) (s := s) hs
  refine ⟨lsum (FC.qq %s8) T, ?_, ?_, %s⟩
  · exact FC.qsum_nonneg (C := %s8) T
  · exact FC.qsum_le (C := %s8) T
''' % (x, x, x, ", ".join("?_" for _ in S), x, x) + "".join("  · exact key (%d, %d, %d) (by simp [%s8])\n" % (*s, x) for s in S)
def einzeln(name, ine, x, R, ns):
    k = len(R["sup"]); hs = " ".join("h%d" % i for i in range(k)); s = '''/-- lists with `n` elements -/
theorem %s (T : List (Ty 8)) (h : Miss T) : ∀ n : Nat, %sn < %d → T.length = n → LB n ≤ 6 * co T - 7 * ((T.length : Int) * T.length) + 21 * T.length := by
  obtain ⟨Q, hQ, hQ', %s⟩ := %s T h
  intro n %shn e
  rw [e] at hQ' %s ⊢
  clear e
  generalize co T = c at *
''' % (name, "%d ≤ n → " % ns[0] if ns[0] else "", ns[-1] + 1, ", ".join("h%d" % i for i in range(k)), ine, "h37 " if ns[0] else "", hs)
    if ns[0]: s += "  obtain ⟨i, rfl⟩ : ∃ i, n = %d + i := ⟨n - %d, by omega⟩\n  match i, hn with\n" % (ns[0], ns[0]) + "".join("  | %d, _ => show (%d : Int) ≤ _; simp only [Int.natCast_add, Int.cast_ofNat_Int] at *; omega\n" % (n - ns[0], tab[n]) for n in ns) + "  | _ + %d, hn => exact absurd hn (by omega)\n" % len(ns)
    else: s += "  match n, hn with\n" + "".join("  | %d, _ => show (%d : Int) ≤ _; omega\n" % (n, tab[n]) for n in ns) + "  | _ + %d, hn => exact absurd hn (by omega)\n" % len(ns)
    return s
low = '''import BookCrossing.K8.Tests
import BookCrossing.K8.Remove
/-! Lower bounds for lists of types that miss a part of every cluster. The numbers follow from the inequalities of the certificates for two neighbouring lengths. -/
namespace BookCrossing.K8
open BookCrossing BookCrossing.Check BookCrossing.Cyclic

theorem om_nonneg {C : FC} (hC : C.k = 5) : True := trivial
''' 
low = low.replace("theorem om_nonneg {C : FC} (hC : C.k = 5) : True := trivial\n", '''/-- the cluster term of a list that misses a part of every cluster is not negative -/
theorem om_nonneg (T : List (Ty 8)) (h : Miss T) : 0 ≤ dsum (wcl 48 (cno opt) (par opt)) T := dsum_wcl _ _ T 48 fun c hc => by
  obtain ⟨p, hp, hq⟩ := h c hc
  refine ⟨p, hp, fun x hx e => ⟨hq x hx e, ?_⟩⟩
  have e : cno opt x = c := e
  show par opt x < 3
  cases h1 : get opt (code 8 (rel x)) with
  | none => rw [cno_none h1] at e; omega
  | some e' => rw [(cno_some h1).2]; exact (opt_base e' (get_some h1).1).2.2.1
''') + ineqs("ineqsC", "C", RA) + ineqs("ineqsD", "D", RB) + '''/-- lower bounds for `6 c - 7 n² + 21 n` for `n < %d` -/
def tab : List Int := [%s]
def LB (n : Nat) : Int := tab.getD n (%d)
/-- all lists with %d elements or more -/
theorem low_large (T : List (Ty 8)) (h : Miss T) (hn : %d ≤ T.length) : 7 * ((T.length : Int) * T.length) - 21 * T.length + %s ≤ 6 * co T := by
  obtain ⟨Q, _, _, h0, h1, _⟩ := ineqsC T h
  generalize co T = c at *
  have hn' : (%d : Int) ≤ T.length := by omega
  generalize (T.length : Int) = n at *
  -- eliminate `Q`
  have hD : 0 ≤ 2 * (n - 1) - %d := by omega
  have a0 := Int.mul_le_mul_of_nonneg_left h0 hD
  have e : (n - 1) * (((2 * (n - 1) - %d) * %d + %d * %d) * n) ≤ (n - 1) * (4 * %d * c) := by grind
  have a1 := Int.le_of_mul_le_mul_left e (by omega)
  have a2 := mul_self_nonneg (2 * %d * n + %s)
  have e1 : ((2 * (n - 1) - %d) * %d + %d * %d) * n = 2 * %d * (n * n) + (%d * %d - %d * %d) * n := by grind
  have e2 : (2 * %d * n + %s) * (2 * %d * n + %s) = 4 * %d * %d * (n * n) + 4 * %d * %s * n + %s * %s := by grind
  rw [e1] at a1
  rw [e2] at a2
  generalize n * n = q at *
  omega
''' % (gr, ", ".join("%d" % x for x in tab), rest, gr, gr, "(%d)" % rest, gr, N1, N1, L0_, N1, RA["sup"][1][2], M, al, "(%d)" % be, N1, L0_, N1, RA["sup"][1][2], L0_, N1, RA["sup"][1][2], 2 + N1, L0_, al, "(%d)" % be, al, "(%d)" % be, al, al, al, "(%d)" % be, "(%d)" % be, "(%d)" % be)
kurz_, mitte, lang = [n for n in range(gr) if n < 37], list(range(37, 45)), [45, 46]; assert all(wahl[n] == "C" for n in kurz_ + lang)
tb = {n: tab[n] for n in range(gr)}
def einzelnC(ns_, nm, unten):
    return einzeln(nm, "ineqsC", "C", RA, ns_)
low += einzeln("low_short", "ineqsC", "C", RA, kurz_) + einzeln("low_middle", "ineqsD", "D", RB, mitte) + einzeln("low_long", "ineqsC", "C", RA, lang) + '''theorem LB_large {n : Nat} (h : %d ≤ n) : LB n = %d := by
  unfold LB; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by show tab.length ≤ _; have : tab.length = %d := rfl; omega)]; rfl
theorem low (T : List (Ty 8)) (h : Miss T) : LB T.length ≤ 6 * co T - 7 * ((T.length : Int) * T.length) + 21 * T.length := by
  by_cases h1 : T.length < 37
  · exact low_short T h _ h1 rfl
  by_cases h2 : T.length < 45
  · exact low_middle T h _ (by omega) h2 rfl
  by_cases h3 : T.length < %d
  · exact low_long T h _ (by omega) h3 rfl
  · have h4 := low_large T h (by omega)
    rw [LB_large (by omega)]; omega
end BookCrossing.K8
''' % (gr, rest, gr, gr)
schreibe("Low.lean", low)
t = open(os.path.join(HIER, "Lower39.tmpl")).read().replace("@GR@", str(gr)).replace("@MIN@", str(C0)).replace("@N1@", str(n1)); schreibe("Lower.lean", t)
mn = open(os.path.join(HIER, "Main39.tmpl")).read(); mn = mn.replace("(7 n² - 21 n - 300) / 6", "(7 n² - 21 n - %d) / 6" % C0).replace("21 * n + 300", "21 * n + %d" % C0).replace("n ≥ 198", "n ≥ %d" % n1).replace("198 ≤ n", "%d ≤ n" % n1).replace("321", str(C0 + 21)); schreibe("Main.lean", mn)
