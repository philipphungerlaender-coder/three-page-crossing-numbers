import BookCrossing.K9.Data
import BookCrossing.K9.Opt
import BookCrossing.Cyclic.Fast
/-! Small facts about the certificate and the clusters for `m = 9`. -/
namespace BookCrossing.K9
open BookCrossing BookCrossing.Check BookCrossing.Cyclic

theorem cap (d : Nat) (h : 2 * d ≤ 9) : C9.cap d = true := by
  match d, h with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ => decide +kernel
theorem ok_rT : ∀ φ, φ ∈ C9.rT → C9.okFn φ := by unfold CC.okFn; decide +kernel
theorem ok_rS : ∀ φ, φ ∈ C9.rS → C9.okFn φ := by unfold CC.okFn; decide +kernel
theorem ok_kT : ∀ φ, φ ∈ C9.kT → C9.okTab φ.o (φ.lit 0) = true := by decide +kernel
theorem ok_kS : ∀ φ, φ ∈ C9.kS → C9.okTab φ.o (φ.lit 0) = true := by decide +kernel
theorem ok : C9.Ok := CC.ok_of ok_rT ok_rS ok_kT ok_kS
theorem geo : Geo 9 := by decide +kernel
theorem closed : C9.closed (opt.map Opt.c) = true := by decide +kernel
theorem closed2 : C9.closed (opt2.map Opt.c) = true := by decide +kernel
theorem optc_eq : optc = opt.map Opt.c := rfl

/-- the word that maps the part `j` of the cluster with the number `k` to the first part of the base cluster, and its inverse -/
def fwd (k j : Nat) : List Bool := fw.getD (3 * k + j) []
def bwd (k j : Nat) : List Bool := bw.getD (3 * k + j) []
theorem opt_base : ∀ e, e ∈ opt → e.g = 3 * e.p ∧ e.k < 2 ∧ e.p < 3 ∧ ∀ j, j < 3 → code 9 (fun i => act (fwd e.k j) (uncode e.c i)) ∈ base.getD ((e.p + 3 - j) % 3) [] := by decide +kernel
theorem bwd_fwd : ∀ k, k < 2 → ∀ j, j < 3 → ∀ x, x < 3 → act (bwd k j) (act (fwd k j) x) = x := by decide +kernel
/-- the types of the first part of the base cluster come from the part `j` of the cluster `k` -/
def isPart (o : Option Opt) (k j : Nat) : Bool := match o with
  | some e => and (Nat.beq e.g (3 * j)) (and (Nat.beq e.k k) (Nat.beq e.p j))
  | none => false
theorem base_part : ∀ k, k < 2 → ∀ j, j < 3 → ∀ b, b ∈ base.getD 0 [] → isPart (get opt (code 9 fun i => act (bwd k j) (uncode b i))) k j = true := by decide +kernel
/-- the smaller clusters belong to the clusters with the same numbers -/
theorem opt2_opt : ∀ e, e ∈ opt2 → e.c ∈ opt.map Opt.c ∧ e.g < 9 ∧ e.k < 6 ∧ e.p < 3 ∧ isPart (get opt e.c) e.k e.p = true ∧ e.g = 3 * e.p := by decide +kernel
end BookCrossing.K9
