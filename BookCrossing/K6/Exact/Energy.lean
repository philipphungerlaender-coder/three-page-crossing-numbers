import BookCrossing.K6.Exact.Cost
import BookCrossing.Check.Drawing
/-! The energy of a list of `n` types: its total cost minus `n (n - 3) / 2`. A new element `s` changes it by 1 plus the sum of `cost - 1` over all pairs with `s`. -/
namespace BookCrossing.K6.Exact
open BookCrossing

theorem lsum_perm {ι : Type} (F : ι → Int) {L L' : List ι} (h : L.Perm L') : lsum F L = lsum F L' := by
  induction h with
  | nil => rfl
  | cons x _ ih => simp only [lsum, ih]
  | swap x y l => simp only [lsum]; omega
  | trans _ _ ih1 ih2 => rw [ih1, ih2]
theorem pairs_append {ι : Type} (F : ι → ι → Int) (B : List ι) : ∀ A, pairs F (A ++ B) = pairs F A + pairs F B + lsum (fun a => lsum (F a) B) A
  | [] => by simp [pairs, lsum]
  | a :: A => by simp only [List.cons_append, pairs, lsum, lsum_append, pairs_append F B A]; omega
theorem pairs_perm {ι : Type} (F : ι → ι → Int) (sym : ∀ x y, F x y = F y x) {L L' : List ι} (h : L.Perm L') : pairs F L = pairs F L' := by
  induction h with
  | nil => rfl
  | cons x h ih => simp only [pairs, ih, lsum_perm _ h]
  | swap x y l => simp only [pairs, lsum, sym x y]; omega
  | trans _ _ ih1 ih2 => rw [ih1, ih2]

/-- cost minus 1 -/
def Fd (t s : Nat) : Int := (D t s : Int) - 1
theorem Fd_symm (t s : Nat) : Fd t s = Fd s t := by unfold Fd; rw [D_symm]
/-- the energy, as a sum over pairs and elements -/
def en (T : List Nat) : Int := pairs Fd T + T.length
theorem en_nil : en [] = 0 := rfl
theorem en_perm {T T' : List Nat} (h : T.Perm T') : en T = en T' := by unfold en; rw [pairs_perm Fd Fd_symm h, h.length_eq]
theorem en_cons (s : Nat) (T : List Nat) : en (s :: T) = en T + 1 + lsum (Fd s) T := by
  unfold en; simp only [pairs, List.length_cons]; omega
theorem en_append (A B : List Nat) : en (A ++ B) = en A + en B + lsum (fun a => lsum (Fd a) B) A := by
  unfold en; rw [pairs_append, List.length_append]; omega
theorem en_single (x : Nat) : en [x] = 1 := by rw [en_cons, en_nil]; rfl

/-- the energy is the total cost minus `n (n - 3) / 2` -/
theorem en_cost (T : List Nat) : 2 * pairs (fun x y => (D x y : Int)) T = 2 * en T + T.length * (T.length - 3) := by
  have h : ∀ L : List Nat, 2 * pairs Fd L = 2 * pairs (fun x y => (D x y : Int)) L - L.length * (L.length - 1) := by
    intro L
    induction L with
    | nil => rfl
    | cons a L ih =>
      have e : lsum (Fd a) L = lsum (fun y => (D a y : Int)) L - L.length := by
        have h1 := lsum_add (fun y => (D a y : Int)) (fun _ => -1) L
        have h2 := lsum_const (ι := Nat) (-1) L
        have h3 : lsum (Fd a) L = lsum (fun y => (D a y : Int) + -1) L := lsum_ext (fun y => by unfold Fd; omega) L
        rw [h3, h1, h2]; omega
      simp only [pairs, List.length_cons, e]
      have h4 : ((L.length + 1 : Nat) : Int) * (((L.length + 1 : Nat) : Int) - 1) = L.length * (L.length - 1) + 2 * L.length := by grind
      rw [h4]; omega
  have h1 := h T
  unfold en
  have h2 : (T.length : Int) * (T.length - 1) = T.length * (T.length - 3) + 2 * T.length := by grind
  omega

/-- cost of the element `r` with the other elements of `T`, minus their number -/
def dg (T : List Nat) (r : Nat) : Int := lsum (Fd r) T - Fd r r
theorem dg_perm {T T' : List Nat} (h : T.Perm T') (r : Nat) : dg T r = dg T' r := by unfold dg; rw [lsum_perm _ h]
theorem en_dg (r : Nat) (T : List Nat) : en (r :: T) = en T + 1 + dg (r :: T) r := by
  rw [en_cons]; unfold dg; simp only [lsum]; omega
/-- the sum over all elements of `R` as elements of `R ++ P` -/
theorem sum_dg (R P : List Nat) : lsum (dg (R ++ P)) R = 2 * (en R - R.length) + (en (R ++ P) - en R - en P) := by
  have h1 : lsum (dg (R ++ P)) R = lsum (fun a => lsum (Fd a) R) R + lsum (fun a => lsum (Fd a) P) R - lsum (fun a => Fd a a) R := by
    have e : lsum (dg (R ++ P)) R = lsum (fun a => (lsum (Fd a) R + lsum (Fd a) P) + -1 * Fd a a) R := lsum_ext (fun a => by unfold dg; rw [lsum_append]; omega) R
    rw [e, lsum_add, lsum_add, lsum_smul]; omega
  have h2 : dsum Fd R = 2 * pairs Fd R + lsum (fun a => Fd a a) R := dsum_eq_pairs Fd Fd_symm R
  have h3 : dsum Fd R = lsum (fun a => lsum (Fd a) R) R := rfl
  have h4 := en_append R P
  have h5 : en R = pairs Fd R + R.length := rfl
  omega

/-- Averaging: some element of `R` can be removed from `R ++ P` such that the energy stays at most 1. -/
theorem exists_removal (R P : List Nat) (h : ((R.length : Int) - 1) * en (R ++ P) - R.length < en R - en P) : ∃ r, r ∈ R ∧ en (R ++ P) - 1 - dg (R ++ P) r ≤ 1 := by
  apply Classical.byContradiction; intro hn
  have h3 : ∀ r, r ∈ R → dg (R ++ P) r ≤ en (R ++ P) - 3 := by
    intro r hr
    apply Classical.byContradiction; intro h4
    exact hn ⟨r, hr, by omega⟩
  have h4 := lsum_mono (L := R) (G := fun _ => en (R ++ P) - 3) h3
  rw [lsum_const, sum_dg] at h4
  have h6 : (en (R ++ P) - 3) * (R.length : Int) = ((R.length : Int) - 1) * en (R ++ P) + en (R ++ P) - 3 * R.length := by grind
  omega
/-- the case in which the energy of `P` is at most that of `R` -/
theorem removal_neg (R P : List Nat) (hR : R ≠ []) (h1 : en (R ++ P) ≤ 1) (h2 : en P ≤ en R) : ∃ r, r ∈ R ∧ en (R ++ P) - 1 - dg (R ++ P) r ≤ 1 := by
  apply exists_removal R P
  have h5 : 1 ≤ R.length := List.length_pos_iff.mpr hR
  have h7 : ((R.length : Int) - 1) * (1 - en (R ++ P)) ≥ 0 := Int.mul_nonneg (by omega) (by omega)
  have h8 : ((R.length : Int) - 1) * (1 - en (R ++ P)) = R.length - 1 - ((R.length : Int) - 1) * en (R ++ P) := by grind
  omega
/-- the case `P = []` -/
theorem removal_all (T : List Nat) (hT : 2 ≤ T.length) (h1 : en T ≤ 1) : ∃ r, r ∈ T ∧ en T - 1 - dg T r ≤ 1 := by
  have h := exists_removal T []
  rw [List.append_nil, en_nil] at h
  apply h
  have h7 : ((T.length : Int) - 2) * (1 - en T) ≥ 0 := Int.mul_nonneg (by omega) (by omega)
  have h8 : ((T.length : Int) - 2) * (1 - en T) = T.length - 2 - ((T.length : Int) - 1) * en T + en T := by grind
  omega
/-- the energy after an element is removed -/
theorem en_erase {T : List Nat} {r : Nat} (h : r ∈ T) : en (T.erase r) = en T - 1 - dg T r := by
  have h1 := List.perm_cons_erase h
  have h2 := en_dg r (T.erase r)
  rw [← en_perm h1, ← dg_perm h1] at h2; omega
end BookCrossing.K6.Exact
