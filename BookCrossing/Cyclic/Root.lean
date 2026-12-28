import BookCrossing.Cyclic.Mask
import BookCrossing.Cyclic.LocCheck
/-!
The slack of all pairs of a list of types has a small sum if the list has few crossings. So there is a type (the root) such that its slacks with all other types of the list have a small sum,
and all other types belong to the short list of the root.
-/
namespace BookCrossing.Cyclic
open BookCrossing BookCrossing.Check

/-- one of the elements has at most the average sum with all others -/
theorem exists_root {ι : Type} (S : ι → ι → Int) (sym : ∀ x y, S x y = S y x) (T : List ι) (hT : 0 < T.length) : ∃ x T', T.Perm (x :: T') ∧ (T.length : Int) * lsum (S x) T' ≤ 2 * pairs S T := by
  apply Classical.byContradiction
  intro h
  have h1 : ∀ x, x ∈ T → 2 * pairs S T + 1 ≤ (T.length : Int) * (lsum (S x) T + (-1) * S x x) := by
    intro x hx
    obtain ⟨T', p⟩ := perm_cons hx
    have h2 : ¬ (T.length : Int) * lsum (S x) T' ≤ 2 * pairs S T := fun h3 => h ⟨x, T', p, h3⟩
    rw [lsum_perm (S x) p]
    simp only [lsum]
    have e : S x x + lsum (S x) T' + (-1) * S x x = lsum (S x) T' := by omega
    rw [e]; omega
  have h2 := lsum_mono h1
  rw [lsum_const, lsum_smul, lsum_add (fun x => lsum (S x) T), lsum_smul] at h2
  have h3 := dsum_eq_pairs S sym T
  have h4 : lsum (fun x => lsum (S x) T) T = dsum S T := rfl
  rw [h4, h3] at h2
  have e : 2 * pairs S T + lsum (fun a => S a a) T + (-1) * lsum (fun a => S a a) T = 2 * pairs S T := by omega
  rw [e, Int.add_mul, Int.mul_comm (2 * pairs S T)] at h2
  omega

namespace FC
variable (C : FC)
/-- slack of the inequality `s` for two types -/
def Sl (s : Nat × Nat × Nat) (x y : Ty C.m) : Int := (s.1 : Int) * (C.M * (Ty.co x y : Int)) - ((s.1 : Int) * (s.2.2 + (P C x y + C.mu * Om C x y)) + s.2.1 * (qq C x + qq C y))
variable {C}
theorem Sl_symm (s : Nat × Nat × Nat) (x y : Ty C.m) : Sl C s x y = Sl C s y x := by
  unfold Sl Om; rw [Ty.co_symm, P_symm, wcl_symm, Int.add_comm (qq C x)]
theorem e0_mod (d : Nat) (f f' : Nat → Nat) : C.e0 (d % C.m) f f' = C.e0 d f f' := by
  unfold e0; apply lsum_ext; intro x
  rw [← val_mod x.1 (x.2 + d % C.m), Nat.add_mod_mod, val_mod]
theorem np_mod (d : Nat) : ∀ (qs : List Nat) (f f' : Nat → Nat), C.np (d % C.m) qs f f' = C.np d qs f f'
  | [], f, f' => e0_mod d f f'
  | q :: qs, f, f' => by simp only [np]; rw [e0_mod, np_mod d qs]
/-- the slack of two types in terms of their page functions; for the same gap the distance is 0 or `m` -/
theorem Sl_sl (hG : Geo C.m) (ho : ∀ e, e ∈ C.opt → e.g < C.m ∧ e.k < 6) (s : Nat × Nat × Nat) (x y : Ty C.m) :
    ∃ d, d ≤ C.m ∧ d % C.m = dist x y ∧ Sl C s x y = C.sl s d (rel x) (rel y) ((sgn C.opt C.m (dist x y) (code C.m (rel x)) (code C.m (rel y)) : Int) - 1) := by
  obtain ⟨d, h1, h2, h3⟩ := co_crel hG x y
  refine ⟨d, h1, h2, ?_⟩
  unfold Sl sl Om
  rw [wcl_sgn ho, h3, P_eq]
  have e : C.P0 (dist x y) (rel x) (rel y) = C.P0 d (rel x) (rel y) := by rw [← h2]; exact np_mod d path _ _
  rw [e]; rfl

/-- The sum of all slacks, if the inequality belongs to the length of the list. -/
theorem sum_Sl (T : List (Ty C.m)) (hT : 0 ≤ dsum (Om C) T) (hd : ∀ x, x ∈ T → P C x x + C.mu * Om C x x ≤ qq C x) (s : Nat × Nat × Nat) (hs : (s.1 : Int) = 2 * (s.2.1 * ((T.length : Int) - 1))) :
    2 * pairs (Sl C s) T ≤ 2 * (s.1 * (C.M * pairs (fun x y => (Ty.co x y : Int)) T)) - s.1 * (s.2.2 * ((T.length : Int) * T.length - T.length)) := by
  have e1 : pairs (fun x y : Ty C.m => (s.1 : Int) * (s.2.2 + (P C x y + C.mu * Om C x y)) + s.2.1 * (qq C x + qq C y)) T
      = s.1 * (pairs (fun _ _ => (s.2.2 : Int)) T + pairs (fun x y => P C x y + C.mu * Om C x y) T) + s.2.1 * (((T.length : Int) - 1) * lsum (qq C) T) := by
    rw [pairs_add (fun x y : Ty C.m => (s.1 : Int) * (s.2.2 + (P C x y + C.mu * Om C x y))), pairs_smul, pairs_smul, pairs_two, pairs_add (fun _ _ : Ty C.m => (s.2.2 : Int))]
  have e0 : pairs (Sl C s) T + pairs (fun x y : Ty C.m => (s.1 : Int) * (s.2.2 + (P C x y + C.mu * Om C x y)) + s.2.1 * (qq C x + qq C y)) T = s.1 * (C.M * pairs (fun x y => (Ty.co x y : Int)) T) := by
    rw [← pairs_add, ← pairs_smul, ← pairs_smul]
    have : (fun x y : Ty C.m => Sl C s x y + ((s.1 : Int) * (s.2.2 + (P C x y + C.mu * Om C x y)) + s.2.1 * (qq C x + qq C y))) = fun x y => (s.1 : Int) * (C.M * (Ty.co x y : Int)) := by
      funext x y; unfold Sl; omega
    rw [this]
  rw [e1] at e0
  have h2 := pairs_const (s.2.2 : Int) T
  have sym : ∀ x y : Ty C.m, P C x y + C.mu * Om C x y = P C y x + C.mu * Om C y x := fun x y => by unfold Om; rw [P_symm, wcl_symm]
  have h3 := dsum_eq_pairs (fun x y : Ty C.m => P C x y + C.mu * Om C x y) sym T
  rw [dsum_add (P C), dsum_smul] at h3
  have h4 := dsum_P (C := C) T
  have h5 : 0 ≤ (C.mu : Int) * dsum (Om C) T := Int.mul_nonneg (Int.natCast_nonneg _) hT
  have h6 := lsum_mono (L := T) hd
  generalize pairs (fun _ _ => (s.2.2 : Int)) T = A at *
  generalize pairs (fun x y : Ty C.m => P C x y + C.mu * Om C x y) T = B at *
  generalize lsum (fun x : Ty C.m => P C x x + C.mu * Om C x x) T = D at *
  generalize lsum (qq C) T = Q at *
  generalize pairs (fun x y : Ty C.m => (Ty.co x y : Int)) T = c at *
  generalize pairs (Sl C s) T = Z at *
  generalize (T.length : Int) = n at *
  have h7 : -Q ≤ 2 * B := by omega
  have h8 : (s.1 : Int) * -Q ≤ s.1 * (2 * B) := Int.mul_le_mul_of_nonneg_left h7 (Int.natCast_nonneg _)
  have e2 : (s.1 : Int) * (2 * B) = 2 * (s.1 * B) := by grind
  have e3 : (s.1 : Int) * (A + B) = s.1 * A + s.1 * B := Int.mul_add _ _ _
  have e4 : (s.1 : Int) * (s.2.2 * (n * n - n)) = 2 * (s.1 * A) := by rw [← h2]; grind
  have e5 : (s.1 : Int) * -Q = -(2 * (s.2.1 * ((n - 1) * Q))) := by rw [hs]; grind
  rw [e4]
  rw [e3] at e0
  rw [e2, e5] at h8
  omega
end FC
end BookCrossing.Cyclic
