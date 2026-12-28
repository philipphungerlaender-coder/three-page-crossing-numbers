import BookCrossing.Beyond.Windows
/-! All pages of a drawing of `K_{N,N}`: the edges that we keep and the vertices with too few edges. -/
namespace BookCrossing.Beyond
open BookCrossing.Every BookCrossing.Order

/-- a drawing of `K_{N,N}` with `k` pages: `β x` is the kind of the vertex at the position `x`, and `cl x y` is the page of the edge `x y` -/
structure Config (β : Nat → Nat) (cl : Nat → Nat → Nat) (k N : Nat) : Prop where
  le : ∀ x, β x ≤ 1
  per : ∀ x, β (x + 2 * N) = β x
  cnt : sumN (2 * N) β = N
  symm : ∀ x y, cl x y = cl y x
  col : ∀ x y, cl x y < k ↔ β x ≠ β y
/-- the edges on the page `c` -/
def page (cl : Nat → Nat → Nat) (N c x y : Nat) : Nat := if x < 2 * N ∧ y < 2 * N ∧ cl x y = c then 1 else 0
theorem ite_bool (P : Prop) [Decidable P] : (if P then 1 else 0) ≤ 1 := by split <;> omega
theorem X_mono {L : Nat} {F G : Nat → Nat → Nat} (h : ∀ x y, F x y ≤ G x y) : X F L ≤ X G L := by
  unfold X t4 t3
  exact sumN_le fun d _ => sumN_le fun c _ => t2_le fun a b _ _ => Nat.mul_le_mul (h a c) (h b d)

section
variable {β : Nat → Nat} {cl : Nat → Nat → Nat} {k N : Nat} (hK : Config β cl k N)
include hK
theorem page_page (c : Nat) : Page (2 * N) (page cl N c) where
  le x y := ite_bool _
  symm x y := by
    unfold page
    rw [hK.symm x y]
    by_cases h : x < 2 * N ∧ y < 2 * N ∧ cl y x = c
    · rw [ite_eq_left h, ite_eq_left ⟨h.2.1, h.1, h.2.2⟩]
    · rw [ite_eq_right h, ite_eq_right fun h' => h ⟨h'.2.1, h'.1, h'.2.2⟩]
  rng x y h := by
    unfold page at h
    split at h
    · rename_i h1; exact ⟨h1.1, h1.2.1⟩
    · omega
theorem page_kinds {c x y : Nat} (hc : c < k) (h : page cl N c x y = 1) : β x ≠ β y := by
  unfold page at h
  split at h
  · rename_i h1; exact (hK.col x y).1 (by omega)
  · omega
/-- Every edge lies on one page. -/
theorem pages_sum {x y : Nat} (hx : x < 2 * N) (hy : y < 2 * N) : (sumN k fun c => page cl N c x y) = ne01 β x y := by
  have h := sum_single (fun _ => 1) (cl x y) k
  refine Eq.trans (sumN_congr fun c _ => ?_) (h.trans ?_)
  · unfold page
    by_cases c1 : cl x y = c
    · rw [ite_eq_left ⟨hx, hy, c1⟩, ite_eq_left c1]
    · rw [ite_eq_right fun h' => c1 h'.2.2, ite_eq_right c1]
  · unfold ne01
    by_cases c1 : β x = β y
    · rw [ite_eq_left c1, ite_eq_right fun h' => (hK.col x y).1 h' c1]
    · rw [ite_eq_right c1, ite_eq_left ((hK.col x y).2 c1)]
/-- a sum over all edges of all pages -/
theorem pages_weight (w : Nat → Nat → Nat) : (sumN k fun c => N2 (2 * N) fun x y => page cl N c x y * w x y) = N2 (2 * N) fun x y => ne01 β x y * w x y := by
  unfold N2
  rw [sumN_comm]
  refine sumN_congr fun x hx => ?_
  rw [sumN_comm]
  refine sumN_congr fun y hy => ?_
  rw [sumN_mul_right, pages_sum hK hx hy]
theorem pages_all : (sumN k fun c => N2 (2 * N) (page cl N c)) = 2 * (N * N) := by
  have h := pages_weight hK fun _ _ => 1
  have h1 : ∀ c, (N2 (2 * N) fun x y => page cl N c x y * 1) = N2 (2 * N) (page cl N c) := fun c => N2_congr fun x y _ _ => Nat.mul_one _
  rw [sumN_congr fun c _ => h1 c] at h
  rw [h, N2_congr (G := ne01 β) fun x y _ _ => Nat.mul_one _]
  unfold N2
  rw [sumN_congr fun x _ => others hK.le hK.cnt x, sumN_const, Nat.mul_assoc]
omit hK in
theorem pages_crossings : (sumN k fun c => X (page cl N c) (2 * N)) = TG cl k (2 * N) := by
  rw [TG_pages]
  refine sumN_congr fun c _ => t4_congr fun a b c' d h1 h2 h3 h4 => ?_
  unfold page BookCrossing.Every.pg
  have e : ∀ x y, x < 2 * N → y < 2 * N → (if x < 2 * N ∧ y < 2 * N ∧ cl x y = c then 1 else 0) = if cl x y = c then 1 else 0 := fun x y hx hy => by
    by_cases c1 : cl x y = c
    · rw [ite_eq_left ⟨hx, hy, c1⟩, ite_eq_left c1]
    · rw [ite_eq_right fun h' => c1 h'.2.2, ite_eq_right c1]
  rw [e a c' (by omega) (by omega), e b d (by omega) (by omega)]

/-- the edges that we keep on the page `c` -/
def kept (cl : Nat → Nat → Nat) (N S P c : Nat) : Nat → Nat → Nat := clean (2 * N) S P (page cl N c)
theorem kept_clean (S P c : Nat) : Clean (2 * N) S (main (2 * N) S P (page cl N c)) (kept cl N S P c) := clean_clean (page_page hK c)
omit hK in
theorem kept_X (S P c : Nat) : X (kept cl N S P c) (2 * N) ≤ X (page cl N c) (2 * N) := X_mono fun x y => clean_le x y
/-- **We lose only few edges.** Here `P = 16 Λ` is the number of pieces. -/
theorem kept_edges {Λ P S ρ : Nat} (hP : P = 16 * Λ) (hΛ : 0 < Λ) (hS : P * S = 2 * N) (hN : N = k * ρ) (hN0 : 0 < N) (h1 : 8 * Λ * (P * P * P) * (32 * Λ * (P * P * P)) ≤ k) (h2 : 32 * Λ * (P * P) ≤ ρ)
    (hcr : TG cl k (2 * N) ≤ ρ * ρ * (N * N)) : Λ * (2 * (N * N)) ≤ Λ * (sumN k fun c => N2 (2 * N) (kept cl N S P c)) + N * N := by
  have hP0 : 0 < P := by omega
  have hS0 : 0 < S := by
    rcases Nat.eq_zero_or_pos S with h | h
    · subst h; omega
    · exact h
  have hρ : 0 < ρ := by
    rcases Nat.eq_zero_or_pos ρ with h | h
    · subst h; omega
    · exact h
  have a1 := sumN_le (n := k) fun c _ => lost_edges (S := S) (P := P) (page_page hK c)
  rw [pages_all hK, sumN_add, sumN_add, sumN_mul] at a1
  -- the edges inside of the pieces
  have a2 : (sumN k fun c => N2 (2 * N) (same S (page cl N c))) ≤ 2 * N * S := by
    have b1 : ∀ c, N2 (2 * N) (same S (page cl N c)) = N2 (2 * N) fun x y => page cl N c x y * if x / S = y / S then 1 else 0 := fun c => N2_congr fun x y _ _ => by
      unfold same; split <;> simp
    rw [sumN_congr fun c _ => b1 c, pages_weight hK]
    refine Nat.le_trans (sumN_le (G := fun _ => S) fun x _ => ?_) (Nat.le_of_eq (sumN_const _ _))
    refine Nat.le_trans (sumN_le fun y _ => ?_) (count_interval (2 * N) (x / S * S) S)
    have b2 := ne01_le β x y
    dsimp only
    by_cases c1 : x / S = y / S
    · have b3 := (Nat.div_eq_iff hS0).1 c1.symm
      rw [ite_eq_left c1, ite_eq_left (by omega)]; omega
    · rw [ite_eq_right c1, Nat.mul_zero]; exact Nat.zero_le _
  -- the edges to the wrong pieces
  generalize hq : 32 * Λ * (P * P * P) = q at *
  have a3 := sumN_le (n := k) fun c _ => minor_bound (page_page hK c) (L := 2 * N) (P := P) (S := S) hS.symm hP0 hS0 (ρ * ρ * q)
  rw [sumN_mul, sumN_mul, sumN_mul, sumN_mul, sumN_add, sumN_const, sumN_mul, pages_crossings] at a3
  generalize (sumN k fun c => N2 (2 * N) (minor (2 * N) S P (page cl N c))) = M at *
  generalize (sumN k fun c => N2 (2 * N) (same S (page cl N c))) = I at *
  show Λ * (2 * (N * N)) ≤ Λ * (sumN k fun c => N2 (2 * N) (clean (2 * N) S P (page cl N c))) + N * N
  generalize (sumN k fun c => N2 (2 * N) (clean (2 * N) S P (page cl N c))) = E at *
  generalize TG cl k (2 * N) = X at *
  have hq0 : 0 < q := by subst hq; exact Nat.mul_pos (by omega) (Nat.mul_pos (Nat.mul_pos hP0 hP0) hP0)
  have b1 : q * M ≤ P * P * P * (k * (2 * (q * S)) + k * (ρ * ρ) * (q * q) + 4 * (N * N)) := by
    apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos hρ hρ)
    refine Nat.le_trans (Nat.le_of_eq (by grind)) (Nat.le_trans a3 ?_)
    have := Nat.mul_le_mul_left (4 * (P * P * P)) hcr
    refine Nat.le_trans (Nat.le_of_eq (show _ = P * P * P * (k * (ρ * ρ * q * (2 * S) + ρ * ρ * q * (ρ * ρ * q))) + 4 * (P * P * P) * X by grind)) (Nat.le_trans (Nat.add_le_add_left this _) (Nat.le_of_eq (by grind)))
  have b2 : 8 * Λ * M ≤ 3 * (N * N) := by
    apply Nat.le_of_mul_le_mul_left _ hq0
    have c1 := Nat.mul_le_mul_left (8 * Λ) b1
    have c2 := Nat.mul_le_mul_right (k * q * N) h2
    have c3 := Nat.mul_le_mul_right (N * ρ * q) h1
    have e1 : 8 * Λ * (P * P * P * (k * (2 * (q * S)) + k * (ρ * ρ) * (q * q) + 4 * (N * N))) = 32 * Λ * (P * P) * (k * q * N) + 8 * Λ * (P * P * P) * q * (N * ρ * q) + q * (N * N) := by
      have d1 : 8 * Λ * (P * P * P * (k * (2 * (q * S)))) = 16 * Λ * (P * P) * (k * q) * (P * S) := by grind
      have d2 : 8 * Λ * (P * P * P * (k * (ρ * ρ) * (q * q))) = 8 * Λ * (P * P * P) * q * (k * ρ * ρ * q) := by grind
      have d3 : 8 * Λ * (P * P * P * (4 * (N * N))) = 32 * Λ * (P * P * P) * (N * N) := by grind
      rw [Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.mul_add, d1, d2, d3, hS, hq, ← hN]; grind
    have e2 : ρ * (k * q * N) = q * (N * N) := by rw [show N * N = k * ρ * N by rw [← hN]]; grind
    have e3 : k * (N * ρ * q) = q * (N * N) := by rw [show N * N = k * ρ * N by rw [← hN]]; grind
    have e4 : q * (8 * Λ * M) = 8 * Λ * (q * M) := by grind
    rw [e1] at c1
    rw [e2] at c2
    rw [e3] at c3
    rw [e4, show q * (3 * (N * N)) = 3 * (q * (N * N)) by grind]
    omega
  have b3 : 4 * (Λ * (2 * N * S)) = N * N := by
    have : 8 * (Λ * S) = N := by
      have h : 16 * Λ * S = 2 * N := by rw [← hP]; exact hS
      rw [Nat.mul_assoc] at h; omega
    rw [show 4 * (Λ * (2 * N * S)) = N * (8 * (Λ * S)) by grind, this]
  have b4 := Nat.mul_le_mul_left Λ a1
  have b5 := Nat.mul_le_mul_left Λ a2
  rw [Nat.mul_add, Nat.mul_add] at b4
  have b6 : Λ * (2 * M) = 2 * (Λ * M) := by grind
  have b7 : 8 * Λ * M = 8 * (Λ * M) := Nat.mul_assoc _ _ _
  omega
end
end BookCrossing.Beyond
