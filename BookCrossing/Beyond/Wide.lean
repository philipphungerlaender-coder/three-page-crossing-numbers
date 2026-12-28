import BookCrossing.Beyond.Tall
/-! **Case 2:** the scale of the order is much larger than the number of edges at a vertex on one page, but much shorter than a piece. Then the kinds of the vertices at the two ends of the edges do not fit, so many vertices have too few edges. -/
namespace BookCrossing.Beyond
open BookCrossing.Every BookCrossing.Order

/-- the edges whose ends have at most `2 ρ` edges -/
def tr (L ρ : Nat) (G : Nat → Nat → Nat) (x y : Nat) : Nat := if degree L G x ≤ 2 * ρ ∧ degree L G y ≤ 2 * ρ then G x y else 0

section
variable {L S ρ : Nat} {J : Nat → Nat} {G : Nat → Nat → Nat} (hG : Clean L S J G)
theorem tr_le (x y : Nat) : tr L ρ G x y ≤ G x y := by unfold tr; split; exact Nat.le_refl _; exact Nat.zero_le _
theorem tr_degree (x : Nat) : degree L (tr L ρ G) x ≤ 2 * ρ := by
  by_cases c : degree L G x ≤ 2 * ρ
  · exact Nat.le_trans (sumN_le fun y _ => tr_le x y) c
  · exact Nat.le_trans (Nat.le_of_eq ((sumN_congr fun y _ => ite_eq_right fun h => c h.1).trans (sumN_zero L))) (Nat.zero_le _)
include hG
theorem tr_clean : Clean L S J (tr L ρ G) where
  le x y := Nat.le_trans (tr_le x y) (hG.le x y)
  symm x y := by
    unfold tr
    rw [hG.symm x y]
    by_cases h : degree L G x ≤ 2 * ρ ∧ degree L G y ≤ 2 * ρ
    · rw [ite_eq_left h, ite_eq_left h.symm]
    · rw [ite_eq_right h, ite_eq_right fun h' => h h'.symm]
  rng x y h := hG.rng x y (by have h1 := tr_le (L := L) (ρ := ρ) (G := G) x y; have := hG.le x y; omega)
  piece x y h := hG.piece x y (by have h1 := tr_le (L := L) (ρ := ρ) (G := G) x y; have := hG.le x y; omega)
/-- the edges that we lose -/
theorem tr_lost : N2 L G ≤ N2 L (tr L ρ G) + 4 * sumN L fun z => degree L G z - ρ := by
  have h : ∀ x y, G x y ≤ tr L ρ G x y + ((if degree L G x ≤ 2 * ρ then 0 else G x y) + if degree L G y ≤ 2 * ρ then 0 else G y x) := by
    intro x y
    rw [hG.symm y x]
    unfold tr
    by_cases h1 : degree L G x ≤ 2 * ρ
    · by_cases h2 : degree L G y ≤ 2 * ρ
      · rw [ite_eq_left ⟨h1, h2⟩]; omega
      · rw [ite_eq_right (c := degree L G y ≤ 2 * ρ) h2]; omega
    · rw [ite_eq_right (c := degree L G x ≤ 2 * ρ) h1]; omega
  have h2 : (N2 L fun x y => if degree L G x ≤ 2 * ρ then 0 else G x y) ≤ 2 * sumN L fun z => degree L G z - ρ := by
    rw [← sumN_mul]
    refine sumN_le fun x _ => ?_
    dsimp only
    by_cases c : degree L G x ≤ 2 * ρ
    · rw [sumN_congr (G := fun _ => 0) fun y _ => ite_eq_left c, sumN_zero]; exact Nat.zero_le _
    · rw [sumN_congr (G := G x) fun y _ => ite_eq_right c]
      show degree L G x ≤ _
      omega
  have h3 : (N2 L fun x y => if degree L G y ≤ 2 * ρ then 0 else G y x) = N2 L fun x y => if degree L G x ≤ 2 * ρ then 0 else G x y := N2_comm _ _
  have h4 := N2_le (L := L) fun x y _ _ => h x y
  rw [N2_add, N2_add, h3] at h4
  omega
/-- the deviations of the numbers of edges -/
theorem tr_dev : dev L ρ (tr L ρ G) ≤ (sumN L fun z => ρ - degree L G z) + 5 * sumN L fun z => degree L G z - ρ := by
  have h1 : dev L ρ (tr L ρ G) + N2 L (tr L ρ G) ≤ (sumN L fun z => ρ - degree L G z) + (sumN L fun z => degree L G z - ρ) + N2 L G := by
    unfold dev N2
    rw [← sumN_add, ← sumN_add, ← sumN_add]
    refine sumN_le fun z _ => ?_
    have h2 : degree L (tr L ρ G) z ≤ degree L G z := sumN_le fun y _ => tr_le z y
    show ad (degree L (tr L ρ G) z) ρ + degree L (tr L ρ G) z ≤ ρ - degree L G z + (degree L G z - ρ) + degree L G z
    unfold ad; omega
  have h2 := tr_lost hG (ρ := ρ)
  omega
/-- the edges with a window that leaves the piece -/
theorem ins_lost {P : Nat} (hL : L = P * S) (hS : 0 < S) (hd : ∀ x, degree L G x ≤ 2 * ρ) (s : Nat) : N2 L G ≤ N2 L (ins L S s G) + 4 * (ρ * (P * s)) := by
  have h : ∀ x y, x < L → y < L → G x y ≤ ins L S s G x y + (G x y * (if (x + s) / S = x / S then 0 else 1) + G x y * if s ≤ y ∧ (y - s) / S = y / S then 0 else 1) := by
    intro x y hx hy
    unfold ins
    by_cases c1 : (x + s) / S = x / S
    · by_cases c2 : s ≤ y ∧ (y - s) / S = y / S
      · have h3 : x / S < P := by subst hL; rw [Nat.mul_comm] at hx; exact Nat.div_lt_of_lt_mul hx
        have h4 : x + s < L := by rw [hL]; exact (Nat.div_lt_iff_lt_mul hS).1 (by omega)
        rw [ite_eq_left (c := Inside L S s x y) ⟨h4, c1, c2⟩]; omega
      · rw [ite_eq_right c2]; omega
    · rw [ite_eq_right c1]; omega
  have h1 : (N2 L fun x y => G x y * if (x + s) / S = x / S then 0 else 1) ≤ 2 * ρ * (P * s) := by
    refine Nat.le_trans (sumN_le (G := fun x => 2 * ρ * if (x + s) / S = x / S then 0 else 1) fun x _ => ?_) ?_
    · rw [sumN_mul_right]; exact Nat.mul_le_mul_right _ (hd x)
    · rw [sumN_mul, hL]; exact Nat.mul_le_mul_left _ (bound_right S s P)
  have h2 : (N2 L fun x y => G x y * if s ≤ y ∧ (y - s) / S = y / S then 0 else 1) ≤ 2 * ρ * (P * s) := by
    rw [N2_comm]
    refine Nat.le_trans (sumN_le (G := fun y => 2 * ρ * if s ≤ y ∧ (y - s) / S = y / S then 0 else 1) fun y _ => ?_) ?_
    · rw [sumN_mul_right, col_degree hG]; exact Nat.mul_le_mul_right _ (hd y)
    · rw [sumN_mul, hL]; exact Nat.mul_le_mul_left _ (bound_left S s P)
  have h4 := N2_le (L := L) h
  rw [N2_add, N2_add] at h4
  have e : 4 * (ρ * (P * s)) = 2 * (2 * ρ * (P * s)) := by grind
  omega
end
/-- the signs at both ends -/
theorem signs_le (β : Nat → Nat) (L s x y : Nat) : (Dp β s x + Dm β L s y).natAbs ≤ 2 * s := by
  have h1 := S_bd (n := s) (F := fun i => sg β (x + (i + 1))) (H := fun _ => 1) fun i _ => by rcases sg_cases β (x + (i + 1)) with h | h <;> rw [h] <;> omega
  have h2 := S_bd (n := s) (F := fun i => sg β (y + (L - (i + 1)))) (H := fun _ => 1) fun i _ => by rcases sg_cases β (y + (L - (i + 1))) with h | h <;> rw [h] <;> omega
  rw [sumN_const, Nat.mul_one] at h1 h2
  unfold Dp Dm
  omega

section
variable {β : Nat → Nat} {cl : Nat → Nat → Nat} {k N : Nat}
/-- the pairs of close vertices whose edges go to different pieces, on all pages -/
theorem switch_sum {P S ρ : Nat} (hN : N = k * ρ) (hS : P * S = 2 * N) (hρ : 0 < ρ) (hcr : TG cl k (2 * N) ≤ ρ * ρ * (N * N)) {F : Nat → Nat → Nat → Nat} {J : Nat → Nat → Nat} (hF : ∀ c, Clean (2 * N) S (J c) (F c))
    (hJ : ∀ c x, J c x < P) (hX : ∀ c, X (F c) (2 * N) ≤ X (page cl N c) (2 * N)) (s w : Nat) :
    w * ρ * (sumN k fun c => N2 (2 * N) (switch (2 * N) S ρ s (J c) (F c))) ≤ 2 * s * (P * P * P) * (4 * (N * N) + N * w * (w * ρ + s)) := by
  have h1 := sumN_le (n := k) fun c _ => switch_bound (hF c) hS.symm (hJ c) hρ s (w * ρ)
  rw [sumN_mul, sumN_mul, sumN_mul, sumN_mul, sumN_mul, sumN_add, sumN_const, sumN_mul] at h1
  have h2 : (sumN k fun c => X (F c) (2 * N)) ≤ ρ * ρ * (N * N) := Nat.le_trans (sumN_le fun c _ => hX c) (Nat.le_trans (Nat.le_of_eq pages_crossings) hcr)
  generalize (sumN k fun c => X (F c) (2 * N)) = X' at *
  generalize (sumN k fun c => N2 (2 * N) (switch (2 * N) S ρ s (J c) (F c))) = W at *
  apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos hρ hρ)
  refine Nat.le_trans (Nat.le_of_eq (by grind)) (Nat.le_trans h1 ?_)
  have h3 : 4 * X' + k * (ρ * ρ * (w * ρ * (w * ρ + s))) ≤ ρ * ρ * (4 * (N * N) + N * w * (w * ρ + s)) := by
    have : k * (ρ * ρ * (w * ρ * (w * ρ + s))) = ρ * ρ * (N * w * (w * ρ + s)) := by rw [hN]; grind
    rw [Nat.mul_add (ρ * ρ) (4 * (N * N)), this, show ρ * ρ * (4 * (N * N)) = 4 * (ρ * ρ * (N * N)) by grind]; omega
  refine Nat.le_trans (Nat.mul_le_mul_left P (Nat.mul_le_mul_left P (Nat.mul_le_mul_left P (Nat.mul_le_mul_left (2 * s) h3)))) (Nat.le_of_eq (by grind))
variable (hK : Config β cl k N)
include hK
/-- **Case 2.** -/
theorem wide {Λ P S ρ s w : Nat} (hP : 0 < P) (hN : N = k * ρ) (hN0 : 0 < N) (hS : P * S = 2 * N) (hs : s ≤ 2 * N) (h1 : N ≤ 2 * dist β (2 * N) (s + 1)) (h2 : ∀ i, i ≤ s → 2 * dist β (2 * N) i < N)
    (hΛ : 160 ≤ Λ) (hρ : 2 ≤ ρ) (h3 : 2560 * ρ ≤ s) (hw : 1013760 * (P * P * P) ≤ w) (h4 : 253440 * (P * P * P) * w ≤ k) (h5 : 253440 * (P * P * P) * s ≤ N)
    (he : Λ * (2 * (N * N)) ≤ Λ * (sumN k fun c => N2 (2 * N) (kept cl N S P c)) + N * N) (hcr : TG cl k (2 * N) ≤ ρ * ρ * (N * N)) : N * N ≤ 131072 * missing (2 * N) k ρ (kept cl N S P) := by
  have hS0 : 0 < S := by
    rcases Nat.eq_zero_or_pos S with h | h
    · subst h; omega
    · exact h
  have a1 := Tot_large hK.le hK.per hK.cnt hs h1 h2
  have hF : ∀ c, Clean (2 * N) S (main (2 * N) S P (page cl N c)) (tr (2 * N) ρ (kept cl N S P c)) := fun c => tr_clean (kept_clean hK S P c)
  have hFk : ∀ c x y, tr (2 * N) ρ (kept cl N S P c) x y ≤ page cl N c x y := fun c x y => Nat.le_trans (tr_le x y) (clean_le x y)
  have hJ : ∀ c x, main (2 * N) S P (page cl N c) x < P := fun c x => argmax_lt _ P hP
  -- the edges
  have b1 := sumN_le (n := k) fun c _ => tr_lost (ρ := ρ) (kept_clean hK S P c)
  have b2 := sumN_le (n := k) fun c _ => ins_lost (hF c) hS.symm hS0 (tr_degree (G := kept cl N S P c)) s
  have b3 := sumN_le (n := k) fun c _ => tr_dev (ρ := ρ) (kept_clean hK S P c)
  have b4 := missing_surplus (2 * N) k ρ (kept cl N S P)
  have b5 : (sumN k fun c => N2 (2 * N) (kept cl N S P c)) ≤ 2 * (N * N) := by
    rw [← pages_all hK]
    exact sumN_le fun c _ => N2_le fun x y _ _ => clean_le x y
  have b6 : (sumN k fun c => N2 (2 * N) (tr (2 * N) ρ (kept cl N S P c))) ≤ 2 * (N * N) := by
    rw [← pages_all hK]
    exact sumN_le fun c _ => N2_le fun x y _ _ => hFk c x y
  have b7 : (sumN k fun c => X (tr (2 * N) ρ (kept cl N S P c)) (2 * N)) ≤ ρ * ρ * (N * N) := Nat.le_trans (sumN_le fun c _ => X_mono (hFk c)) (Nat.le_trans (Nat.le_of_eq pages_crossings) hcr)
  -- the signs
  have c1 : Tot β N s + 2 * s * (sumN k fun c => N2 (2 * N) (ins (2 * N) S s (tr (2 * N) ρ (kept cl N S P c)))) ≤
      (sumN k fun c => N2 (2 * N) fun x y => ins (2 * N) S s (tr (2 * N) ρ (kept cl N S P c)) x y * mis (2 * N) (sg β) s x y) + 2 * s * (2 * (N * N)) := by
    unfold Tot
    rw [← pages_weight hK, ← pages_all hK, ← sumN_mul, ← sumN_mul, ← sumN_add, ← sumN_add]
    refine sumN_le fun c _ => ?_
    rw [← N2_mul, ← N2_mul, ← N2_add, ← N2_add]
    refine N2_le fun x y _ hy => ?_
    have d1 := Nat.le_trans (ins_le (L := 2 * N) (S := S) (G := tr (2 * N) ρ (kept cl N S P c)) s x y) (hFk c x y)
    have d2 := (page_page hK c).le x y
    have d3 := signs_le β (2 * N) s x y
    rcases bit_cases d2 with h | h
    · rw [h, show ins (2 * N) S s (tr (2 * N) ρ (kept cl N S P c)) x y = 0 by omega]; simp
    · rw [h, Nat.one_mul, Nat.mul_one]
      by_cases c2 : Inside (2 * N) S s x y
      · rcases bit_cases (Nat.le_trans d1 d2) with h6 | h6
        · rw [h6]; omega
        · rw [h6, Nat.one_mul, Nat.mul_one]
          unfold mis
          rw [ends_eq hK.per c2.1 c2.2.2.1 hy]; exact Nat.le_refl _
      · rw [show ins (2 * N) S s (tr (2 * N) ρ (kept cl N S P c)) x y = 0 from ite_eq_right c2]; omega
  have hs1 : 64 ≤ s := by omega
  have c2 := sumN_le (n := k) fun c hc => page_compare (hF c) (e := sg β) (sg_cases β) (fun x y h => sg_add hK.le (page_kinds hK hc (by have := hFk c x y; have := (page_page hK c).le x y; omega))) (tr_degree (G := kept cl N S P c)) (show 0 < ρ by omega)
    (s := s) (s₁ := s / 64) (by omega) (by omega) (by omega)
  have c3 := switch_sum hN hS (show 0 < ρ by omega) hcr hF hJ (fun c => X_mono (hFk c)) s w
  rw [sumN_mul, sumN_add, sumN_add, sumN_add, sumN_add, sumN_mul, sumN_mul, sumN_mul, sumN_mul, sumN_mul] at c2
  rw [sumN_add, sumN_mul] at b1
  rw [sumN_add, sumN_const] at b2
  rw [sumN_add, sumN_mul] at b3
  change _ ≤ missing (2 * N) k ρ (kept cl N S P) + 5 * surplus (2 * N) k ρ (kept cl N S P) at b3
  change _ ≤ _ + 4 * surplus (2 * N) k ρ (kept cl N S P) at b1
  generalize (sumN k fun c => N2 (2 * N) (kept cl N S P c)) = E at *
  generalize (sumN k fun c => N2 (2 * N) (tr (2 * N) ρ (kept cl N S P c))) = E' at *
  generalize (sumN k fun c => N2 (2 * N) (ins (2 * N) S s (tr (2 * N) ρ (kept cl N S P c)))) = I at *
  generalize (sumN k fun c => dev (2 * N) ρ (tr (2 * N) ρ (kept cl N S P c))) = V at *
  generalize (sumN k fun c => X (tr (2 * N) ρ (kept cl N S P c)) (2 * N)) = X' at *
  generalize (sumN k fun c => N2 (2 * N) fun x y => ins (2 * N) S s (tr (2 * N) ρ (kept cl N S P c)) x y * mis (2 * N) (sg β) s x y) = A at *
  generalize (sumN k fun c => N2 (2 * N) (switch (2 * N) S ρ s (main (2 * N) S P (page cl N c)) (tr (2 * N) ρ (kept cl N S P c)))) = W at *
  generalize missing (2 * N) k ρ (kept cl N S P) = M at *
  generalize surplus (2 * N) k ρ (kept cl N S P) = U at *
  generalize Tot β N s = T at *
  clear hF hFk hJ hK h1 h2
  -- the surplus is at most as large as the number of missing edges
  rw [show k * (2 * N * ρ) = 2 * (N * N) by rw [show N * N = k * ρ * N by rw [← hN]]; grind] at b4
  rw [show k * (4 * (ρ * (P * s))) = 4 * (N * (P * s)) by rw [hN]; grind] at b2
  obtain ⟨d, hd⟩ : ∃ d, 2 * (N * N) = E + d := ⟨2 * (N * N) - E, by omega⟩
  have f1 : 160 * d ≤ N * N := by
    rw [hd, Nat.mul_add] at he
    have := Nat.mul_le_mul_right d hΛ
    omega
  have f2 : V ≤ 6 * M := by omega
  have f3 : 2 * (N * N) ≤ I + d + 4 * M + 4 * (N * (P * s)) := by omega
  -- the switches
  have hP3 : 0 < P * P * P := Nat.mul_pos (Nat.mul_pos hP hP) hP
  have g1 : 42240 * (ρ * W) ≤ s * (N * N) := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < 3 * w by omega)
    have d1 := Nat.mul_le_mul_left 126720 c3
    have d2 := Nat.mul_le_mul_right (N * N) hw
    have d3 := Nat.mul_le_mul_right (N * ρ * w) h4
    have d4 := Nat.mul_le_mul_right (N * w) h5
    have d5 := Nat.mul_le_mul_left s (Nat.add_le_add (Nat.add_le_add d2 d3) d4)
    have k1 : k * (N * ρ * w) = w * (N * N) := by rw [show N * N = k * ρ * N by rw [← hN]]; grind
    refine Nat.le_trans (Nat.le_of_eq ?_) (Nat.le_trans d1 (Nat.le_trans (Nat.le_of_eq ?_) (Nat.le_trans d5 (Nat.le_of_eq ?_))))
    · grind
    · grind
    · rw [k1]; grind
  -- we compare all terms with `ρ * s * (N * N)`
  have i1 := Nat.mul_le_mul_left ρ a1
  have i2 := Nat.mul_le_mul_left ρ c1
  have i3 := Nat.mul_le_mul_left (2 * (ρ * s)) f3
  have j1 := Nat.mul_le_mul_left (1320 * (ρ * s)) f2
  have j2 := Nat.mul_le_mul_left ρ g1
  have j3 := Nat.mul_le_mul_right (ρ * (N * N)) h3
  have j4 := Nat.mul_le_mul (show 5120 * ρ ≤ s * ρ from Nat.mul_le_mul_right ρ (by omega)) b6
  have j5 := Nat.mul_le_mul (show 64 * (ρ * (s / 64)) ≤ ρ * s by have := Nat.mul_le_mul_left ρ (Nat.mul_div_le s 64); refine Nat.le_trans (Nat.le_of_eq (by grind)) this) b6
  have j6 := Nat.mul_le_mul_left (ρ * s) f1
  have j7 : 640 * (ρ * s * (N * (P * s))) ≤ ρ * s * (N * N) := by
    have d1 : 640 * (P * s) ≤ N := by
      refine Nat.le_trans ?_ h5
      have d2 : P * s ≤ P * P * P * s := Nat.mul_le_mul_right s (by rw [Nat.mul_assoc]; exact Nat.le_mul_of_pos_right P (Nat.mul_pos hP hP))
      rw [Nat.mul_assoc]; omega
    have d3 := Nat.mul_le_mul_left (ρ * s * N) d1
    refine Nat.le_trans (Nat.le_of_eq (by grind)) (Nat.le_trans d3 (Nat.le_of_eq (by grind)))
  have e1 : ρ * (s * (N * N)) = ρ * s * (N * N) := (Nat.mul_assoc _ _ _).symm
  have e2 : ρ * (4 * T) = 4 * (ρ * T) := by grind
  have e3 : ρ * (T + 2 * s * I) = ρ * T + 2 * (ρ * s * I) := by grind
  have e4 : ρ * (A + 2 * s * (2 * (N * N))) = ρ * A + 4 * (ρ * s * (N * N)) := by grind
  have e5 : 2 * (ρ * s) * (2 * (N * N)) = 4 * (ρ * s * (N * N)) := by grind
  have e6 : 2 * (ρ * s) * (I + d + 4 * M + 4 * (N * (P * s))) = 2 * (ρ * s * I) + 2 * (ρ * s * d) + 8 * (ρ * s * M) + 8 * (ρ * s * (N * (P * s))) := by grind
  have e7 : 1320 * (ρ * s) * (6 * M) = 7920 * (ρ * s * M) := by grind
  have e8 : ρ * (42240 * (ρ * W)) = 42240 * (ρ * ρ * W) := by grind
  have e9 : 2560 * ρ * (ρ * (N * N)) = 2560 * (ρ * ρ * (N * N)) := by grind
  have e10 : s * (ρ * (N * N)) = ρ * s * (N * N) := by grind
  have e11 : 5120 * ρ * E' = 5120 * (ρ * E') := Nat.mul_assoc _ _ _
  have e12 : s * ρ * (2 * (N * N)) = 2 * (ρ * s * (N * N)) := by grind
  have e13 : 64 * (ρ * (s / 64)) * E' = 64 * (ρ * (s / 64) * E') := Nat.mul_assoc _ _ _
  have e14 : ρ * s * (2 * (N * N)) = 2 * (ρ * s * (N * N)) := by grind
  have e15 : ρ * s * (160 * d) = 160 * (ρ * s * d) := by grind
  have e16 : 528 * (ρ * ρ) * W = 528 * (ρ * ρ * W) := Nat.mul_assoc _ _ _
  have e17 : 32 * ρ * E' = 32 * (ρ * E') := Nat.mul_assoc _ _ _
  have e18 : 4 * (ρ * (s / 64)) * E' = 4 * (ρ * (s / 64) * E') := Nat.mul_assoc _ _ _
  rw [e1, e2] at i1
  rw [e3, e4] at i2
  rw [e5, e6] at i3
  rw [e7] at j1
  rw [e8, e1] at j2
  rw [e9, e10] at j3
  rw [e11, e12] at j4
  rw [e13, e14] at j5
  rw [e15] at j6
  rw [e16, e17, e18] at c2
  apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos (show 0 < ρ by omega) (show 0 < s by omega))
  rw [show ρ * s * (131072 * M) = 131072 * (ρ * s * M) by grind]
  omega
end
end BookCrossing.Beyond
