import BookCrossing.Stable.Sharp
import BookCrossing.Stable.SmallCheck
/-! # The value of the second certificate depends only on the pattern -/
namespace BookCrossing.Stable
open BookCrossing BookCrossing.Num BookCrossing.Flag

section
variable {ι κ : Type}
theorem Gs_cyc (Q : Nat → Prop) (φ : Nat → Nat) (h : ∀ u v w, Q u → Q v → Q w → cyc (φ u) (φ v) (φ w) = cyc u v w) (x : ι → Nat) (y : κ → Nat) (c : ι → κ → Nat) (x' : ι → Nat) (y' : κ → Nat)
    (i0 i1 i2 : ι) (j0 j1 j2 j3 : κ) (a0 : Q (x i0)) (a1 : Q (x i1)) (a2 : Q (x i2)) (b0 : Q (y j0)) (b1 : Q (y j1)) (b2 : Q (y j2)) (b3 : Q (y j3))
    (e0 : x' i0 = φ (x i0)) (e1 : x' i1 = φ (x i1)) (e2 : x' i2 = φ (x i2)) (d0 : y' j0 = φ (y j0)) (d1 : y' j1 = φ (y j1)) (d2 : y' j2 = φ (y j2)) (d3 : y' j3 = φ (y j3)) :
    Gs x' y' c i0 i1 i2 j0 j1 j2 j3 = Gs x y c i0 i1 i2 j0 j1 j2 j3 := by
  have k0 : T0 x' y' c i0 i1 j0 j1 = T0 x y c i0 i1 j0 j1 := by
    unfold T0; rw [e0, e1, d0, d1]; exact t0_map Q φ h a0 b0 a1 b1 _ _
  have k1 : ∀ w o, R1 x' y' c w o i0 i1 i2 j0 j1 j2 j3 = R1 x y c w o i0 i1 i2 j0 j1 j2 j3 := by
    intro w o
    unfold R1; rw [e0, e1, e2, d0, d1, d2, d3]
    cases w
    · exact t1_map Q φ h _ o a0 a1 a2 b0 b1 b2 b3 _ _ _ _ _ _ _ _ _ _ _ _
    · exact t1_map Q φ h _ o a0 a1 b0 a2 b1 b2 b3 _ _ _ _ _ _ _ _ _ _ _ _
  have k2 : ∀ o, R2 x' y' c o i0 i1 i2 j0 j1 j2 j3 = R2 x y c o i0 i1 i2 j0 j1 j2 j3 := by
    intro o
    unfold R2; rw [e0, e1, e2, d0, d1, d2, d3]
    exact t2_map Q φ h _ o a0 b0 b1 b2 b3 a1 a2 _ _ _ _ _ _ _ _ _ _ _ _
  unfold Gs Gk
  rw [k0, bs_ext fun w => bs_ext (k1 w), bs_ext k2]
theorem Hs_cyc (Q : Nat → Prop) (φ : Nat → Nat) (h : ∀ u v w, Q u → Q v → Q w → cyc (φ u) (φ v) (φ w) = cyc u v w) (x : ι → Nat) (y : κ → Nat) (c : ι → κ → Nat) (x' : ι → Nat) (y' : κ → Nat)
    (i0 i1 i2 : ι) (j0 j1 j2 j3 : κ) (a0 : Q (x i0)) (a1 : Q (x i1)) (a2 : Q (x i2)) (b0 : Q (y j0)) (b1 : Q (y j1)) (b2 : Q (y j2)) (b3 : Q (y j3))
    (e0 : x' i0 = φ (x i0)) (e1 : x' i1 = φ (x i1)) (e2 : x' i2 = φ (x i2)) (d0 : y' j0 = φ (y j0)) (d1 : y' j1 = φ (y j1)) (d2 : y' j2 = φ (y j2)) (d3 : y' j3 = φ (y j3)) :
    Hs x' y' c i0 i1 i2 j0 j1 j2 j3 = Hs x y c i0 i1 i2 j0 j1 j2 j3 := by
  unfold Hs
  refine sym3_congr (P := fun i => Q (x i) ∧ x' i = φ (x i)) ?_ ⟨a0, e0⟩ ⟨a1, e1⟩ ⟨a2, e2⟩
  intro k0 k1 k2 h0 h1 h2
  refine sym4_congr (P := fun j => Q (y j) ∧ y' j = φ (y j)) ?_ ⟨b0, d0⟩ ⟨b1, d1⟩ ⟨b2, d2⟩ ⟨b3, d3⟩
  intro l0 l1 l2 l3 g0 g1 g2 g3
  exact Gs_cyc Q φ h x y c x' y' k0 k1 k2 l0 l1 l2 l3 h0.1 h1.1 h2.1 g0.1 g1.1 g2.1 g3.1 h0.2 h1.2 h2.2 g0.2 g1.2 g2.2 g3.2
theorem Hs_pages (x : ι → Nat) (y : κ → Nat) (c c' : ι → κ → Nat) (i0 i1 i2 : ι) (j0 j1 j2 j3 : κ) (h : ∀ i j, (i = i0 ∨ i = i1 ∨ i = i2) → (j = j0 ∨ j = j1 ∨ j = j2 ∨ j = j3) → c i j = c' i j) :
    Hs x y c i0 i1 i2 j0 j1 j2 j3 = Hs x y c' i0 i1 i2 j0 j1 j2 j3 := by
  unfold Hs
  refine sym3_congr (P := fun i => i = i0 ∨ i = i1 ∨ i = i2) ?_ (by simp) (by simp) (by simp)
  intro k0 k1 k2 h0 h1 h2
  refine sym4_congr (P := fun j => j = j0 ∨ j = j1 ∨ j = j2 ∨ j = j3) ?_ (by simp) (by simp) (by simp) (by simp)
  intro l0 l1 l2 l3 g0 g1 g2 g3
  unfold Gs Gk T0 R1 R2
  simp only [h _ _ h0 g0, h _ _ h0 g1, h _ _ h0 g2, h _ _ h0 g3, h _ _ h1 g0, h _ _ h1 g1, h _ _ h1 g2, h _ _ h1 g3, h _ _ h2 g0, h _ _ h2 g1, h _ _ h2 g2, h _ _ h2 g3]
theorem Hs_ren {p q : Nat} (hp : p < 3) (hq : q < 3) (hpq : p ≠ q) (x : ι → Nat) (y : κ → Nat) (c : ι → κ → Nat) (hc : ∀ i j, c i j < 3) (i0 i1 i2 : ι) (j0 j1 j2 j3 : κ) :
    Hs x y (fun i j => rn p q (c i j)) i0 i1 i2 j0 j1 j2 j3 = Hs x y c i0 i1 i2 j0 j1 j2 j3 := by
  unfold Hs
  refine sym3_ext (fun i0 i1 i2 => sym4_ext (fun j0 j1 j2 j3 => ?_) _ _ _ _) _ _ _
  unfold Gs Gk
  congr 1
  · congr 1
    · congr 1
      congr 1
      unfold T0 t0
      rw [beq_ren p hp q hq hpq _ (hc _ _) _ (hc _ _)]
    · exact bs_ext fun w => bs_ext fun o => t1_ren hp hq hpq _ _ _ _ _ _ _ _ _ (hc _ _) (hc _ _) (hc _ _) (hc _ _) (hc _ _) (hc _ _) (hc _ _) (hc _ _) (hc _ _) (hc _ _) (hc _ _) (hc _ _)
  · exact bs_ext fun o => t2_ren hp hq hpq _ _ _ _ _ _ _ _ _ (hc _ _) (hc _ _) (hc _ _) (hc _ _) (hc _ _) (hc _ _) (hc _ _) (hc _ _) (hc _ _) (hc _ _) (hc _ _) (hc _ _)
end
theorem sym3_re {f : Nat → Nat → Nat → Int} {s0 s1 s2 : Nat} (h : P3 s0 s1 s2) : sym3 f s0 s1 s2 = sym3 f 0 1 2 := by
  rcases P3_cases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> simp only [sym3] <;> omega
theorem sym4_re {f : Nat → Nat → Nat → Nat → Int} {t0 t1 t2 t3 : Nat} (h : P4 t0 t1 t2 t3) : sym4 f t0 t1 t2 t3 = sym4 f 0 1 2 3 := by
  have h1 := P4_mem h
  simp only [perms4, List.mem_cons, List.cons.injEq, List.not_mem_nil, and_true, or_false] at h1
  rcases h1 with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ <;> simp only [sym4, sym3] <;> omega
/-- other names for the vertices -/
theorem Hv_re (C : Cf) {s0 s1 s2 t0 t1 t2 t3 : Nat} (hs : P3 s0 s1 s2) (ht : P4 t0 t1 t2 t3) : Hv (C.re (e3 s0 s1 s2) (e4 t0 t1 t2 t3)) = Hv C := by
  show sym3 (fun i0 i1 i2 => sym4 (Gs C.x C.y C.c i0 i1 i2) t0 t1 t2 t3) s0 s1 s2 = sym3 (fun i0 i1 i2 => sym4 (Gs C.x C.y C.c i0 i1 i2) 0 1 2 3) 0 1 2
  rw [sym3_re hs]
  exact sym3_ext (fun i0 i1 i2 => sym4_re ht) _ _ _
/-- other names for the pages -/
theorem Hv_pg {C : Cf} (hg : Good C) {p q : Nat} (hp : p < 3) (hq : q < 3) (hpq : p ≠ q) : Hv (C.pg (rn p q)) = Hv C := Hs_ren hp hq hpq C.x C.y C.c hg.1 0 1 2 0 1 2 3
theorem Hv_pat {k I : Nat} (hk : k < 5) {C : Cf} (h : cpat k I C) : Hv C = val k I := by
  have c := fun {u} hu => can_lt (u := u) hk hu
  have e := fun {u} hu => phi_can (u := u) hk C hu
  have h1 := Hs_cyc (fun p => p < 7) (phi k C) (phi_cyc hk h.1) (ent (wa k)) (ent (wb k)) C.c C.x C.y 0 1 2 0 1 2 3
    (c (u := 0) (by decide)) (c (u := 1) (by decide)) (c (u := 2) (by decide)) (c (u := 3) (by decide)) (c (u := 4) (by decide)) (c (u := 5) (by decide)) (c (u := 6) (by decide))
    (e (u := 0) (by decide)) (e (u := 1) (by decide)) (e (u := 2) (by decide)) (e (u := 3) (by decide)) (e (u := 4) (by decide)) (e (u := 5) (by decide)) (e (u := 6) (by decide))
  unfold Hv
  rw [h1]
  exact Hs_pages _ _ _ _ _ _ _ _ _ _ _ fun i j hi hj => h.2 i j (three_cases hi) (four_cases hj)

/-! ## The checks for the lists `D3` and `D4` -/
theorem isPos_spec {z : Int} (h : isPos z = true) : 1 ≤ z := by
  cases z with
  | ofNat n =>
    have : 0 < n := Nat.le_of_ble_eq_true h
    show (1 : Int) ≤ (n : Int)
    omega
  | negSucc n => exact Bool.noConfusion h
theorem isNonneg_spec {z : Int} (h : isNonneg z = true) : 0 ≤ z := by
  cases z with
  | ofNat n => exact Int.natCast_nonneg n
  | negSucc n => exact Bool.noConfusion h
theorem small_spec {P : Int → Bool} {D : List (List (List Nat))} {k I : Nat} (h : small P D k = true) (hI : I / 6561 < 81) (e : hit (row D k (Nat.div I 6561)) (Nat.mod I 6561) = true) : P (val k I) = true := by
  obtain ⟨z, hz, e1⟩ := hit_spec e
  have h1 := List.all_eq_true.1 (List.all_eq_true.1 h (I / 6561) (mem_down_of hI)) z hz
  have h2 : Nat.add (Nat.mod z 6561) (Nat.mul 6561 (I / 6561)) = I := by
    show z % 6561 + 6561 * (I / 6561) = I
    rw [show z % 6561 = I % 6561 from e1]; exact Nat.mod_add_div I 6561
  rw [h2] at h1; exact h1
theorem val_D3 {k I : Nat} (hk : k < 5) (hI : I / 6561 < 81) (e : hit (row D3 k (Nat.div I 6561)) (Nat.mod I 6561) = true) : 1 ≤ val k I := by
  have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl
  · exact isPos_spec (small_spec small3_0 hI e)
  · exact isPos_spec (small_spec small3_1 hI e)
  · exact isPos_spec (small_spec small3_2 hI e)
  · exact isPos_spec (small_spec small3_3 hI e)
  · exact isPos_spec (small_spec small3_4 hI e)
theorem val_D4 {k I : Nat} (hk : k < 5) (hI : I / 6561 < 81) (e : hit (row D4 k (Nat.div I 6561)) (Nat.mod I 6561) = true) : 0 ≤ val k I := by
  have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl
  · exact isNonneg_spec (small_spec small4_0 hI e)
  · exact isNonneg_spec (small_spec small4_1 hI e)
  · exact isNonneg_spec (small_spec small4_2 hI e)
  · exact isNonneg_spec (small_spec small4_3 hI e)
  · exact isNonneg_spec (small_spec small4_4 hI e)
end BookCrossing.Stable
