import BookCrossing.Flag.Config
/-! Reduction to five cyclic orders of the seven vertices: the terms only depend on the cyclic order, and the sum over all orders does not depend on the names of the vertices. -/
namespace BookCrossing.Flag
open BookCrossing BookCrossing.Num

/-! ## The terms only depend on `cyc` -/
section
variable (Q : Nat → Prop) (φ : Nat → Nat) (h : ∀ u v w, Q u → Q v → Q w → cyc (φ u) (φ v) (φ w) = cyc u v w)
include h
theorem cy_map (o : Bool) {u v w : Nat} (hu : Q u) (hv : Q v) (hw : Q w) : cy o (φ u) (φ v) (φ w) = cy o u v w := by
  cases o
  · exact h u v w hu hv hw
  · exact h w v u hw hv hu
theorem srt_map (o : Bool) {r0 r1 r2 r3 r4 : Nat} (h0 : Q r0) (h1 : Q r1) (h2 : Q r2) (h3 : Q r3) (h4 : Q r4) : srt o (φ r0) (φ r1) (φ r2) (φ r3) (φ r4) = srt o r0 r1 r2 r3 r4 := by
  unfold srt
  rw [cy_map Q φ h o h0 h1 h2, cy_map Q φ h o h0 h2 h3, cy_map Q φ h o h0 h3 h4]
theorem gap5_map (o : Bool) {r0 r1 r2 r3 r4 z : Nat} (h0 : Q r0) (h1 : Q r1) (h2 : Q r2) (h3 : Q r3) (h4 : Q r4) (hz : Q z) :
    gap5 o (φ r0) (φ r1) (φ r2) (φ r3) (φ r4) (φ z) = gap5 o r0 r1 r2 r3 r4 z := by
  unfold gap5
  rw [cy_map Q φ h o h0 hz h1, cy_map Q φ h o h1 hz h2, cy_map Q φ h o h2 hz h3, cy_map Q φ h o h3 hz h4]
theorem gap33_map (o : Bool) {r0 r1 r2 a b : Nat} (h0 : Q r0) (h1 : Q r1) (h2 : Q r2) (ha : Q a) (hb : Q b) : gap33 o (φ r0) (φ r1) (φ r2) (φ a) (φ b) = gap33 o r0 r1 r2 a b := by
  unfold gap33 gap3 pre3
  rw [cy_map Q φ h o h0 ha h1, cy_map Q φ h o h1 ha h2, cy_map Q φ h o h0 hb h1, cy_map Q φ h o h1 hb h2]
  cases cy o r0 a r1
  · cases cy o r1 a r2
    · simp only [Bool.cond_false]; rw [cy_map Q φ h o h2 ha hb]
    · simp only [Bool.cond_false, Bool.cond_true]; rw [cy_map Q φ h o h1 ha hb]
  · simp only [Bool.cond_true]; rw [cy_map Q φ h o h0 ha hb]
theorem t0_map {u v w z : Nat} (hu : Q u) (hv : Q v) (hw : Q w) (hz : Q z) (c d : Nat) : t0 (φ u) (φ v) (φ w) (φ z) c d = t0 u v w z c d := by
  unfold t0
  rw [h u w v hu hw hv, h u z v hu hz hv]
theorem t1_map (T : List (List (List (List Nat)))) (o : Bool) {r0 r1 r2 r3 r4 z z' : Nat} (h0 : Q r0) (h1 : Q r1) (h2 : Q r2) (h3 : Q r3) (h4 : Q r4) (hz : Q z) (hz' : Q z') (c0 c1 c2 c3 c4 c5 a b c a' b' c' : Nat) :
    t1 T o (φ r0) (φ r1) (φ r2) (φ r3) (φ r4) c0 c1 c2 c3 c4 c5 (φ z) a b c (φ z') a' b' c' = t1 T o r0 r1 r2 r3 r4 c0 c1 c2 c3 c4 c5 z a b c z' a' b' c' := by
  unfold t1
  rw [srt_map Q φ h o h0 h1 h2 h3 h4, gap5_map Q φ h o h0 h1 h2 h3 h4 hz, gap5_map Q φ h o h0 h1 h2 h3 h4 hz']
theorem t2_map (T : List (List (List Nat))) (o : Bool) {r0 r1 r2 r3 r4 z z' : Nat} (h0 : Q r0) (h1 : Q r1) (h2 : Q r2) (h3 : Q r3) (h4 : Q r4) (hz : Q z) (hz' : Q z') (c0 c1 c2 c3 a b c d a' b' c' d' : Nat) :
    t2 T o (φ r0) (φ r1) (φ r2) (φ r3) (φ r4) c0 c1 c2 c3 (φ z) a b c d (φ z') a' b' c' d' = t2 T o r0 r1 r2 r3 r4 c0 c1 c2 c3 z a b c d z' a' b' c' d' := by
  unfold t2
  rw [srt_map Q φ h o h0 h1 h2 h3 h4, gap5_map Q φ h o h0 h1 h2 h3 h4 hz, gap5_map Q φ h o h0 h1 h2 h3 h4 hz']
theorem t3_map (T : List (List (List Nat))) (o : Bool) {r0 r1 r2 u z u' z' : Nat} (h0 : Q r0) (h1 : Q r1) (h2 : Q r2) (hu : Q u) (hz : Q z) (hu' : Q u') (hz' : Q z') (c0 c1 a b c d a' b' c' d' : Nat) :
    t3 T o (φ r0) (φ r1) (φ r2) c0 c1 (φ u) (φ z) a b c d (φ u') (φ z') a' b' c' d' = t3 T o r0 r1 r2 c0 c1 u z a b c d u' z' a' b' c' d' := by
  unfold t3
  rw [cy_map Q φ h o h0 h1 h2, gap33_map Q φ h o h0 h1 h2 hu hz, gap33_map Q φ h o h0 h1 h2 hu' hz']
end
section
variable {ι κ : Type} (Q : Nat → Prop) (φ : Nat → Nat) (h : ∀ u v w, Q u → Q v → Q w → cyc (φ u) (φ v) (φ w) = cyc u v w)
  (x : ι → Nat) (y : κ → Nat) (c : ι → κ → Nat) (x' : ι → Nat) (y' : κ → Nat)
include h
theorem G_cyc (i0 i1 i2 : ι) (j0 j1 j2 j3 : κ) (a0 : Q (x i0)) (a1 : Q (x i1)) (a2 : Q (x i2)) (b0 : Q (y j0)) (b1 : Q (y j1)) (b2 : Q (y j2)) (b3 : Q (y j3))
    (e0 : x' i0 = φ (x i0)) (e1 : x' i1 = φ (x i1)) (e2 : x' i2 = φ (x i2)) (d0 : y' j0 = φ (y j0)) (d1 : y' j1 = φ (y j1)) (d2 : y' j2 = φ (y j2)) (d3 : y' j3 = φ (y j3)) :
    G x' y' c i0 i1 i2 j0 j1 j2 j3 = G x y c i0 i1 i2 j0 j1 j2 j3 := by
  have k0 : T0 x' y' c i0 i1 j0 j1 = T0 x y c i0 i1 j0 j1 := by
    unfold T0; rw [e0, e1, d0, d1]; exact t0_map Q φ h a0 b0 a1 b1 _ _
  have k1 : ∀ w o, T1 x' y' c w o i0 i1 i2 j0 j1 j2 j3 = T1 x y c w o i0 i1 i2 j0 j1 j2 j3 := by
    intro w o
    unfold T1; rw [e0, e1, e2, d0, d1, d2, d3]
    cases w
    · exact t1_map Q φ h _ o a0 a1 a2 b0 b1 b2 b3 _ _ _ _ _ _ _ _ _ _ _ _
    · exact t1_map Q φ h _ o a0 a1 b0 a2 b1 b2 b3 _ _ _ _ _ _ _ _ _ _ _ _
  have k2 : ∀ o, T2 x' y' c o i0 i1 i2 j0 j1 j2 j3 = T2 x y c o i0 i1 i2 j0 j1 j2 j3 := by
    intro o
    unfold T2; rw [e0, e1, e2, d0, d1, d2, d3]
    exact t2_map Q φ h _ o a0 b0 b1 b2 b3 a1 a2 _ _ _ _ _ _ _ _ _ _ _ _
  have k3 : ∀ o, T3 x' y' c o i0 i1 i2 j0 j1 j2 j3 = T3 x y c o i0 i1 i2 j0 j1 j2 j3 := by
    intro o
    unfold T3; rw [e0, e1, e2, d0, d1, d2, d3]
    exact t3_map Q φ h _ o a0 b0 b1 a1 b2 a2 b3 _ _ _ _ _ _ _ _ _ _
  unfold G E0
  rw [k0, bs_ext fun w => bs_ext (k1 w), bs_ext k2, bs_ext k3]
theorem H_cyc (i0 i1 i2 : ι) (j0 j1 j2 j3 : κ) (a0 : Q (x i0)) (a1 : Q (x i1)) (a2 : Q (x i2)) (b0 : Q (y j0)) (b1 : Q (y j1)) (b2 : Q (y j2)) (b3 : Q (y j3))
    (e0 : x' i0 = φ (x i0)) (e1 : x' i1 = φ (x i1)) (e2 : x' i2 = φ (x i2)) (d0 : y' j0 = φ (y j0)) (d1 : y' j1 = φ (y j1)) (d2 : y' j2 = φ (y j2)) (d3 : y' j3 = φ (y j3)) :
    H x' y' c i0 i1 i2 j0 j1 j2 j3 = H x y c i0 i1 i2 j0 j1 j2 j3 := by
  unfold H
  refine sym3_congr (P := fun i => Q (x i) ∧ x' i = φ (x i)) ?_ ⟨a0, e0⟩ ⟨a1, e1⟩ ⟨a2, e2⟩
  intro k0 k1 k2 h0 h1 h2
  refine sym4_congr (P := fun j => Q (y j) ∧ y' j = φ (y j)) ?_ ⟨b0, d0⟩ ⟨b1, d1⟩ ⟨b2, d2⟩ ⟨b3, d3⟩
  intro l0 l1 l2 l3 g0 g1 g2 g3
  exact G_cyc Q φ h x y c x' y' k0 k1 k2 l0 l1 l2 l3 h0.1 h1.1 h2.1 g0.1 g1.1 g2.1 g3.1 h0.2 h1.2 h2.2 g0.2 g1.2 g2.2 g3.2
end

/-! ## Ranks -/
/-- number of elements of the list below `z` -/
def rk : List Nat → Nat → Nat
  | [], _ => 0
  | u :: P, z => (if u < z then 1 else 0) + rk P z
theorem rk_le {z w : Nat} (h : z ≤ w) : ∀ P, rk P z ≤ rk P w
  | [] => Nat.le_refl _
  | u :: P => by
    have := rk_le h P
    simp only [rk]
    split <;> split <;> omega
theorem rk_lt {z w : Nat} (h : z < w) : ∀ P, z ∈ P → rk P z < rk P w
  | u :: P, hz => by
    have h1 := rk_le (Nat.le_of_lt h) P
    simp only [rk]
    rcases List.mem_cons.1 hz with e | e
    · subst e; simp only [Nat.lt_irrefl, h, ite_true, ite_false]; omega
    · have := rk_lt h P e
      split <;> split <;> omega
theorem rk_length (z : Nat) : ∀ P, rk P z ≤ P.length
  | [] => Nat.le_refl _
  | u :: P => by
    have := rk_length z P
    simp only [rk, List.length_cons]
    split <;> omega
theorem rk_lt_length (z : Nat) : ∀ P, z ∈ P → rk P z < P.length
  | u :: P, hz => by
    simp only [rk, List.length_cons]
    rcases List.mem_cons.1 hz with e | e
    · subst e; have := rk_length z P; simp only [Nat.lt_irrefl, ite_false]; omega
    · have := rk_lt_length z P e
      split <;> omega
theorem blt_eq (a b : Nat) : Nat.blt a b = decide (a < b) := by
  cases h : Nat.blt a b
  · have : ¬ a < b := fun hl => by have := Nat.ble_eq_true_of_le hl; rw [show Nat.blt a b = Nat.ble (a + 1) b from rfl] at h; rw [h] at this; exact Bool.noConfusion this
    simp [this]
  · have : a < b := Nat.le_of_ble_eq_true h
    simp [this]
theorem rk_blt {P : List Nat} {z w : Nat} (hz : z ∈ P) (_ : w ∈ P) : Nat.blt (rk P z) (rk P w) = Nat.blt z w := by
  rw [blt_eq, blt_eq]
  congr 1
  apply propext
  constructor
  · intro h
    rcases Nat.lt_or_ge z w with h1 | h1
    · exact h1
    · have := rk_le h1 P; omega
  · intro h; exact rk_lt h P hz
theorem rk_cyc {P : List Nat} {u v w : Nat} (hu : u ∈ P) (hv : v ∈ P) (hw : w ∈ P) : cyc (rk P u) (rk P v) (rk P w) = cyc u v w := by
  unfold cyc
  rw [rk_blt hu hv, rk_blt hv hw, rk_blt hw hu]
theorem rk_ne {P : List Nat} {z w : Nat} (hz : z ∈ P) (hw : w ∈ P) (h : z ≠ w) : rk P z ≠ rk P w := by
  rcases Nat.lt_or_ge z w with h1 | h1
  · have := rk_lt h1 P hz; omega
  · have := rk_lt (show w < z by omega) P hw; omega

/-! ## Rotations of seven points -/
def rot (r u : Nat) : Nat := Nat.mod (Nat.add u r) 7
def seven : List Nat := [0, 1, 2, 3, 4, 5, 6]
theorem mem_seven {r : Nat} (h : r < 7) : r ∈ seven := by
  have : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 := by omega
  simp [seven, this]
theorem rot_cyc : ∀ r u v w, r < 7 → u < 7 → v < 7 → w < 7 → cyc (rot r u) (rot r v) (rot r w) = cyc u v w := by
  have h : (seven.all fun r => seven.all fun u => seven.all fun v => seven.all fun w => cyc (rot r u) (rot r v) (rot r w) == cyc u v w) = true := by decide +kernel
  intro r u v w hr hu hv hw
  have h1 := List.all_eq_true.1 h r (mem_seven hr)
  have h2 := List.all_eq_true.1 h1 u (mem_seven hu)
  have h3 := List.all_eq_true.1 h2 v (mem_seven hv)
  have h4 := List.all_eq_true.1 h3 w (mem_seven hw)
  exact eq_of_beq h4

/-- positions of the first part in the five cyclic orders -/
def wa : Nat → List Nat
  | 0 => [0, 1, 2]
  | 1 => [0, 1, 3]
  | 2 => [0, 1, 4]
  | 3 => [0, 1, 5]
  | _ => [0, 2, 4]
def wb : Nat → List Nat
  | 0 => [3, 4, 5, 6]
  | 1 => [2, 4, 5, 6]
  | 2 => [2, 3, 5, 6]
  | 3 => [2, 3, 4, 6]
  | _ => [1, 3, 5, 6]
def five : List Nat := [0, 1, 2, 3, 4]
def eq3 (A : List Nat) (u v w : Nat) : Bool := Nat.beq u (ent A 0) && (Nat.beq v (ent A 1) && Nat.beq w (ent A 2))
def eq4 (A : List Nat) (u v w z : Nat) : Bool := eq3 A u v w && Nat.beq z (ent A 3)
/-- `u, v, w` are the elements of `A` in some order -/
def mt (A : List Nat) (u v w : Nat) : Bool := eq3 A u v w || (eq3 A u w v || (eq3 A v u w || (eq3 A v w u || (eq3 A w u v || eq3 A w v u))))
def mt4 (A : List Nat) (u v w z : Nat) : Bool :=
  eq4 A u v w z || (eq4 A u v z w || (eq4 A u w v z || (eq4 A u w z v || (eq4 A u z v w || (eq4 A u z w v || (eq4 A v u w z || (eq4 A v u z w || (eq4 A v w u z || (eq4 A v w z u || (eq4 A v z u w || (eq4 A v z w u || (eq4 A w u v z || (eq4 A w u z v || (eq4 A w v u z || (eq4 A w v z u || (eq4 A w z u v || (eq4 A w z v u || (eq4 A z u v w || (eq4 A z u w v || (eq4 A z v u w || (eq4 A z v w u || (eq4 A z w u v || (eq4 A z w v u)))))))))))))))))))))))
def ne1 (u : Nat) (L : List Nat) : Bool := L.all fun v => !(Nat.beq u v)
theorem ne1_of {u : Nat} {L : List Nat} (h : ∀ v, v ∈ L → u ≠ v) : ne1 u L = true := by
  apply List.all_eq_true.2
  intro v hv
  cases e : Nat.beq u v
  · rfl
  · exact absurd (Nat.eq_of_beq_eq_true e) (h v hv)
def allGood3 : Bool :=
  seven.all fun r0 => seven.all fun r1 => !(ne1 r1 [r0]) || seven.all fun r2 => !(ne1 r2 [r0, r1]) || seven.any fun r => five.any fun w => mt (wa w) (rot r r0) (rot r r1) (rot r r2)
def allGood4 : Bool :=
  five.all fun w => seven.all fun s0 => !(ne1 s0 (wa w)) || seven.all fun s1 => !(ne1 s1 (s0 :: wa w)) || seven.all fun s2 => !(ne1 s2 (s1 :: s0 :: wa w)) || seven.all fun s3 => !(ne1 s3 (s2 :: s1 :: s0 :: wa w)) ||
    mt4 (wb w) s0 s1 s2 s3
theorem allGood3_true : allGood3 = true := by decide +kernel
theorem allGood4_true : allGood4 = true := by decide +kernel
end BookCrossing.Flag
