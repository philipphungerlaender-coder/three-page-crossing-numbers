import BookCrossing.Flag.Config
/-! Reduction to four cyclic orders of the six vertices: the terms only depend on the cyclic order, and the sum over all orders does not depend on the names of the vertices. -/
namespace BookCrossing.Flag
open BookCrossing BookCrossing.Num

/-! ## The terms only depend on `cyc` -/
section
variable {ι κ : Type} (Q : Nat → Prop) (φ : Nat → Nat) (h : ∀ u v w, Q u → Q v → Q w → cyc (φ u) (φ v) (φ w) = cyc u v w)
  (x : ι → Nat) (y : κ → Nat) (c : ι → κ → Nat) (x' : ι → Nat) (y' : κ → Nat)
include h
theorem G_cyc (i0 i1 i2 : ι) (j0 j1 j2 : κ) (a0 : Q (x i0)) (a1 : Q (x i1)) (a2 : Q (x i2)) (b0 : Q (y j0)) (b1 : Q (y j1)) (b2 : Q (y j2))
    (e0 : x' i0 = φ (x i0)) (e1 : x' i1 = φ (x i1)) (e2 : x' i2 = φ (x i2)) (d0 : y' j0 = φ (y j0)) (d1 : y' j1 = φ (y j1)) (d2 : y' j2 = φ (y j2)) :
    G x' y' c i0 i1 i2 j0 j1 j2 = G x y c i0 i1 i2 j0 j1 j2 := by
  unfold G T2 T0 T1 T3
  rw [e0, e1, e2, d0, d1, d2]
  unfold t0 t1 t3 gap1 gap3
  simp only [h _ _ _, a0, a1, a2, b0, b1, b2]
theorem H_cyc (i0 i1 i2 : ι) (j0 j1 j2 : κ) (a0 : Q (x i0)) (a1 : Q (x i1)) (a2 : Q (x i2)) (b0 : Q (y j0)) (b1 : Q (y j1)) (b2 : Q (y j2))
    (e0 : x' i0 = φ (x i0)) (e1 : x' i1 = φ (x i1)) (e2 : x' i2 = φ (x i2)) (d0 : y' j0 = φ (y j0)) (d1 : y' j1 = φ (y j1)) (d2 : y' j2 = φ (y j2)) :
    H x' y' c i0 i1 i2 j0 j1 j2 = H x y c i0 i1 i2 j0 j1 j2 := by
  unfold H
  refine sym3_congr (P := fun i => Q (x i) ∧ x' i = φ (x i)) ?_ ⟨a0, e0⟩ ⟨a1, e1⟩ ⟨a2, e2⟩
  intro k0 k1 k2 h0 h1 h2
  refine sym3_congr (P := fun j => Q (y j) ∧ y' j = φ (y j)) ?_ ⟨b0, d0⟩ ⟨b1, d1⟩ ⟨b2, d2⟩
  intro l0 l1 l2 g0 g1 g2
  exact G_cyc Q φ h x y c x' y' k0 k1 k2 l0 l1 l2 h0.1 h1.1 h2.1 g0.1 g1.1 g2.1 h0.2 h1.2 h2.2 g0.2 g1.2 g2.2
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

/-! ## Rotations of six points -/
def rot (r u : Nat) : Nat := Nat.mod (Nat.add u r) 6
def six : List Nat := [0, 1, 2, 3, 4, 5]
theorem mem_six {r : Nat} (h : r < 6) : r ∈ six := by
  have : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 := by omega
  simp [six, this]
theorem rot_cyc : ∀ r u v w, r < 6 → u < 6 → v < 6 → w < 6 → cyc (rot r u) (rot r v) (rot r w) = cyc u v w := by
  have h : (six.all fun r => six.all fun u => six.all fun v => six.all fun w => cyc (rot r u) (rot r v) (rot r w) == cyc u v w) = true := by decide +kernel
  intro r u v w hr hu hv hw
  have h1 := List.all_eq_true.1 h r (mem_six hr)
  have h2 := List.all_eq_true.1 h1 u (mem_six hu)
  have h3 := List.all_eq_true.1 h2 v (mem_six hv)
  have h4 := List.all_eq_true.1 h3 w (mem_six hw)
  exact eq_of_beq h4

/-- positions of the first part in the four cyclic orders -/
def wa : Nat → List Nat
  | 0 => [0, 1, 2]
  | 1 => [0, 1, 3]
  | 2 => [0, 1, 4]
  | _ => [0, 2, 4]
def wb : Nat → List Nat
  | 0 => [3, 4, 5]
  | 1 => [2, 4, 5]
  | 2 => [2, 3, 5]
  | _ => [1, 3, 5]
def eq3 (A : List Nat) (u v w : Nat) : Bool := Nat.beq u (ent A 0) && (Nat.beq v (ent A 1) && Nat.beq w (ent A 2))
/-- `u, v, w` are the elements of `A` in some order -/
def mt (A : List Nat) (u v w : Nat) : Bool := eq3 A u v w || (eq3 A u w v || (eq3 A v u w || (eq3 A v w u || (eq3 A w u v || eq3 A w v u))))
def good (r0 r1 r2 s0 s1 s2 : Nat) : Bool :=
  six.any fun r => [0, 1, 2, 3].any fun w => mt (wa w) (rot r r0) (rot r r1) (rot r r2) && mt (wb w) (rot r s0) (rot r s1) (rot r s2)
def ne1 (u : Nat) (L : List Nat) : Bool := L.all fun v => !(Nat.beq u v)
theorem ne1_of {u : Nat} {L : List Nat} (h : ∀ v, v ∈ L → u ≠ v) : ne1 u L = true := by
  apply List.all_eq_true.2
  intro v hv
  cases e : Nat.beq u v
  · rfl
  · exact absurd (Nat.eq_of_beq_eq_true e) (h v hv)
def allGood : Bool :=
  six.all fun r0 => six.all fun r1 => !(ne1 r1 [r0]) || six.all fun r2 => !(ne1 r2 [r0, r1]) || six.all fun s0 => !(ne1 s0 [r0, r1, r2]) ||
    six.all fun s1 => !(ne1 s1 [r0, r1, r2, s0]) || six.all fun s2 => !(ne1 s2 [r0, r1, r2, s0, s1]) || good r0 r1 r2 s0 s1 s2
theorem allGood_true : allGood = true := by decide +kernel
end BookCrossing.Flag
