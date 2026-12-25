import BookCrossing.Flag.EvalSound
import BookCrossing.Flag.Config
/-! For fixed positions of the six vertices, one evaluation in the kernel proves the inequality for all `3 ^ 9` choices of the pages. -/
namespace BookCrossing.Flag
open BookCrossing BookCrossing.Num

/-- number of the variable for the edge between `i` and `j`; the edges `0 0`, `1 1`, `2 2` have the numbers 6, 7, 8 -/
def ed (i j : Nat) : Nat := ent [6, 0, 1, 2, 7, 3, 4, 5, 8] (Nat.add (Nat.mul 3 i) j)
def cf (f : Nat → Nat) (i j : Nat) : Nat := f (ed i j)
/-- the values of the variables 6, 7, 8 -/
def env (a b c : Nat) : Nat → Nat := ent [0, 0, 0, 0, 0, 0, a, b, c]

def sym3N (f : Nat → Nat → Nat → Nat) : Nat := Nat.add (Nat.add (Nat.add (f 0 1 2) (f 0 2 1)) (Nat.add (f 1 0 2) (f 1 2 0))) (Nat.add (f 2 0 1) (f 2 1 0))
def half3N (f : Nat → Nat → Nat → Nat) : Nat := Nat.add (Nat.add (f 0 1 2) (f 1 0 2)) (f 2 0 1)
section
variable (x y v : Nat → Nat)
def n0 (i0 i1 j0 j1 : Nat) : Nat := M0 (x i0) (y j0) (x i1) (y j1) (ed i0 j0) (ed i1 j1) v
def n1 (F : Fun) (i0 i1 i2 j0 j1 j2 : Nat) : Nat :=
  M1 F (x i0) (x i1) (x i2) (y j0) (y j1) (y j2) (ed i0 j0) (ed i1 j0) (ed i2 j0) (ed i0 j1) (ed i1 j1) (ed i2 j1) (ed i0 j2) (ed i1 j2) (ed i2 j2) v
def n2 (F : Fun) (i0 i1 i2 j0 j1 j2 : Nat) : Nat :=
  M1 F (y j0) (y j1) (y j2) (x i0) (x i1) (x i2) (ed i0 j0) (ed i0 j1) (ed i0 j2) (ed i1 j0) (ed i1 j1) (ed i1 j2) (ed i2 j0) (ed i2 j1) (ed i2 j2) v
def n3 (F : Fun) (i0 i1 i2 j0 j1 j2 : Nat) : Nat :=
  M3 F (x i0) (y j0) (x i1) (y j1) (x i2) (y j2) (ed i0 j0) (ed i1 j2) (ed i2 j1) (ed i1 j0) (ed i0 j1) (ed i1 j1) (ed i2 j0) (ed i0 j2) (ed i2 j2) v
/-- half of the sum of the three kinds of terms over all orders -/
def nT (F : Fun) : Nat :=
  Nat.add (Nat.add (sym3N fun i0 i1 i2 => half3N (n1 x y v F i0 i1 i2)) (sym3N fun j0 j1 j2 => half3N fun i0 i1 i2 => n2 x y v F i0 i1 i2 j0 j1 j2)) (sym3N fun i0 i1 i2 => half3N (n3 x y v F i0 i1 i2))
/-- The values of `H` for all choices of the pages of six edges are the digits of the difference `ZP - ZN`. -/
noncomputable def ZP : Nat := Nat.add (Nat.mul cA (sym3N fun i0 i1 _ => sym3N fun j0 j1 _ => n0 x y v i0 i1 j0 j1)) (Nat.mul 2 (nT x y v fB))
noncomputable def ZN : Nat := Nat.add (Nat.mul (Nat.mul 36 cB) (ones 48 6)) (Nat.mul 2 (nT x y v fA))
noncomputable def okS : Bool := okN (Nat.mul (Nat.pow 2 47) (ones 48 6)) (Nat.sub (Nat.add (ZP x y v) (Nat.mul (Nat.pow 2 47) (ones 48 6))) (ZN x y v))
end
/-- the check for all pages of the edges 6, 7, 8 -/
noncomputable def okW (x y : Nat → Nat) : Bool := [0, 1, 2].all fun a => [0, 1, 2].all fun b => [0, 1, 2].all fun c => okS x y (env a b c)

/-! ## The digits -/
/-- three different numbers below 3 -/
def P3 (a b c : Nat) : Prop := (a = 0 ∧ b = 1 ∧ c = 2) ∨ (a = 0 ∧ b = 2 ∧ c = 1) ∨ (a = 1 ∧ b = 0 ∧ c = 2) ∨ (a = 1 ∧ b = 2 ∧ c = 0) ∨ (a = 2 ∧ b = 0 ∧ c = 1) ∨ (a = 2 ∧ b = 1 ∧ c = 0)
instance (a b c : Nat) : Decidable (P3 a b c) := by unfold P3; infer_instance
theorem sym3_P {f g : Nat → Nat → Nat → Int} (h : ∀ a b c, P3 a b c → f a b c = g a b c) : sym3 f 0 1 2 = sym3 g 0 1 2 := by
  simp only [sym3]
  rw [h 0 1 2 (by decide), h 0 2 1 (by decide), h 1 0 2 (by decide), h 1 2 0 (by decide), h 2 0 1 (by decide), h 2 1 0 (by decide)]
theorem half3_P {f g : Nat → Nat → Nat → Int} (h : ∀ a b c, P3 a b c → f a b c = g a b c) : half3 f 0 1 2 = half3 g 0 1 2 := by
  simp only [half3]
  rw [h 0 1 2 (by decide), h 1 0 2 (by decide), h 2 0 1 (by decide)]

/-- the sum over all choices of six pages -/
def S (v : Nat → Nat) (F : (Nat → Nat) → Int) : Int := PS (down 9) F v
/-- the variables 6, 7, 8 are fixed -/
theorem S_eq (v : Nat → Nat) (F : (Nat → Nat) → Int) : S v F = PS (down 6) F v := by
  have hu : ∀ e, upd v e (v e) = v := by
    intro e; funext i; simp only [upd]; split
    · rename_i h; rw [h]
    · rfl
  show st 8 (v 8) (fun a => st 7 (upd v 8 a 7) fun b => st 6 (upd (upd v 8 a) 7 b 6) fun c => PS (down 6) F (upd (upd (upd v 8 a) 7 b) 6 c)) = _
  show PS (down 6) F (upd (upd (upd v 8 (v 8)) 7 (upd v 8 (v 8) 7)) 6 (upd (upd v 8 (v 8)) 7 (upd v 8 (v 8) 7) 6)) = _
  rw [hu, hu, hu]

section
variable (v : Nat → Nat)
theorem S_add (F K : (Nat → Nat) → Int) : S v (fun f => F f + K f) = S v F + S v K := PS_add _ _ _ _
theorem S_smul (r : Int) (F : (Nat → Nat) → Int) : S v (fun f => r * F f) = r * S v F := PS_smul _ _ _ _
theorem S_sub (F K : (Nat → Nat) → Int) : S v (fun f => F f - K f) = S v F - S v K := by
  have h1 := S_add v F fun f => (-1) * K f
  rw [S_smul] at h1
  have h2 : (fun f => F f - K f) = fun f => F f + (-1) * K f := by funext f; omega
  rw [h2, h1]; omega
theorem PS_const_arg (r : Int) : ∀ (L : List Nat) (f f' : Nat → Nat), PS L (fun _ => r) f = PS L (fun _ => r) f'
  | [], _, _ => rfl
  | e :: L, f, f' => by
    simp only [PS]
    have h : ∀ g, (fun x => PS L (fun _ => r) (upd g e x)) = fun _ => PS L (fun _ => r) f := fun g => funext fun x => PS_const_arg r L _ _
    rw [h f, h f']; exact st_const _ _ _ _
theorem S_const (r : Int) : S v (fun _ => r) = r * Int.ofNat (ones 48 6) := by
  have h1 := S_smul v r fun _ => 1
  have h2 := pack_eq_PS 6 (fun _ => 1) (Nat.le_refl 6)
  rw [pack_ones, PS_const_arg _ _ _ v] at h2
  have h3 : S v (fun _ => 1) = Int.ofNat (ones 48 6) := by rw [S_eq]; exact h2.symm
  rw [h3] at h1
  simpa using h1
theorem S_sym3 {α : Type} (F : α → α → α → (Nat → Nat) → Int) (a b c : α) : S v (fun f => sym3 (fun p q r => F p q r f) a b c) = sym3 (fun p q r => S v (F p q r)) a b c := by
  simp only [sym3, S_add]
theorem S_half3 {α : Type} (F : α → α → α → (Nat → Nat) → Int) (a b c : α) : S v (fun f => half3 (fun p q r => F p q r f) a b c) = half3 (fun p q r => S v (F p q r)) a b c := by
  simp only [half3, S_add]
end

section
variable (x y v : Nat → Nat) (hv : ∀ e, v e < 3)
include hv
theorem S_T0 {i0 i1 i2 j0 j1 j2 : Nat} (hi : P3 i0 i1 i2) (hj : P3 j0 j1 j2) : S v (fun f => T0 x y (cf f) i0 i1 j0 j1) = (n0 x y v i0 i1 j0 j1 : Int) := by
  have h : ed i0 j0 ≠ ed i1 j1 ∧ (down 9).Perm (((down 9).filter fun i => !(Nat.beq i (ed i0 j0) || Nat.beq i (ed i1 j1))) ++ [ed i0 j0, ed i1 j1]) := by
    rcases hi with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
    rcases hj with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> decide
  exact (M0_eq v hv (x i0) (y j0) (x i1) (y j1) _ _ h.1 h.2).symm
theorem S_T1 {i0 i1 i2 j0 j1 j2 : Nat} (hi : P3 i0 i1 i2) (hj : P3 j0 j1 j2) :
    S v (fun f => T1 x y (cf f) i0 i1 i2 j0 j1 j2) = (n1 x y v fA i0 i1 i2 j0 j1 j2 : Int) - (n1 x y v fB i0 i1 i2 j0 j1 j2 : Int) := by
  have h : (down 9).Perm [ed i0 j0, ed i1 j0, ed i2 j0, ed i0 j1, ed i1 j1, ed i2 j1, ed i0 j2, ed i1 j2, ed i2 j2] := by
    rcases hi with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
    rcases hj with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> decide
  exact (M1_eq v hv (x i0) (x i1) (x i2) (y j0) (y j1) (y j2) _ _ _ _ _ _ _ _ _ h).symm
theorem S_T2 {i0 i1 i2 j0 j1 j2 : Nat} (hi : P3 i0 i1 i2) (hj : P3 j0 j1 j2) :
    S v (fun f => T2 x y (cf f) i0 i1 i2 j0 j1 j2) = (n2 x y v fA i0 i1 i2 j0 j1 j2 : Int) - (n2 x y v fB i0 i1 i2 j0 j1 j2 : Int) := by
  have h : (down 9).Perm [ed i0 j0, ed i0 j1, ed i0 j2, ed i1 j0, ed i1 j1, ed i1 j2, ed i2 j0, ed i2 j1, ed i2 j2] := by
    rcases hi with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
    rcases hj with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> decide
  exact (M1_eq v hv (y j0) (y j1) (y j2) (x i0) (x i1) (x i2) _ _ _ _ _ _ _ _ _ h).symm
theorem S_T3 {i0 i1 i2 j0 j1 j2 : Nat} (hi : P3 i0 i1 i2) (hj : P3 j0 j1 j2) :
    S v (fun f => T3 x y (cf f) i0 i1 i2 j0 j1 j2) = (n3 x y v fA i0 i1 i2 j0 j1 j2 : Int) - (n3 x y v fB i0 i1 i2 j0 j1 j2 : Int) := by
  have h : (down 9).Perm [ed i2 j1, ed i1 j2, ed i0 j0, ed i1 j0, ed i0 j1, ed i1 j1, ed i2 j0, ed i0 j2, ed i2 j2] := by
    rcases hi with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
    rcases hj with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> decide
  exact (M3_eq v hv (x i0) (y j0) (x i1) (y j1) (x i2) (y j2) _ _ _ _ _ _ _ _ _ h).symm

omit hv in
theorem sym3N_cast (f : Nat → Nat → Nat → Nat) : ((sym3N f : Nat) : Int) = sym3 (fun a b c => (f a b c : Int)) 0 1 2 := by
  show ((f 0 1 2 + f 0 2 1 + (f 1 0 2 + f 1 2 0) + (f 2 0 1 + f 2 1 0) : Nat) : Int) = _
  simp only [Int.natCast_add, sym3]
omit hv in
theorem half3N_cast (f : Nat → Nat → Nat → Nat) : ((half3N f : Nat) : Int) = half3 (fun a b c => (f a b c : Int)) 0 1 2 := by
  show ((f 0 1 2 + f 1 0 2 + f 2 0 1 : Nat) : Int) = _
  simp only [Int.natCast_add, half3]
omit hv in
theorem half3_sub {α : Type} (f g : α → α → α → Int) (a b c : α) : half3 (fun p q r => f p q r - g p q r) a b c = half3 f a b c - half3 g a b c := by simp only [half3]; omega

omit hv in
theorem cast2 (a b c : Nat) : ((Nat.add (Nat.mul a b) (Nat.mul 2 c) : Nat) : Int) = (a : Int) * (b : Int) + 2 * (c : Int) := by
  show ((a * b + 2 * c : Nat) : Int) = _
  rw [Int.natCast_add, Int.natCast_mul, Int.natCast_mul]; rfl
omit hv in
theorem cast3 (a o c : Nat) : ((Nat.add (Nat.mul (Nat.mul 36 a) o) (Nat.mul 2 c) : Nat) : Int) = 36 * ((a : Int) * Int.ofNat o) + 2 * (c : Int) := by
  show ((36 * a * o + 2 * c : Nat) : Int) = _
  rw [Int.natCast_add, Int.natCast_mul, Int.natCast_mul, Int.natCast_mul, Int.mul_assoc]; rfl

theorem S_H : S v (fun f => H x y (cf f) 0 1 2 0 1 2) = (ZP x y v : Int) - (ZN x y v : Int) := by
  simp only [H_half, S_sub, S_smul, S_add, S_const]
  rw [S_sym3 v (fun i0 i1 _ f => sym3 (fun j0 j1 _ => T0 x y (cf f) i0 i1 j0 j1) 0 1 2),
    S_sym3 v (fun i0 i1 i2 f => half3 (T1 x y (cf f) i0 i1 i2) 0 1 2), S_sym3 v (fun j0 j1 j2 f => half3 (fun i0 i1 i2 => T2 x y (cf f) i0 i1 i2 j0 j1 j2) 0 1 2),
    S_sym3 v (fun i0 i1 i2 f => half3 (T3 x y (cf f) i0 i1 i2) 0 1 2)]
  have e0 := sym3_P (f := fun i0 i1 _ => S v fun f => sym3 (fun j0 j1 _ => T0 x y (cf f) i0 i1 j0 j1) 0 1 2) (g := fun i0 i1 _ => ((sym3N fun j0 j1 _ => n0 x y v i0 i1 j0 j1 : Nat) : Int)) fun i0 i1 i2 hi => by
    rw [S_sym3 v (fun j0 j1 _ f => T0 x y (cf f) i0 i1 j0 j1), sym3N_cast]
    exact sym3_P fun j0 j1 j2 hj => S_T0 x y v hv hi hj
  have e1 := sym3_P (f := fun i0 i1 i2 => S v fun f => half3 (T1 x y (cf f) i0 i1 i2) 0 1 2)
      (g := fun i0 i1 i2 => ((half3N (n1 x y v fA i0 i1 i2) : Nat) : Int) - ((half3N (n1 x y v fB i0 i1 i2) : Nat) : Int)) fun i0 i1 i2 hi => by
    rw [S_half3 v (fun j0 j1 j2 f => T1 x y (cf f) i0 i1 i2 j0 j1 j2), half3N_cast, half3N_cast, ← half3_sub]
    exact half3_P fun j0 j1 j2 hj => S_T1 x y v hv hi hj
  have e2 := sym3_P (f := fun j0 j1 j2 => S v fun f => half3 (fun i0 i1 i2 => T2 x y (cf f) i0 i1 i2 j0 j1 j2) 0 1 2)
      (g := fun j0 j1 j2 => ((half3N fun i0 i1 i2 => n2 x y v fA i0 i1 i2 j0 j1 j2 : Nat) : Int) - ((half3N fun i0 i1 i2 => n2 x y v fB i0 i1 i2 j0 j1 j2 : Nat) : Int)) fun j0 j1 j2 hj => by
    rw [S_half3 v (fun i0 i1 i2 f => T2 x y (cf f) i0 i1 i2 j0 j1 j2), half3N_cast, half3N_cast, ← half3_sub]
    exact half3_P fun i0 i1 i2 hi => S_T2 x y v hv hi hj
  have e3 := sym3_P (f := fun i0 i1 i2 => S v fun f => half3 (T3 x y (cf f) i0 i1 i2) 0 1 2)
      (g := fun i0 i1 i2 => ((half3N (n3 x y v fA i0 i1 i2) : Nat) : Int) - ((half3N (n3 x y v fB i0 i1 i2) : Nat) : Int)) fun i0 i1 i2 hi => by
    rw [S_half3 v (fun j0 j1 j2 f => T3 x y (cf f) i0 i1 i2 j0 j1 j2), half3N_cast, half3N_cast, ← half3_sub]
    exact half3_P fun j0 j1 j2 hj => S_T3 x y v hv hi hj
  rw [sym3_sub] at e1 e2 e3
  rw [e0, e1, e2, e3, ← sym3N_cast, ← sym3N_cast, ← sym3N_cast, ← sym3N_cast, ← sym3N_cast, ← sym3N_cast, ← sym3N_cast]
  have hP : (ZP x y v : Int) = (cA : Int) * ((sym3N fun i0 i1 _ => sym3N fun j0 j1 _ => n0 x y v i0 i1 j0 j1 : Nat) : Int) + 2 * (nT x y v fB : Int) := cast2 _ _ _
  have hN : (ZN x y v : Int) = 36 * ((cB : Int) * Int.ofNat (ones 48 6)) + 2 * (nT x y v fA : Int) := cast3 _ _ _
  have hT : ∀ F, (nT x y v F : Int) = ((sym3N fun i0 i1 i2 => half3N (n1 x y v F i0 i1 i2) : Nat) : Int) + ((sym3N fun j0 j1 j2 => half3N fun i0 i1 i2 => n2 x y v F i0 i1 i2 j0 j1 j2 : Nat) : Int)
      + ((sym3N fun i0 i1 i2 => half3N (n3 x y v F i0 i1 i2) : Nat) : Int) := by
    intro F
    show ((_ + _ + _ : Nat) : Int) = _
    rw [Int.natCast_add, Int.natCast_add]
  rw [hP, hN, hT, hT]
  omega
end

/-! ## Bounds for the digits -/
theorem vl_bound (p : Nat → Nat) (X a b c : Nat) : -65536 ≤ vl p X a b c ∧ vl p X a b c ≤ 65536 := by
  have h : dig X (Nat.add (Nat.add (Nat.mul 9 (p a)) (Nat.mul 3 (p b))) (p c)) < 65536 := Nat.mod_lt _ (by decide)
  unfold vl; omega
theorem mul_bound {u v : Int} (hu : -65536 ≤ u ∧ u ≤ 65536) (hv : -65536 ≤ v ∧ v ≤ 65536) : -4294967296 ≤ u * v ∧ u * v ≤ 4294967296 := by
  have h1 : 0 ≤ (65536 - u) * (65536 + v) := Int.mul_nonneg (by omega) (by omega)
  have h2 : 0 ≤ (65536 + u) * (65536 - v) := Int.mul_nonneg (by omega) (by omega)
  have h3 : 0 ≤ (65536 - u) * (65536 - v) := Int.mul_nonneg (by omega) (by omega)
  have h4 : 0 ≤ (65536 + u) * (65536 + v) := Int.mul_nonneg (by omega) (by omega)
  have e1 : (65536 - u) * (65536 + v) = 4294967296 + 65536 * v - 65536 * u - u * v := by grind
  have e2 : (65536 + u) * (65536 - v) = 4294967296 - 65536 * v + 65536 * u - u * v := by grind
  have e3 : (65536 - u) * (65536 - v) = 4294967296 - 65536 * v - 65536 * u + u * v := by grind
  have e4 : (65536 + u) * (65536 + v) = 4294967296 + 65536 * v + 65536 * u + u * v := by grind
  omega
theorem lsum_bound {α : Type} (F : α → Int) (h : ∀ a, -4294967296 ≤ F a ∧ F a ≤ 4294967296) : ∀ L : List α, -(4294967296 * (L.length : Int)) ≤ lsum F L ∧ lsum F L ≤ 4294967296 * (L.length : Int)
  | [] => by simp [lsum]
  | a :: L => by
    have h1 := h a
    have h2 := lsum_bound F h L
    simp only [lsum, List.length_cons, Int.natCast_add]; omega
theorem tb_length (x0 x1 x2 : Nat) : (tb x0 x1 x2).length ≤ 23 := by
  unfold tb
  cases Nat.beq x1 x0 <;> cases Nat.beq x2 x0 <;> cases Nat.beq x2 x1 <;> decide
theorem t1_bound (x0 x1 x2 y c0 c1 c2 z a b c z' a' b' c' : Nat) : -98784247808 ≤ t1 x0 x1 x2 y c0 c1 c2 z a b c z' a' b' c' ∧ t1 x0 x1 x2 y c0 c1 c2 z a b c z' a' b' c' ≤ 98784247808 := by
  unfold t1
  have h := lsum_bound (fun R => vl (prm c0 c1 c2) (ent R (gap1 x0 x1 x2 y z)) a b c * vl (prm c0 c1 c2) (ent R (gap1 x0 x1 x2 y z')) a' b' c') (fun R => mul_bound (vl_bound _ _ _ _ _) (vl_bound _ _ _ _ _)) (tb c0 c1 c2)
  have hl := tb_length c0 c1 c2
  cases (cyc x0 x1 x2 && cyc x2 y x0)
  · simp
  · simp only [Bool.cond_true]; omega
theorem t3_bound (x y t a b u v w a' b' u' v' w' : Nat) : -120259084288 ≤ t3 x y t a b u v w a' b' u' v' w' ∧ t3 x y t a b u v w a' b' u' v' w' ≤ 120259084288 := by
  unfold t3
  have h := lsum_bound (fun R => vl (prm t t t) (ent R (gap3 x y a b)) u v w * vl (prm t t t) (ent R (gap3 x y a' b')) u' v' w') (fun R => mul_bound (vl_bound _ _ _ _ _) (vl_bound _ _ _ _ _)) tab3
  have hl : tab3.length = 28 := by decide
  rw [hl] at h; omega
theorem t0_bound (x y u v c d : Nat) : 0 ≤ t0 x y u v c d ∧ t0 x y u v c d ≤ 1 := by
  unfold t0
  cases ((cyc x u y != cyc x v y) && Nat.beq c d) <;> simp
theorem sym3_bound {α : Type} {f : α → α → α → Int} {M : Int} (h : ∀ u v w, -M ≤ f u v w ∧ f u v w ≤ M) (a b c : α) : -(6 * M) ≤ sym3 f a b c ∧ sym3 f a b c ≤ 6 * M := by
  have h1 := h a b c
  have h2 := h a c b
  have h3 := h b a c
  have h4 := h b c a
  have h5 := h c a b
  have h6 := h c b a
  simp only [sym3]; omega
section
variable {ι κ : Type} (x : ι → Nat) (y : κ → Nat) (c : ι → κ → Nat)
/-- crude bounds; they only have to be smaller than `2 ^ 47 / 36` -/
theorem G_bound (i0 i1 i2 : ι) (j0 j1 j2 : κ) : -320000000000 ≤ G x y c i0 i1 i2 j0 j1 j2 ∧ G x y c i0 i1 i2 j0 j1 j2 ≤ 320000000000 := by
  have h0 := t0_bound (x i0) (y j0) (x i1) (y j1) (c i0 j0) (c i1 j1)
  have h1 := t1_bound (x i0) (x i1) (x i2) (y j0) (c i0 j0) (c i1 j0) (c i2 j0) (y j1) (c i0 j1) (c i1 j1) (c i2 j1) (y j2) (c i0 j2) (c i1 j2) (c i2 j2)
  have h2 := t1_bound (y j0) (y j1) (y j2) (x i0) (c i0 j0) (c i0 j1) (c i0 j2) (x i1) (c i1 j0) (c i1 j1) (c i1 j2) (x i2) (c i2 j0) (c i2 j1) (c i2 j2)
  have h3 := t3_bound (x i0) (y j0) (c i0 j0) (x i1) (y j1) (c i1 j0) (c i0 j1) (c i1 j1) (x i2) (y j2) (c i2 j0) (c i0 j2) (c i2 j2)
  have eA : (cA : Int) = 59652324 := rfl
  have eB : (cB : Int) = 3186624 := rfl
  unfold G T2 T0 T1 T3
  rw [eA, eB]
  dsimp only
  omega
theorem H_bound (i0 i1 i2 : ι) (j0 j1 j2 : κ) : -140737488355328 ≤ H x y c i0 i1 i2 j0 j1 j2 ∧ H x y c i0 i1 i2 j0 j1 j2 < 140737488355328 := by
  have h := sym3_bound (fun i0 i1 i2 => sym3_bound (G_bound x y c i0 i1 i2) j0 j1 j2) i0 i1 i2
  unfold H; omega
/-- `H` only depends on the pages of the nine edges -/
theorem H_pages (c' : ι → κ → Nat) (i0 i1 i2 : ι) (j0 j1 j2 : κ) (h : ∀ i j, (i = i0 ∨ i = i1 ∨ i = i2) → (j = j0 ∨ j = j1 ∨ j = j2) → c i j = c' i j) :
    H x y c i0 i1 i2 j0 j1 j2 = H x y c' i0 i1 i2 j0 j1 j2 := by
  unfold H
  refine sym3_congr (P := fun i => i = i0 ∨ i = i1 ∨ i = i2) ?_ (by simp) (by simp) (by simp)
  intro k0 k1 k2 h0 h1 h2
  refine sym3_congr (P := fun j => j = j0 ∨ j = j1 ∨ j = j2) ?_ (by simp) (by simp) (by simp)
  intro l0 l1 l2 g0 g1 g2
  unfold G T2 T0 T1 T3
  simp only [h _ _ h0 g0, h _ _ h0 g1, h _ _ h0 g2, h _ _ h1 g0, h _ _ h1 g1, h _ _ h1 g2, h _ _ h2 g0, h _ _ h2 g1, h _ _ h2 g2]
end

theorem okN_48 {d : Nat} {F : (Nat → Nat) → Nat} (lF : Local d F) (hF : ∀ f, F f < 2 ^ 48)
    (h : okN (Nat.mul (Nat.pow 2 47) (ones 48 d)) (pack 48 d F) = true) (f : Nat → Nat) (hf : ∀ i, i < d → f i < 3) : 2 ^ 47 ≤ F f :=
  okN_one (c := 47) lF hF h f hf

/-- the pages `f` with the values `v` for the edges 6, 7, 8 -/
def mrg (v f : Nat → Nat) : Nat → Nat := fun i => if i < 6 then f i else v i
theorem ent_lt {L : List Nat} (h : ∀ a, a ∈ L → a < 3) : ∀ e, ent L e < 3 := by
  induction L with
  | nil => intro e; show 0 < 3; decide
  | cons a L ih =>
    intro e
    cases e with
    | zero => exact h a (List.mem_cons_self)
    | succ e => exact ih (fun b hb => h b (List.mem_cons_of_mem _ hb)) e
theorem word_nonneg' (x y : Nat → Nat) (a b c : Nat) (ha : a < 3) (hb : b < 3) (hc : c < 3) (h : okS x y (env a b c) = true) (f : Nat → Nat) (hf : ∀ i, i < 6 → f i < 3) :
    0 ≤ H x y (cf (mrg (env a b c) f)) 0 1 2 0 1 2 := by
  have hv : ∀ e, env a b c e < 3 := ent_lt (by intro d hd; simp only [List.mem_cons, List.not_mem_nil, or_false] at hd; omega)
  have hv0 : mrg (env a b c) (fun _ => 0) = env a b c := by
    funext i
    unfold mrg
    split
    · rename_i hi
      match i, hi with
      | 0, _ => rfl
      | 1, _ => rfl
      | 2, _ => rfl
      | 3, _ => rfl
      | 4, _ => rfl
      | 5, _ => rfl
    · rfl
  generalize env a b c = v at *
  let D : (Nat → Nat) → Nat := fun f => Int.toNat (H x y (cf (mrg v f)) 0 1 2 0 1 2 + 140737488355328)
  have hD : ∀ f, ((D f : Nat) : Int) = H x y (cf (mrg v f)) 0 1 2 0 1 2 + 140737488355328 := fun f => Int.toNat_of_nonneg (by have := H_bound x y (cf (mrg v f)) 0 1 2 0 1 2; omega)
  have h2 : (2 : Nat) ^ 47 = 140737488355328 := by decide
  have lt : ∀ f, D f < 2 ^ (47 + 1) := by
    intro f
    have := H_bound x y (cf (mrg v f)) 0 1 2 0 1 2
    have e := hD f
    rw [Nat.pow_succ, h2]; omega
  have loc : Local 6 D := by
    intro f f' hff
    have : mrg v f = mrg v f' := by
      funext i
      unfold mrg
      split
      · rename_i hi; exact hff i hi
      · rfl
    show Int.toNat _ = Int.toNat _
    rw [this]
  have e : ((pack 48 6 D : Nat) : Int) = (ZP x y v : Int) - (ZN x y v : Int) + ((Nat.mul (Nat.pow 2 47) (ones 48 6) : Nat) : Int) := by
    rw [pack_eq_PS 6 D (Nat.le_refl 6)]
    have h1 := S_add v (fun f => H x y (cf f) 0 1 2 0 1 2) fun _ => 140737488355328
    rw [S_H x y v hv, S_const, S_eq] at h1
    have h3 : (fun f => ((D f : Nat) : Int)) = fun f => H x y (cf (mrg v f)) 0 1 2 0 1 2 + 140737488355328 := funext hD
    rw [h3]
    have h4 : ∀ o : Nat, (140737488355328 : Int) * Int.ofNat o = ((Nat.mul (Nat.pow 2 47) o : Nat) : Int) := by
      intro o
      show (140737488355328 : Int) * (o : Int) = ((2 ^ 47 * o : Nat) : Int)
      rw [h2, Int.natCast_mul]; rfl
    rw [← h4, ← h1]
    have h5 := PS_arg (mrg v) (down 6) (fun f => H x y (cf f) 0 1 2 0 1 2 + 140737488355328) (fun _ => 0)
      (fun f e x he => by
        have := mem_down he
        funext i
        simp only [mrg, upd]
        by_cases e1 : i = e
        · subst e1; simp [this]
        · simp [e1])
      (fun f e he => by have := mem_down he; simp [mrg, this])
    rw [hv0] at h5
    exact h5
  have e' : pack 48 6 D = Nat.sub (Nat.add (ZP x y v) (Nat.mul (Nat.pow 2 47) (ones 48 6))) (ZN x y v) := by
    show _ = ZP x y v + Nat.mul (Nat.pow 2 47) (ones 48 6) - ZN x y v
    omega
  unfold okS at h
  rw [← e'] at h
  have := okN_48 loc lt h f hf
  have e1 := hD f
  omega
theorem mem_three {a : Nat} (h : a < 3) : a ∈ [0, 1, 2] := by
  have : a = 0 ∨ a = 1 ∨ a = 2 := by omega
  simpa using this
/-- One evaluation proves the inequality for the positions `x, y` and all choices of the pages. -/
theorem word_nonneg (x y : Nat → Nat) (h : okW x y = true) (f : Nat → Nat) (hf : ∀ i, f i < 3) : 0 ≤ H x y (cf f) 0 1 2 0 1 2 := by
  have h1 := List.all_eq_true.1 h (f 6) (mem_three (hf 6))
  have h2 := List.all_eq_true.1 h1 (f 7) (mem_three (hf 7))
  have h3 := List.all_eq_true.1 h2 (f 8) (mem_three (hf 8))
  have h4 := word_nonneg' x y (f 6) (f 7) (f 8) (hf 6) (hf 7) (hf 8) h3 f fun i _ => hf i
  have h5 : H x y (cf (mrg (env (f 6) (f 7) (f 8)) f)) 0 1 2 0 1 2 = H x y (cf f) 0 1 2 0 1 2 := by
    apply H_pages
    intro i j hi hj
    rcases hi with rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl <;> rfl
  rw [h5] at h4; exact h4
end BookCrossing.Flag
