import BookCrossing.Num.Pack
/-! The crossing predicate and the number of crossings of two vertices; sums of natural numbers. -/
namespace BookCrossing.Num
open BookCrossing

/-- A b-vertex in gap `g` and a later b-vertex in gap `h`: do the edges to `a i` and `a j` cross? -/
def K (g h i j : Nat) : Bool :=
  bif Nat.blt i g then Nat.blt i j && Nat.blt j g
  else ((Nat.ble h i) != (Nat.ble g j && Nat.blt j i)) && !(Nat.beq i j)

/-- the table `S ↦ ∑ i ∈ S, w i` -/
def addN (w : Nat → Nat) : (d : Nat) → Nat → T Nat d
  | 0, a => a
  | d + 1, a => (addN w d a, addN w d (Nat.add a (w d)))
/-- the table of `S ↦ [j ∈ S]` -/
def ind (m j : Nat) : T Nat m := addN (fun i => bif Nat.beq i j then 1 else 0) m 0

/-- `∑ i < n, F i` for natural numbers -/
def sumN : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | n + 1, F => sumN n F + F n

theorem sumN_congr {n : Nat} {F G : Nat → Nat} (h : ∀ i, i < n → F i = G i) : sumN n F = sumN n G := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [sumN]; rw [ih fun i hi => h i (by omega), h n (by omega)]
theorem sumN_add (n : Nat) (F G : Nat → Nat) : sumN n (fun i => F i + G i) = sumN n F + sumN n G := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [sumN, ih]; omega
theorem sumN_zero (n : Nat) : sumN n (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [sumN, ih]
theorem sumN_mul (n c : Nat) (F : Nat → Nat) : sumN n (fun i => c * F i) = c * sumN n F := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [sumN, ih, Nat.mul_add]
theorem sumN_comm (m n : Nat) (F : Nat → Nat → Nat) : sumN m (fun i => sumN n fun j => F i j) = sumN n fun j => sumN m fun i => F i j := by
  induction m with
  | zero => exact (sumN_zero n).symm
  | succ m ih => simp only [sumN, ih, sumN_add]
theorem sumN_le {n : Nat} {F G : Nat → Nat} (h : ∀ i, i < n → F i ≤ G i) : sumN n F ≤ sumN n G := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih => exact Nat.add_le_add (ih fun i hi => h i (by omega)) (h n (by omega))
theorem sumN_const (n c : Nat) : sumN n (fun _ => c) = n * c := by
  induction n with
  | zero => simp [sumN]
  | succ n ih => simp only [sumN, ih, Nat.succ_mul]

/-- crossings between the edges at a vertex in gap `g` and the edges at a later vertex in gap `h`, for `m` a-vertices -/
def cnt (m g h : Nat) (f f' : Nat → Nat) : Nat := sumN m fun i => sumN m fun j => bif (f i == f' j) && K g h i j then 1 else 0

theorem look_addN (w : Nat → Nat) : ∀ (d a : Nat) (s : Nat → Bool), look d (addN w d a) s = a + sumN d fun i => bif s i then w i else 0
  | 0, a, s => rfl
  | d + 1, a, s => by
    show look d (bif s d then addN w d (a + w d) else addN w d a) s = a + (sumN d (fun i => bif s i then w i else 0) + bif s d then w d else 0)
    cases s d
    · show look d (addN w d a) s = _
      rw [look_addN w d a s]; simp only [Bool.cond_false]; omega
    · show look d (addN w d (a + w d)) s = _
      rw [look_addN w d _ s]; simp only [Bool.cond_true]; omega

theorem look_ind (m j : Nat) (hj : j < m) (s : Nat → Bool) : look m (ind m j) s = bif s j then 1 else 0 := by
  rw [ind, look_addN, Nat.zero_add]
  induction m with
  | zero => omega
  | succ m ih =>
    simp only [sumN]
    by_cases e : j < m
    · rw [ih e]
      have : Nat.beq m j = false := by rw [Bool.eq_false_iff]; intro h; have := Nat.eq_of_beq_eq_true h; omega
      rw [this]; cases s m <;> simp
    · have e2 : j = m := by omega
      subst e2
      have z : sumN j (fun i => bif s i then bif Nat.beq i j then 1 else 0 else 0) = 0 := by
        rw [sumN_congr (G := fun _ => 0), sumN_zero]
        intro i hi
        have : Nat.beq i j = false := by rw [Bool.eq_false_iff]; intro h; have := Nat.eq_of_beq_eq_true h; omega
        rw [this]; cases s i <;> rfl
      have b : Nat.beq j j = true := Nat.beq_refl j
      rw [z, b]; cases s j <;> rfl

theorem pack_sumN (b d : Nat) (F : Nat → (Nat → Nat) → Nat) : ∀ n, pack b d (fun f => sumN n fun j => F j f) = sumN n fun j => pack b d (F j)
  | 0 => by simp only [sumN]; rw [pack_const]; simp
  | n + 1 => by simp only [sumN]; rw [pack_add, pack_sumN b d F n]
end BookCrossing.Num
