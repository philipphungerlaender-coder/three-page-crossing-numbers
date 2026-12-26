import BookCrossing.Check.Drawing
/-! Lists of types `0, 1, 2, ...` with a symmetric cost for every pair: total cost, and the removal of an element of greatest cost. -/
namespace BookCrossing.Finite
open BookCrossing

/-- the cost of `t` with the elements of `S` -/
def cs (D : Nat → Nat → Nat) : List Nat → Nat → Nat
  | [], _ => 0
  | u :: S, t => D u t + cs D S t
/-- the cost of all pairs of `S` -/
def cost (D : Nat → Nat → Nat) : List Nat → Nat
  | [] => 0
  | t :: S => cs D S t + cost D S
/-- sum of a function over a list -/
def tot (f : Nat → Nat) : List Nat → Nat
  | [] => 0
  | x :: S => f x + tot f S

variable {D : Nat → Nat → Nat}
theorem cs_perm {S S' : List Nat} (h : S.Perm S') (t : Nat) : cs D S t = cs D S' t := by
  induction h with
  | nil => rfl
  | cons x _ ih => simp only [cs, ih]
  | swap x y l => simp only [cs]; omega
  | trans _ _ h1 h2 => exact h1.trans h2
theorem cost_perm (sym : ∀ a b, D a b = D b a) {S S' : List Nat} (h : S.Perm S') : cost D S = cost D S' := by
  induction h with
  | nil => rfl
  | cons x p ih => simp only [cost, ih, cs_perm p]
  | swap x y l => simp only [cost, cs]; have := sym x y; omega
  | trans _ _ h1 h2 => exact h1.trans h2
theorem cs_le {b : Nat} (h : ∀ i j, D i j ≤ b) (t : Nat) : ∀ S : List Nat, cs D S t ≤ b * S.length
  | [] => Nat.zero_le _
  | u :: S => by
    have h1 := h u t; have h2 := cs_le h t S
    simp only [cs, List.length_cons, Nat.mul_add]; omega
theorem le_cs {y t : Nat} : ∀ {S : List Nat}, y ∈ S → D y t ≤ cs D S t
  | [], h => absurd h (by simp)
  | u :: S, h => by
    simp only [cs]
    rcases List.mem_cons.mp h with e | e
    · rw [e]; omega
    · have := le_cs (t := t) e; omega
theorem tot_congr {f g : Nat → Nat} : ∀ {S : List Nat}, (∀ x, x ∈ S → f x = g x) → tot f S = tot g S
  | [], _ => rfl
  | a :: S, h => by simp only [tot]; rw [h a (by simp), tot_congr fun x hx => h x (by simp [hx])]
theorem tot_add (f g : Nat → Nat) : ∀ S, tot (fun x => f x + g x) S = tot f S + tot g S
  | [] => rfl
  | a :: S => by simp only [tot, tot_add f g S]; omega
theorem tot_le {f : Nat → Nat} {b : Nat} : ∀ {S : List Nat}, (∀ x, x ∈ S → f x ≤ b) → tot f S ≤ S.length * b
  | [], _ => Nat.zero_le _
  | a :: S, h => by
    have h1 := h a (by simp); have h2 := tot_le (S := S) fun x hx => h x (by simp [hx])
    simp only [tot, List.length_cons, Nat.add_mul]; omega
theorem tot_row (sym : ∀ a b, D a b = D b a) (a : Nat) : ∀ S, tot (D a) S = cs D S a
  | [] => rfl
  | u :: S => by simp only [tot, cs, tot_row sym a S, sym a u]
/-- every pair is counted twice -/
theorem tot_cs (sym : ∀ a b, D a b = D b a) : ∀ S, tot (cs D S) S = 2 * cost D S + tot (fun x => D x x) S
  | [] => rfl
  | a :: S => by
    have e : tot (cs D (a :: S)) S = tot (D a) S + tot (cs D S) S := by rw [← tot_add]; rfl
    simp only [tot, cost]
    rw [e, tot_cs sym S, tot_row sym]
    simp only [cs]; omega
theorem exists_max (f : Nat → Nat) : ∀ S : List Nat, S ≠ [] → ∃ x, x ∈ S ∧ ∀ y, y ∈ S → f y ≤ f x
  | [], h => absurd rfl h
  | [a], _ => ⟨a, by simp, fun y hy => by rw [List.mem_singleton.mp hy]; exact Nat.le_refl _⟩
  | a :: b :: S, _ => by
    obtain ⟨x, h1, h2⟩ := exists_max f (b :: S) (by simp)
    rcases Nat.le_total (f a) (f x) with h | h
    · refine ⟨x, by simp [List.mem_cons.mp h1], fun y hy => ?_⟩
      rcases List.mem_cons.mp hy with e | e
      · rw [e]; exact h
      · exact h2 y e
    · refine ⟨a, by simp, fun y hy => ?_⟩
      rcases List.mem_cons.mp hy with e | e
      · rw [e]; exact Nat.le_refl _
      · exact Nat.le_trans (h2 y e) h

/-- In `t :: S` the element `t` has the greatest cost, and among the elements of the same cost the greatest index. -/
def Canon (D : Nat → Nat → Nat) (S : List Nat) (t : Nat) : Prop :=
  ∀ y, y ∈ S → cs D S y + D t y + (if t < y then 1 else 0) ≤ D y y + cs D S t
theorem Canon.perm {S S' : List Nat} (h : S.Perm S') {t : Nat} (hc : Canon D S t) : Canon D S' t := by
  intro y hy
  rw [← cs_perm h, ← cs_perm h]; exact hc y (h.mem_iff.mpr hy)

/-- An element of greatest cost has at least the average cost. -/
theorem remove (sym : ∀ a b, D a b = D b a) {N : Nat} {T : List Nat} (hT : T ≠ []) (hN : ∀ x, x ∈ T → x < N) :
    ∃ x S, T.Perm (x :: S) ∧ Canon D S x ∧ T.length * cost D S + 2 * cost D T ≤ T.length * cost D T := by
  obtain ⟨x, h1, h2⟩ := exists_max (fun y => (cs D T y - D y y) * N + y) T hT
  have p := List.perm_cons_erase h1
  refine ⟨x, T.erase x, p, ?_, ?_⟩
  · intro y hy
    have hy' : y ∈ T := p.mem_iff.mpr (List.mem_cons_of_mem _ hy)
    have h3 : (cs D T y - D y y) * N + y ≤ (cs D T x - D x x) * N + x := h2 y hy'
    have hx := hN x h1
    have e1 : cs D T y = D x y + cs D (T.erase x) y := cs_perm p y
    have e2 : cs D T x = D x x + cs D (T.erase x) x := cs_perm p x
    have h4 := le_cs (D := D) (t := y) hy
    have h5 : cs D T y - D y y ≤ cs D T x - D x x := by
      apply Nat.le_of_not_lt; intro h
      have := Nat.mul_le_mul_right N (Nat.succ_le_of_lt h)
      rw [Nat.succ_mul] at this; omega
    split
    · have h6 : cs D T y - D y y ≠ cs D T x - D x x := by intro h; rw [h] at h3; omega
      omega
    · omega
  · have h3 := tot_cs sym T
    have h4 : tot (cs D T) T = tot (fun y => cs D T y - D y y) T + tot (fun y => D y y) T := by
      rw [← tot_add]; apply tot_congr; intro y hy
      have := le_cs (D := D) (t := y) hy; omega
    have h5 : ∀ y, y ∈ T → cs D T y - D y y ≤ cs D T x - D x x := by
      intro y hy
      have h3 : (cs D T y - D y y) * N + y ≤ (cs D T x - D x x) * N + x := h2 y hy
      have hx := hN x h1
      apply Nat.le_of_not_lt; intro h
      have := Nat.mul_le_mul_right N (Nat.succ_le_of_lt h)
      rw [Nat.succ_mul] at this; omega
    have h6 := tot_le h5
    have e2 : cs D T x = D x x + cs D (T.erase x) x := cs_perm p x
    have e3 : cost D T = cs D (T.erase x) x + cost D (T.erase x) := cost_perm sym p
    have e4 : cs D T x - D x x = cs D (T.erase x) x := by omega
    rw [e4] at h6
    have e5 : T.length * cost D T = T.length * cs D (T.erase x) x + T.length * cost D (T.erase x) := by rw [← Nat.mul_add, ← e3]
    omega

/-- the cost as a sum of integers over the pairs of the list -/
theorem cost_pairs (sym : ∀ a b, D a b = D b a) : ∀ S : List Nat, pairs (fun a b => (D a b : Int)) S = cost D S
  | [] => rfl
  | a :: S => by
    have e : ∀ S : List Nat, lsum (fun b => (D a b : Int)) S = cs D S a := by
      intro S
      induction S with
      | nil => rfl
      | cons u S ih => simp only [lsum, cs, ih, Int.natCast_add, sym a u]
    simp only [pairs, cost, Int.natCast_add]
    rw [e, cost_pairs sym S]
end BookCrossing.Finite
