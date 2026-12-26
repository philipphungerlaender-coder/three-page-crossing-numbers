import BookCrossing.Check.Blocks
/-! Drawings in which the vertices of the second part have six types that occur arbitrarily often. -/
namespace BookCrossing.Six
open BookCrossing BookCrossing.Check BookCrossing.Blocks

/-- number of crossings of a drawing with `x0, ..., x5` vertices of six types, if `c` is the matrix of the crossings of two vertices -/
def val (c : Nat → Nat → Nat) (x0 x1 x2 x3 x4 x5 : Nat) : Nat :=
  c 0 0 * tri x0 + c 1 1 * tri x1 + c 2 2 * tri x2 + c 3 3 * tri x3 + c 4 4 * tri x4 + c 5 5 * tri x5
  + c 0 1 * (x0 * x1) + c 0 2 * (x0 * x2) + c 0 3 * (x0 * x3) + c 0 4 * (x0 * x4) + c 0 5 * (x0 * x5)
  + c 1 2 * (x1 * x2) + c 1 3 * (x1 * x3) + c 1 4 * (x1 * x4) + c 1 5 * (x1 * x5)
  + c 2 3 * (x2 * x3) + c 2 4 * (x2 * x4) + c 2 5 * (x2 * x5) + c 3 4 * (x3 * x4) + c 3 5 * (x3 * x5) + c 4 5 * (x4 * x5)

theorem lsum_count (G : Nat → Int) : ∀ L : List Nat, (∀ x, x ∈ L → x < 6) →
    lsum G L = L.count 0 * G 0 + L.count 1 * G 1 + L.count 2 * G 2 + L.count 3 * G 3 + L.count 4 * G 4 + L.count 5 * G 5
  | [], _ => by simp [lsum]
  | x :: L, h => by
    have ih := lsum_count G L fun y hy => h y (by simp [hy])
    have hx := h x (by simp)
    simp only [lsum]
    rw [ih]
    rcases (by omega : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5) with rfl | rfl | rfl | rfl | rfl | rfl <;> simp <;> grind
theorem count_sum : ∀ L : List Nat, (∀ x, x ∈ L → x < 6) → L.count 0 + L.count 1 + L.count 2 + L.count 3 + L.count 4 + L.count 5 = L.length
  | [], _ => rfl
  | x :: L, h => by
    have ih := count_sum L fun y hy => h y (by simp [hy])
    have hx := h x (by simp)
    rcases (by omega : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5) with rfl | rfl | rfl | rfl | rfl | rfl <;> simp <;> omega

/-- sum of the crossings over all pairs of elements of a list of types -/
theorem pairs_eq (c : Nat → Nat → Nat) (sym : ∀ x y, c x y = c y x) (L : List Nat) (h : ∀ x, x ∈ L → x < 6) :
    pairs (fun a b => (c a b : Int)) L = (val c (L.count 0) (L.count 1) (L.count 2) (L.count 3) (L.count 4) (L.count 5) : Nat) := by
  have h1 := dsum_eq_pairs (fun a b => (c a b : Int)) (fun x y => by rw [sym]) L
  have h2 : dsum (fun a b => (c a b : Int)) L = lsum (fun a => L.count 0 * (c a 0 : Int) + L.count 1 * (c a 1 : Int) + L.count 2 * (c a 2 : Int) + L.count 3 * (c a 3 : Int) + L.count 4 * (c a 4 : Int) + L.count 5 * (c a 5 : Int)) L := by
    unfold dsum; exact lsum_ext (fun a => lsum_count _ L h) L
  rw [lsum_count _ L h] at h2
  rw [lsum_count (fun a => (c a a : Int)) L h] at h1
  generalize L.count 0 = x0 at *; generalize L.count 1 = x1 at *; generalize L.count 2 = x2 at *; generalize L.count 3 = x3 at *; generalize L.count 4 = x4 at *; generalize L.count 5 = x5 at *
  have t : ∀ k : Nat, (k : Int) * k = 2 * (tri k : Int) + k := fun k => by have := tri_two k; rw [← Int.natCast_mul]; omega
  have t0 := t x0; have t1 := t x1; have t2 := t x2; have t3 := t x3; have t4 := t x4; have t5 := t x5
  rw [sym 1 0, sym 2 0, sym 2 1, sym 3 0, sym 3 1, sym 3 2, sym 4 0, sym 4 1, sym 4 2, sym 4 3, sym 5 0, sym 5 1, sym 5 2, sym 5 3, sym 5 4] at h2
  unfold val
  simp only [Int.natCast_add, Int.natCast_mul]
  generalize (tri x0 : Int) = s0 at *; generalize (tri x1 : Int) = s1 at *; generalize (tri x2 : Int) = s2 at *; generalize (tri x3 : Int) = s3 at *; generalize (tri x4 : Int) = s4 at *; generalize (tri x5 : Int) = s5 at *
  rw [h2] at h1
  have key : (x0 : Int) * (x0 * (c 0 0 : Int) + x1 * (c 0 1 : Int) + x2 * (c 0 2 : Int) + x3 * (c 0 3 : Int) + x4 * (c 0 4 : Int) + x5 * (c 0 5 : Int))+(x1 : Int) * (x0 * (c 0 1 : Int) + x1 * (c 1 1 : Int) + x2 * (c 1 2 : Int) + x3 * (c 1 3 : Int) + x4 * (c 1 4 : Int) + x5 * (c 1 5 : Int))+(x2 : Int) * (x0 * (c 0 2 : Int) + x1 * (c 1 2 : Int) + x2 * (c 2 2 : Int) + x3 * (c 2 3 : Int) + x4 * (c 2 4 : Int) + x5 * (c 2 5 : Int))+(x3 : Int) * (x0 * (c 0 3 : Int) + x1 * (c 1 3 : Int) + x2 * (c 2 3 : Int) + x3 * (c 3 3 : Int) + x4 * (c 3 4 : Int) + x5 * (c 3 5 : Int))+(x4 : Int) * (x0 * (c 0 4 : Int) + x1 * (c 1 4 : Int) + x2 * (c 2 4 : Int) + x3 * (c 3 4 : Int) + x4 * (c 4 4 : Int) + x5 * (c 4 5 : Int))+(x5 : Int) * (x0 * (c 0 5 : Int) + x1 * (c 1 5 : Int) + x2 * (c 2 5 : Int) + x3 * (c 3 5 : Int) + x4 * (c 4 5 : Int) + x5 * (c 5 5 : Int)) - 2 * ((c 0 0 : Int) * s0+(c 1 1 : Int) * s1+(c 2 2 : Int) * s2+(c 3 3 : Int) * s3+(c 4 4 : Int) * s4+(c 5 5 : Int) * s5+(c 0 1 : Int) * ((x0 : Int) * x1)+(c 0 2 : Int) * ((x0 : Int) * x2)+(c 0 3 : Int) * ((x0 : Int) * x3)+(c 0 4 : Int) * ((x0 : Int) * x4)+(c 0 5 : Int) * ((x0 : Int) * x5)+(c 1 2 : Int) * ((x1 : Int) * x2)+(c 1 3 : Int) * ((x1 : Int) * x3)+(c 1 4 : Int) * ((x1 : Int) * x4)+(c 1 5 : Int) * ((x1 : Int) * x5)+(c 2 3 : Int) * ((x2 : Int) * x3)+(c 2 4 : Int) * ((x2 : Int) * x4)+(c 2 5 : Int) * ((x2 : Int) * x5)+(c 3 4 : Int) * ((x3 : Int) * x4)+(c 3 5 : Int) * ((x3 : Int) * x5)+(c 4 5 : Int) * ((x4 : Int) * x5)) - (x0 * (c 0 0 : Int)+x1 * (c 1 1 : Int)+x2 * (c 2 2 : Int)+x3 * (c 3 3 : Int)+x4 * (c 4 4 : Int)+x5 * (c 5 5 : Int)) = (c 0 0 : Int) * ((x0 : Int) * x0 - (2 * s0 + x0))+(c 1 1 : Int) * ((x1 : Int) * x1 - (2 * s1 + x1))+(c 2 2 : Int) * ((x2 : Int) * x2 - (2 * s2 + x2))+(c 3 3 : Int) * ((x3 : Int) * x3 - (2 * s3 + x3))+(c 4 4 : Int) * ((x4 : Int) * x4 - (2 * s4 + x4))+(c 5 5 : Int) * ((x5 : Int) * x5 - (2 * s5 + x5)) := by grind
  rw [t0, t1, t2, t3, t4, t5] at key
  simp only [Int.sub_self, Int.mul_zero, Int.add_zero] at key
  omega

/-- the list with given multiplicities -/
def mult (x0 x1 x2 x3 x4 x5 : Nat) : List Nat := spread [(0, x0), (1, x1), (2, x2), (3, x3), (4, x4), (5, x5)]
theorem mult_lt {x0 x1 x2 x3 x4 x5 x : Nat} (h : x ∈ mult x0 x1 x2 x3 x4 x5) : x < 6 := by
  have h := mem_spread h
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at h
  omega
theorem mult_length (x0 x1 x2 x3 x4 x5 : Nat) : (mult x0 x1 x2 x3 x4 x5).length = x0 + x1 + x2 + x3 + x4 + x5 := by
  unfold mult; rw [spread_length]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega
theorem mult_count (x0 x1 x2 x3 x4 x5 : Nat) : (mult x0 x1 x2 x3 x4 x5).count 0 = x0 ∧ (mult x0 x1 x2 x3 x4 x5).count 1 = x1 ∧ (mult x0 x1 x2 x3 x4 x5).count 2 = x2 ∧
    (mult x0 x1 x2 x3 x4 x5).count 3 = x3 ∧ (mult x0 x1 x2 x3 x4 x5).count 4 = x4 ∧ (mult x0 x1 x2 x3 x4 x5).count 5 = x5 := by
  simp [mult, spread, List.count_append, List.count_replicate]

/-- If the crossings of two vertices of the classes `x` and `y` of a plan are given by `c x y`, there is a drawing with the given multiplicities and `val c` crossings. -/
theorem drawing {m : Nat} (hm : 0 < m) (P : Plan m) (h6 : P.c = 6) (mono : ∀ y, y < P.c → ∀ x, x < y → P.gap x ≤ P.gap y) (c : Nat → Nat → Nat) (sym : ∀ x y, c x y = c y x)
    (hc : ∀ x, x < 6 → ∀ y, y < 6 → P.cost x y = c x y) (x0 x1 x2 x3 x4 x5 : Nat) (h : 0 < x0 + x1 + x2 + x3 + x4 + x5) :
    ∃ D : BookDrawing m (x0 + x1 + x2 + x3 + x4 + x5) 3, crossings D = val c x0 x1 x2 x3 x4 x5 := by
  obtain ⟨L, hL⟩ : ∃ L, L = mult x0 x1 x2 x3 x4 x5 := ⟨_, rfl⟩
  have lt : ∀ x, x ∈ L → x < 6 := fun x hx => by rw [hL] at hx; exact mult_lt hx
  have len : L.length = x0 + x1 + x2 + x3 + x4 + x5 := by rw [hL, mult_length]
  let P' : Plan m := { P with W := L }
  have ok : P'.Ok := ⟨by show 0 < L.length; omega, fun x hx => by show x < P.c; rw [h6]; exact lt x hx, mono⟩
  have h1 := Plan.crossings_eq hm ok
  have h2 : pairs P'.Co P'.W = pairs (fun a b => (c a b : Int)) L := by
    have key : ∀ L' : List Nat, (∀ x, x ∈ L' → x < 6) → pairs P'.Co L' = pairs (fun a b => (c a b : Int)) L' := by
      intro L'
      induction L' with
      | nil => intro _; rfl
      | cons a L' ih =>
        intro hl
        simp only [pairs]
        rw [ih fun x hx => hl x (by simp [hx])]
        congr 1
        apply lsum_congr; intro b hb
        exact congrArg Int.ofNat (hc a (hl a (by simp)) b (hl b (by simp [hb])))
    exact key L lt
  rw [h2, pairs_eq c sym L lt] at h1
  obtain ⟨c0, c1, c2, c3, c4, c5⟩ := mult_count x0 x1 x2 x3 x4 x5
  rw [hL, c0, c1, c2, c3, c4, c5] at h1
  have h3 : crossings (P'.drawing P'.W.length) = val c x0 x1 x2 x3 x4 x5 := by omega
  have h4 : P'.W.length = x0 + x1 + x2 + x3 + x4 + x5 := len
  rw [← h4]
  exact ⟨_, h3⟩

/-! ### Lists of types -/
theorem exists_index {ι : Type} (typ : Nat → ι) : ∀ T : List ι, (∀ t, t ∈ T → t ∈ [typ 0, typ 1, typ 2, typ 3, typ 4, typ 5]) → ∃ L : List Nat, T = L.map typ ∧ ∀ x, x ∈ L → x < 6
  | [], _ => ⟨[], rfl, by simp⟩
  | t :: T, h => by
    obtain ⟨L, h1, h2⟩ := exists_index typ T fun t ht => h t (by simp [ht])
    have h3 := h t (by simp)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h3
    have key : ∃ x, x < 6 ∧ t = typ x := by
      rcases h3 with h | h | h | h | h | h
      · exact ⟨0, by decide, h⟩
      · exact ⟨1, by decide, h⟩
      · exact ⟨2, by decide, h⟩
      · exact ⟨3, by decide, h⟩
      · exact ⟨4, by decide, h⟩
      · exact ⟨5, by decide, h⟩
    obtain ⟨x, hx, rfl⟩ := key
    refine ⟨x :: L, by rw [h1]; rfl, fun y hy => ?_⟩
    rcases List.mem_cons.mp hy with e | e
    · rw [e]; exact hx
    · exact h2 y e

/-- crossings of two types as an integer -/
def Fo {m : Nat} (x y : Ty m) : Int := (Ty.co x y : Int)

/-- If every long list of types can be replaced by a list of the six types that is not worse, then every drawing with many vertices has at least `val c` crossings for some multiplicities. -/
theorem lower_of_core {m : Nat} (hm : 0 < m) (typ : Nat → Ty m) (c : Nat → Nat → Nat) (sym : ∀ x y, c x y = c y x) (hc : ∀ x, x < 6 → ∀ y, y < 6 → Ty.co (typ x) (typ y) = c x y)
    (H : ∃ N : Nat, ∀ T : List (Ty m), N ≤ T.length → ∃ T' : List (Ty m), T'.length = T.length ∧ (∀ t, t ∈ T' → t ∈ [typ 0, typ 1, typ 2, typ 3, typ 4, typ 5]) ∧ pairs Fo T' ≤ pairs Fo T) :
    ∃ N : Nat, ∀ (n : Nat) (D : BookDrawing m n 3), N ≤ n → ∃ x0 x1 x2 x3 x4 x5 : Nat, x0 + x1 + x2 + x3 + x4 + x5 = n ∧ val c x0 x1 x2 x3 x4 x5 ≤ crossings D := by
  obtain ⟨N, hN⟩ := H
  refine ⟨N, fun n D hn => ?_⟩
  obtain ⟨T, h1, h2⟩ := exists_types_pairs hm n D
  obtain ⟨T', h3, h4, h5⟩ := hN T (by omega)
  obtain ⟨L, rfl, h6⟩ := exists_index typ T' h4
  rw [pairs_map] at h5
  have key : ∀ L' : List Nat, (∀ x, x ∈ L' → x < 6) → pairs (fun a b => Fo (typ a) (typ b)) L' = pairs (fun a b => (c a b : Int)) L' := by
    intro L'
    induction L' with
    | nil => intro _; rfl
    | cons a L' ih =>
      intro hl
      simp only [pairs]
      rw [ih fun x hx => hl x (by simp [hx])]
      congr 1
      apply lsum_congr; intro b hb
      exact congrArg Int.ofNat (hc a (hl a (by simp)) b (hl b (by simp [hb])))
  rw [key L h6, pairs_eq c sym L h6] at h5
  refine ⟨_, _, _, _, _, _, (count_sum L h6).trans ?_, ?_⟩
  · rw [List.length_map] at h3; omega
  · have h2' : pairs Fo T ≤ crossings D := h2
    exact Int.ofNat_le.mp (Int.le_trans h5 h2')
end BookCrossing.Six
