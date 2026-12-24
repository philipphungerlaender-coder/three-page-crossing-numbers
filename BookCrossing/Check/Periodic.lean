import BookCrossing.Check.Drawing
/-! Periodic drawings: the vertices of the second part are assigned to finitely many classes; all vertices of a class have the same type and are consecutive on the spine. -/
namespace BookCrossing.Check
open BookCrossing
open BookCrossing.Num (cnt sumN sumN_congr)

/-- `c` classes with their gaps (nondecreasing) and page functions; the class of the vertex `p` is entry `p mod |W|` of the list `W` -/
structure Plan (m : Nat) where
  c : Nat
  gap : Nat → Nat
  pg : Nat → Nat → Fin 3
  W : List Nat

namespace Plan
variable {m : Nat} (P : Plan m)
def cls (p : Nat) : Nat := P.W.getD (p % P.W.length) 0
/-- block of a class -/
def slot (x : Nat) : Nat := P.gap x * (P.c + 1) + (x + 1)
/-- crossings of a vertex of class `x` and a vertex of class `y` -/
def cost (x y : Nat) : Nat := if x ≤ y then cnt m (P.gap x) (P.gap y) (fun i => (P.pg x i).val) (fun i => (P.pg y i).val) else cnt m (P.gap y) (P.gap x) (fun i => (P.pg y i).val) (fun i => (P.pg x i).val)
theorem cost_symm (x y : Nat) : P.cost x y = P.cost y x := by
  unfold cost
  rcases Nat.lt_trichotomy x y with h | h | h
  · rw [ite_eq_left (Nat.le_of_lt h), ite_eq_right (Nat.not_le_of_lt h)]
  · rw [h]
  · rw [ite_eq_right (Nat.not_le_of_lt h), ite_eq_left (Nat.le_of_lt h)]

/-- conditions on a plan -/
structure Ok : Prop where
  pos : 0 < P.W.length
  lt : ∀ x, x ∈ P.W → x < P.c
  mono : ∀ y, y < P.c → ∀ x, x < y → P.gap x ≤ P.gap y

variable {P}
theorem cls_mem (h : P.Ok) (p : Nat) : P.cls p ∈ P.W := by
  have h1 : p % P.W.length < P.W.length := Nat.mod_lt _ h.pos
  show P.W.getD (p % P.W.length) 0 ∈ P.W
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1]
  exact List.getElem_mem h1
theorem cls_lt (h : P.Ok) (p : Nat) : P.cls p < P.c := h.lt _ (cls_mem h p)

theorem lex {n s t p q : Nat} (hp : p ≤ n) (hq : q ≤ n) : s * (n + 1) + p < t * (n + 1) + q ↔ s < t ∨ (s = t ∧ p < q) := by
  rcases Nat.lt_trichotomy s t with h | h | h
  · have : (s + 1) * (n + 1) ≤ t * (n + 1) := Nat.mul_le_mul_right _ h
    rw [Nat.succ_mul] at this
    constructor
    · intro _; exact Or.inl h
    · intro _; omega
  · subst h
    constructor
    · intro h; exact Or.inr ⟨rfl, by omega⟩
    · rintro (h | h)
      · exact absurd h (Nat.lt_irrefl _)
      · omega
  · have : (t + 1) * (n + 1) ≤ s * (n + 1) := Nat.mul_le_mul_right _ h
    rw [Nat.succ_mul] at this
    constructor
    · intro _; omega
    · intro _; omega
theorem split {n s t p q : Nat} (hp : p ≤ n) (hq : q ≤ n) (h : s * (n + 1) + p = t * (n + 1) + q) : p = q := by
  have h1 : (s * (n + 1) + p) % (n + 1) = p := by rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (Nat.lt_succ_of_le hp)]
  have h2 : (t * (n + 1) + q) % (n + 1) = q := by rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (Nat.lt_succ_of_le hq)]
  rw [← h1, ← h2, h]

/-- the drawing with `n` vertices in the second part -/
def drawing (P : Plan m) (n : Nat) : BookDrawing m n 3 where
  a i := (i.val + 1) * (P.c + 1) * (n + 1) + n
  b p := P.slot (P.cls p.val) * (n + 1) + p.val
  a_inj i j h := by
    have h1 := Nat.add_right_cancel h
    have h2 := Nat.eq_of_mul_eq_mul_right (Nat.succ_pos n) h1
    have h3 := Nat.eq_of_mul_eq_mul_right (Nat.succ_pos P.c) h2
    exact Fin.ext (by omega)
  b_inj p q h := Fin.ext (split (Nat.le_of_lt p.isLt) (Nat.le_of_lt q.isLt) h)
  ab i p h := absurd (split (Nat.le_refl n) (Nat.le_of_lt p.isLt) h) (by have := p.isLt; omega)
  page i p := P.pg (P.cls p.val) i.val

theorem drawing_gap (h : P.Ok) (n : Nat) (p : Fin n) (r : Fin m) : (P.drawing n).a r < (P.drawing n).b p ↔ r.val < P.gap (P.cls p.val) := by
  show (r.val + 1) * (P.c + 1) * (n + 1) + n < P.slot (P.cls p.val) * (n + 1) + p.val ↔ _
  rw [lex (Nat.le_refl n) (Nat.le_of_lt p.isLt)]
  have hc := cls_lt h p.val
  have hp := p.isLt
  unfold slot
  generalize P.cls p.val = x at *
  rcases Nat.lt_or_ge r.val (P.gap x) with h1 | h1
  · have := Nat.mul_le_mul_right (P.c + 1) (show r.val + 1 ≤ P.gap x from h1)
    constructor
    · intro _; exact h1
    · intro _; left; omega
  · have := Nat.mul_le_mul_right (P.c + 1) (show P.gap x + 1 ≤ r.val + 1 from Nat.succ_le_succ h1)
    rw [Nat.succ_mul] at this
    constructor
    · rintro (h2 | h2) <;> omega
    · intro h2; omega

theorem cls_le (h : P.Ok) {n : Nat} {p q : Fin n} (hpq : (P.drawing n).b p < (P.drawing n).b q) : P.cls p.val ≤ P.cls q.val := by
  have h1 : P.slot (P.cls p.val) * (n + 1) + p.val < P.slot (P.cls q.val) * (n + 1) + q.val := hpq
  rw [lex (Nat.le_of_lt p.isLt) (Nat.le_of_lt q.isLt)] at h1
  have hx := cls_lt h p.val; have hy := cls_lt h q.val
  unfold slot at h1
  generalize P.cls p.val = x at *
  generalize P.cls q.val = y at *
  rcases Nat.lt_or_ge y x with h2 | h2
  · have := Nat.mul_le_mul_right (P.c + 1) (h.mono x hx y h2)
    omega
  · exact h2

theorem cr_ordered (hm : 0 < m) (h : P.Ok) {n : Nat} {p q : Fin n} (hpq : (P.drawing n).b p < (P.drawing n).b q) : cr (P.drawing n) p q = P.cost (P.cls p.val) (P.cls q.val) := by
  have hσ : ∀ r r' : Fin m, r < r' → (P.drawing n).a (id r) < (P.drawing n).a (id r') := by
    intro r r' hr
    have h1 : r.val + 1 < r'.val + 1 := Nat.succ_lt_succ hr
    show (r.val + 1) * (P.c + 1) * (n + 1) + n < (r'.val + 1) * (P.c + 1) * (n + 1) + n
    exact Nat.add_lt_add_right (Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_right h1 (Nat.succ_pos _)) (Nat.succ_pos _)) _
  rw [cr_eq_cnt (P.drawing n) id hσ (fun F => rfl) hpq (drawing_gap h n p) (drawing_gap h n q) ⟨0, hm⟩ ⟨0, hm⟩, cost, ite_eq_left (cls_le h hpq)]
  apply sumN_congr; intro i hi
  apply sumN_congr; intro j hj
  simp only [Ty.fn, dite_eq_left hi, dite_eq_left hj]; rfl
theorem cr_drawing (hm : 0 < m) (h : P.Ok) {n : Nat} {p q : Fin n} (hpq : p ≠ q) : cr (P.drawing n) p q = P.cost (P.cls p.val) (P.cls q.val) := by
  rcases Nat.lt_trichotomy ((P.drawing n).b p) ((P.drawing n).b q) with h1 | h1 | h1
  · exact cr_ordered hm h h1
  · exact absurd ((P.drawing n).b_inj _ _ h1) hpq
  · rw [cr_symm _ hpq, cr_ordered hm h h1, cost_symm]

/-! ### Counting -/
def Co (P : Plan m) (x y : Nat) : Int := (P.cost x y : Int)

theorem range_rep (h : P.Ok) : ∀ Q : Nat, (List.range (P.W.length * Q)).map P.cls = rep P.W Q
  | 0 => rfl
  | Q + 1 => by
    have e : P.W.length * (Q + 1) = P.W.length + P.W.length * Q := by rw [Nat.mul_succ, Nat.add_comm]
    rw [e, List.range_add, List.map_append, List.map_map]
    show _ = P.W ++ rep P.W Q
    have h1 : (List.range P.W.length).map P.cls = P.W := by
      apply List.ext_getElem (by simp)
      intro i h2 h3
      rw [List.getElem_map, List.getElem_range]
      show P.W.getD (i % P.W.length) 0 = _
      rw [Nat.mod_eq_of_lt h3, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h3]; rfl
    have h2 : (P.cls ∘ fun x => P.W.length + x) = P.cls := by
      funext x
      show P.W.getD ((P.W.length + x) % P.W.length) 0 = P.W.getD (x % P.W.length) 0
      rw [Nat.add_mod_left]
    rw [h1, h2, range_rep h Q]

theorem dsum_append_ge {ι : Type} (F : ι → ι → Int) (nn : ∀ a b, 0 ≤ F a b) (L L' : List ι) : dsum F L ≤ dsum F (L ++ L') := by
  have pos : ∀ (G : ι → Int), (∀ a, 0 ≤ G a) → ∀ L : List ι, 0 ≤ lsum G L := by
    intro G hG L
    have := lsum_mono (L := L) (F := fun _ => 0) (G := G) fun a _ => hG a
    rw [lsum_const] at this; omega
  simp only [dsum]
  rw [lsum_append]
  have h1 := lsum_mono (L := L) (F := fun a => lsum (F a) L) (G := fun a => lsum (F a) (L ++ L')) fun a _ => by rw [lsum_append]; have := pos (F a) (nn a) L'; omega
  have h2 := pos (fun a => lsum (F a) (L ++ L')) (fun a => pos (F a) (nn a) _) L'
  omega

/-- the number of crossings: `v` is the double sum of the costs over one period -/
theorem crossings_le (hm : 0 < m) (h : P.Ok) (n Q : Nat) (hQ : n ≤ P.W.length * Q) : 2 * (crossings (P.drawing n) : Int) ≤ (Q * Q : Int) * dsum P.Co P.W := by
  rw [crossings_eq_pairs]
  have h1 : pairs (fun p q => (cr (P.drawing n) p q : Int)) (List.finRange n) ≤ pairs (fun p q : Fin n => P.Co (P.cls p.val) (P.cls q.val)) (List.finRange n) :=
    pairs_mono (R := fun p q => p < q) (fun p q hpq => by rw [cr_drawing hm h (Fin.ne_of_lt hpq)]; exact Int.le_refl _) _ (List.pairwise_lt_finRange n)
  have h2 := dsum_eq_pairs (fun p q : Fin n => P.Co (P.cls p.val) (P.cls q.val)) (fun p q => by unfold Co; rw [cost_symm]) (List.finRange n)
  have h3 : 0 ≤ lsum (fun p : Fin n => P.Co (P.cls p.val) (P.cls p.val)) (List.finRange n) := by
    have := lsum_mono (L := List.finRange n) (F := fun _ => 0) (G := fun p : Fin n => P.Co (P.cls p.val) (P.cls p.val)) fun a _ => Int.natCast_nonneg _
    rw [lsum_const] at this; omega
  have h4 : dsum (fun p q : Fin n => P.Co (P.cls p.val) (P.cls q.val)) (List.finRange n) = dsum P.Co ((List.range n).map P.cls) := by
    have e : (List.range n).map P.cls = (List.finRange n).map fun p => P.cls p.val := by
      apply List.ext_getElem (by simp)
      intro i h2 h3
      simp
    rw [e, dsum_map]
  have h5 : dsum P.Co ((List.range n).map P.cls) ≤ dsum P.Co ((List.range (P.W.length * Q)).map P.cls) := by
    have e : P.W.length * Q = n + (P.W.length * Q - n) := by omega
    rw [e, List.range_add, List.map_append]
    exact dsum_append_ge _ (fun _ _ => Int.natCast_nonneg _) _ _
  rw [range_rep h, dsum_rep] at h5
  omega
end Plan

/-! ### Lists with multiplicities -/
/-- `w` copies of `x` for every entry `(x, w)` -/
def spread : List (Nat × Nat) → List Nat
  | [] => []
  | (x, w) :: L => List.replicate w x ++ spread L
theorem lsum_replicate {ι : Type} (G : ι → Int) (x : ι) : ∀ w : Nat, lsum G (List.replicate w x) = w * G x
  | 0 => by simp [lsum]
  | w + 1 => by simp only [List.replicate_succ, lsum, lsum_replicate G x w, Int.natCast_add]; grind
theorem lsum_spread (G : Nat → Int) : ∀ L : List (Nat × Nat), lsum G (spread L) = lsum (fun a => (a.2 : Int) * G a.1) L
  | [] => rfl
  | (x, w) :: L => by simp only [spread, lsum_append, lsum_replicate, lsum_spread G L, lsum]
theorem dsum_spread (F : Nat → Nat → Int) (L : List (Nat × Nat)) : dsum F (spread L) = lsum (fun a => (a.2 : Int) * lsum (fun b => (b.2 : Int) * F a.1 b.1) L) L := by
  simp only [dsum]
  rw [lsum_spread, lsum_ext fun a => by rw [lsum_spread]]
end BookCrossing.Check
