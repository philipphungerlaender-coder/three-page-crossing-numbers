import BookCrossing.Order.Drawing
import BookCrossing.Order.Defs
import BookCrossing.OnePage.Upper
/-! # The drawing of de Klerk, Pasechnik and Salazar with given classes -/
namespace BookCrossing.Order
open BookCrossing
variable {m n k : Nat}

/-- the drawing: `2 k` blocks, filled alternately by the classes of both parts, and the page of an edge is the sum of the two classes modulo `k` -/
def classDrawing (hk : 0 < k) (α : Fin m → Fin k) (β : Fin n → Fin k) : BookDrawing m n k where
  a i := 2 * (α i).val * (m + n) + i.val
  b p := (2 * (β p).val + 1) * (m + n) + p.val
  a_inj i j h := Fin.ext (OnePage.lex_eq (by omega) (by omega) h).2
  b_inj i j h := Fin.ext (OnePage.lex_eq (by omega) (by omega) h).2
  ab i p h := by have := (OnePage.lex_eq (by omega) (by omega) h).1; omega
  page i p := ⟨((α i).val + (β p).val) % k, Nat.mod_lt _ hk⟩

/-- the class of a vertex, with a number as argument -/
def cls (α : Fin m → Fin k) (i : Nat) : Nat := if h : i < m then (α ⟨i, h⟩).val else 0
theorem cls_eq (α : Fin m → Fin k) {i : Nat} (h : i < m) : cls α i = (α ⟨i, h⟩).val := by simp [cls, h]
theorem cls_lt (α : Fin m → Fin k) {i : Nat} (h : i < m) : cls α i < k := by rw [cls_eq α h]; exact (α _).isLt
theorem classSize_S (α : Fin m → Fin k) {c : Nat} (hc : c < k) : ((classSize α ⟨c, hc⟩ : Nat) : Int) = S m fun i => if cls α i = c then 1 else 0 := by
  unfold classSize
  refine sumFin_S _ _ fun i => ?_
  rw [cls_eq α i.isLt]
  by_cases h : α i = ⟨c, hc⟩
  · rw [ite_eq_left h, ite_eq_left (congrArg Fin.val h)]; rfl
  · rw [ite_eq_right h, ite_eq_right fun h1 => h (Fin.ext h1)]; rfl

/-- the number of pairs of vertices in the same class -/
def same (α : Fin m → Fin k) : Int := S m fun i => S m fun j => if i < j then (if cls α i = cls α j then 1 else 0) else 0
/-- The number of pairs in `k` classes with `p` or `p + 1` vertices. -/
theorem same_eq (α : Fin m → Fin k) (p : Nat) (h : ∀ c, classSize α c = p ∨ classSize α c = p + 1) : 2 * same α = p * (2 * m - k * (p + 1)) := by
  have h1 := half_sum (fun i j => if i ≠ j ∧ cls α i = cls α j then 1 else 0) m (fun i j _ _ => by
      by_cases h1 : i ≠ j ∧ cls α i = cls α j
      · rw [ite_eq_left h1, ite_eq_left ⟨h1.1.symm, h1.2.symm⟩]
      · rw [ite_eq_right h1, ite_eq_right fun h2 => h1 ⟨h2.1.symm, h2.2.symm⟩]) fun i _ => ite_eq_right fun h2 => h2.1 rfl
  have h2 : same α = S m fun i => S m fun j => if i < j then (if i ≠ j ∧ cls α i = cls α j then 1 else 0) else 0 := by
    refine S_ext (fun i => S_ext (fun j => ?_) m) m
    by_cases h3 : i < j
    · rw [ite_eq_left h3, ite_eq_left h3]
      by_cases h4 : cls α i = cls α j
      · rw [ite_eq_left h4, ite_eq_left ⟨by omega, h4⟩]
      · rw [ite_eq_right h4, ite_eq_right fun h5 => h4 h5.2]
    · rw [ite_eq_right h3, ite_eq_right h3]
  rw [h2, h1]
  -- the sum over all pairs is the sum of the squares of the sizes
  obtain ⟨z, hz⟩ : ∃ z : Nat → Int, z = fun c => S m fun i => if cls α i = c then 1 else 0 := ⟨_, rfl⟩
  have h3 : S k z = m := by
    rw [hz, S_comm, S_congr (G := fun _ => 1) fun i hi => S_pages (cls_lt α hi) 1, S_const, Int.mul_one]
  have h4 : S m (fun i => S m fun j => if i ≠ j ∧ cls α i = cls α j then 1 else 0) = S k (fun c => z c * z c) - m := by
    have e1 : S k (fun c => z c * z c) = S m fun i => S m fun j => if cls α i = cls α j then 1 else 0 := by
      rw [S_ext (G := fun c => S m fun i => S m fun j => (if cls α i = c then 1 else 0) * (if cls α j = c then 1 else 0)) (fun c => by rw [S_product, hz]) k, S_comm]
      apply S_congr; intro i hi
      rw [S_comm]
      apply S_ext; intro j
      rw [← S_pages (cls_lt α hi) (if cls α i = cls α j then 1 else 0)]
      apply S_ext; intro c
      by_cases h5 : cls α i = c
      · rw [ite_eq_left h5, ite_eq_left h5, h5, Int.one_mul]
        by_cases h6 : cls α j = c
        · rw [ite_eq_left h6, ite_eq_left h6.symm]
        · rw [ite_eq_right h6, ite_eq_right (Ne.symm h6)]
      · rw [ite_eq_right h5, ite_eq_right h5, Int.zero_mul]
    have e2 : (m : Int) = S m fun i => S m fun j => if j = i then 1 else 0 := by
      rw [S_congr (G := fun _ => 1) fun i hi => S_single (fun _ => 1) hi, S_const, Int.mul_one]
    rw [e1]
    have e3 : S m (fun i => S m fun j => if i ≠ j ∧ cls α i = cls α j then 1 else 0) + S m (fun i => S m fun j => if j = i then 1 else 0) = S m fun i => S m fun j => if cls α i = cls α j then 1 else 0 := by
      rw [← S_add2]
      refine S_ext (fun i => S_ext (fun j => ?_) m) m
      by_cases h5 : j = i
      · subst h5; simp
      · rw [ite_eq_right h5, Int.add_zero]
        by_cases h6 : cls α i = cls α j
        · rw [ite_eq_left h6, ite_eq_left ⟨Ne.symm h5, h6⟩]
        · rw [ite_eq_right h6, ite_eq_right fun h7 => h6 h7.2]
    omega
  have h5 : S k (fun c => z c * z c) = (2 * p + 1) * m - k * (p * (p + 1)) := by
    rw [← h3, ← S_mul, ← S_const, ← S_sub]
    apply S_congr; intro c hc
    have h6 := classSize_S α hc
    rw [hz]; dsimp only
    rw [← h6]
    rcases h ⟨c, hc⟩ with h7 | h7 <;> rw [h7] <;> push_cast <;> grind
  rw [h4, h5]; grind

/-- only edges between the same two classes cross -/
theorem crossing_classes (hk : 0 < k) (α : Fin m → Fin k) (β : Fin n → Fin k) (i j : Fin m) (p q : Fin n) (hpq : p.val < q.val)
    (h : (classDrawing hk α β).page i p = (classDrawing hk α β).page j q ∧
      Alternate ((classDrawing hk α β).a i) ((classDrawing hk α β).b p) ((classDrawing hk α β).a j) ((classDrawing hk α β).b q)) :
    (i.val < j.val ∧ (α i).val = (α j).val) ∧ (β p).val = (β q).val := by
  obtain ⟨h1, h2⟩ := h
  have h3 : ((α i).val + (β p).val) % k = ((α j).val + (β q).val) % k := congrArg Fin.val h1
  have b1 := (α i).isLt
  have b2 := (α j).isLt
  have b3 := (β p).isLt
  have b4 := (β q).isLt
  have h4 := OnePage.mod_two hk (by omega) (by omega) h3
  have i1 := i.isLt
  have i2 := j.isLt
  have i3 := p.isLt
  have i4 := q.isLt
  rw [OnePage.alternate_iff] at h2
  simp only [classDrawing] at h2
  rw [OnePage.lex_lt (by omega) (by omega), OnePage.lex_lt (by omega) (by omega), OnePage.lex_lt (by omega) (by omega), OnePage.lex_lt (by omega) (by omega),
    OnePage.lex_lt (by omega) (by omega), OnePage.lex_lt (by omega) (by omega), OnePage.lex_lt (by omega) (by omega), OnePage.lex_lt (by omega) (by omega)] at h2
  omega
/-- The drawing has at most as many crossings as there are pairs of pairs of vertices in the same class. -/
theorem crossings_classDrawing (hk : 0 < k) (α : Fin m → Fin k) (β : Fin n → Fin k) : ((crossings (classDrawing hk α β) : Nat) : Int) ≤ same β * same α := by
  rw [crossings_S]
  unfold same
  rw [← S_mul_right]
  refine S_mono fun p hp => ?_
  rw [← S_mul_right]
  refine S_mono fun q hq => ?_
  by_cases h1 : p < q
  · rw [ite_eq_left h1, ite_eq_left h1, ← S_mul]
    refine S_mono fun i hi => ?_
    rw [← S_mul]
    refine S_mono fun j hj => ?_
    unfold crX
    by_cases h2 : pageN (classDrawing hk α β) i p = pageN (classDrawing hk α β) j q ∧ Alternate (posA (classDrawing hk α β) i) (posB (classDrawing hk α β) p) (posA (classDrawing hk α β) j) (posB (classDrawing hk α β) q)
    · rw [ite_eq_left h2]
      rw [pageN_eq _ hi hp, pageN_eq _ hj hq, posA_eq _ hi, posA_eq _ hj, posB_eq _ hp, posB_eq _ hq] at h2
      have h3 := crossing_classes hk α β ⟨i, hi⟩ ⟨j, hj⟩ ⟨p, hp⟩ ⟨q, hq⟩ h1 ⟨Fin.ext h2.1, h2.2⟩
      rw [ite_eq_left (c := cls β p = cls β q) (by rw [cls_eq β hp, cls_eq β hq]; exact h3.2), ite_eq_left (c := i < j) h3.1.1, ite_eq_left (by rw [cls_eq α hi, cls_eq α hj]; exact h3.1.2)]
      decide
    · rw [ite_eq_right h2]
      split <;> split <;> first | decide | (split <;> decide)
  · rw [ite_eq_right h1, ite_eq_right h1, Int.zero_mul]; exact Int.le_refl _
/-- **Upper bound** (de Klerk, Pasechnik and Salazar) -/
theorem classDrawing_le (hk : 0 < k) (α : Fin m → Fin k) (β : Fin n → Fin k) (p q : Nat) (hα : ∀ c, classSize α c = p ∨ classSize α c = p + 1) (hβ : ∀ c, classSize β c = q ∨ classSize β c = q + 1) :
    4 * (crossings (classDrawing hk α β) : Int) ≤ p * (2 * m - k * (p + 1)) * (q * (2 * n - k * (q + 1))) := by
  rw [← same_eq α p hα, ← same_eq β q hβ]
  have h := crossings_classDrawing hk α β
  have e : 2 * same α * (2 * same β) = 4 * (same β * same α) := by grind
  rw [e]; omega
theorem classDrawing_order (hk : 0 < k) (α : Fin m → Fin k) (β : Fin n → Fin k) (i : Fin m) (p : Fin n) : (classDrawing hk α β).a i < (classDrawing hk α β).b p ↔ α i ≤ β p := by
  show 2 * (α i).val * (m + n) + i.val < (2 * (β p).val + 1) * (m + n) + p.val ↔ (α i).val ≤ (β p).val
  have hi := i.isLt
  have hp := p.isLt
  rw [OnePage.lex_lt (by omega) (by omega)]; omega
end BookCrossing.Order
