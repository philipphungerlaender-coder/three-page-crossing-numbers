import BookCrossing.Order.Defs
import BookCrossing.OnePage.Count
/-! # Cutting the circle at another position -/
namespace BookCrossing.Order
open BookCrossing
variable {m n k : Nat}

/-- the new position if the vertices before the position `t` are moved to the end -/
def move (t T x : Nat) : Nat := if t ≤ x then x else x + T
theorem move_lt {t T x y : Nat} (hx : x < T) (hy : y < T) : move t T x < move t T y ↔ Before t x y := by
  unfold move Before; split <;> split <;> omega
theorem move_inj {t T x y : Nat} (hx : x < T) (hy : y < T) (h : move t T x = move t T y) : x = y := by
  unfold move at h; split at h <;> split at h <;> omega
theorem move_alternate {t T x y u v : Nat} (hx : x < T) (hy : y < T) (hu : u < T) (hv : v < T) : Alternate (move t T x) (move t T y) (move t T u) (move t T v) ↔ Alternate x y u v := by
  unfold move Alternate; split <;> split <;> split <;> split <;> omega

theorem exists_bound : ∀ {n : Nat} (f : Fin n → Nat), ∃ T, ∀ i, f i < T
  | 0, _ => ⟨0, fun i => i.elim0⟩
  | n + 1, f => by
    obtain ⟨T, hT⟩ := exists_bound fun i : Fin n => f i.succ
    refine ⟨T + f 0 + 1, fun i => ?_⟩
    by_cases h : i = 0
    · subst h; omega
    · have := hT (i.pred h); simp only [Fin.succ_pred] at this; omega
/-- For every position `t` there is a drawing with the same numbers of crossings and alternating sets in which the vertices follow each other along the spine as in the given drawing from the position `t` on. -/
theorem exists_move (D : BookDrawing m n k) (t : Nat) : ∃ D' : BookDrawing m n k, crossings D' = crossings D ∧ alternations D' = alternations D ∧ ∀ i p, D'.a i < D'.b p ↔ Before t (D.a i) (D.b p) := by
  obtain ⟨T1, h1⟩ := exists_bound D.a
  obtain ⟨T2, h2⟩ := exists_bound D.b
  have ha : ∀ i, D.a i < T1 + T2 := fun i => by have := h1 i; omega
  have hb : ∀ p, D.b p < T1 + T2 := fun p => by have := h2 p; omega
  refine ⟨{ a := fun i => move t (T1 + T2) (D.a i), b := fun p => move t (T1 + T2) (D.b p), a_inj := fun i j h => D.a_inj i j (move_inj (ha i) (ha j) h)
            b_inj := fun p q h => D.b_inj p q (move_inj (hb p) (hb q) h), ab := fun i p h => D.ab i p (move_inj (ha i) (hb p) h), page := D.page }, ?_, ?_, fun i p => move_lt (ha i) (hb p)⟩
  · unfold crossings
    refine OnePage.sumFin_congr fun p => OnePage.sumFin_congr fun q => ?_
    congr 1
    refine OnePage.sumFin_congr fun i => OnePage.sumFin_congr fun j => ?_
    have h := move_alternate (t := t) (ha i) (hb p) (ha j) (hb q)
    by_cases h3 : D.page i p = D.page j q ∧ Alternate (D.a i) (D.b p) (D.a j) (D.b q)
    · rw [ite_eq_left h3, ite_eq_left ⟨h3.1, h.2 h3.2⟩]
    · rw [ite_eq_right h3, ite_eq_right fun h4 => h3 ⟨h4.1, h.1 h4.2⟩]
  · unfold alternations
    refine OnePage.sumFin_congr fun i => OnePage.sumFin_congr fun j => OnePage.sumFin_congr fun p => OnePage.sumFin_congr fun q => ?_
    have h := move_alternate (t := t) (ha i) (ha j) (hb p) (hb q)
    by_cases h3 : i < j ∧ p < q ∧ Alternate (D.a i) (D.a j) (D.b p) (D.b q)
    · rw [ite_eq_left h3, ite_eq_left ⟨h3.1, h3.2.1, h.2 h3.2.2⟩]
    · rw [ite_eq_right h3, ite_eq_right fun h4 => h3 ⟨h4.1, h4.2.1, h.1 h4.2.2⟩]
end BookCrossing.Order
