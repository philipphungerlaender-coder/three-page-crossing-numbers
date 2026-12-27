import BookCrossing.Defs
import BookCrossing.Sums
/-! The number of crossings as a sum over all ordered pairs of edges. -/
namespace BookCrossing.OnePage
open BookCrossing

theorem sumFin_congr {n : Nat} {F G : Fin n → Nat} (h : ∀ i, F i = G i) : sumFin n F = sumFin n G := by
  have : F = G := funext h
  rw [this]
theorem sumFin_last (n : Nat) (F : Fin (n + 1) → Nat) : sumFin (n + 1) F = sumFin n (fun i => F i.castSucc) + F (Fin.last n) := by
  simp only [sumFin, List.finRange_succ_last, List.map_append, List.map_map, List.sum_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
  rfl
theorem sumFin_add (n : Nat) (F G : Fin n → Nat) : sumFin n (fun i => F i + G i) = sumFin n F + sumFin n G := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [sumFin_last, ih]; omega
theorem sumFin_zero (n : Nat) : sumFin n (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [sumFin_last, ih]
theorem sumFin_comm (m n : Nat) (F : Fin m → Fin n → Nat) : sumFin m (fun i => sumFin n fun j => F i j) = sumFin n fun j => sumFin m fun i => F i j := by
  induction m with
  | zero => exact (sumFin_zero n).symm
  | succ m ih => simp only [sumFin_last m, ih, sumFin_add]

def pairs {ι : Type} (F : ι → ι → Int) : List ι → Int
  | [] => 0
  | a :: L => lsum (F a) L + pairs F L

theorem dsum_eq_pairs {ι : Type} (F : ι → ι → Int) (sym : ∀ x y, F x y = F y x) : ∀ L, dsum F L = 2 * pairs F L + lsum (fun a => F a a) L
  | [] => rfl
  | a :: L => by
    have ih := dsum_eq_pairs F sym L
    simp only [dsum] at ih ⊢
    simp only [lsum, pairs]
    rw [lsum_add (fun x => F x a) (fun x => lsum (F x) L), lsum_ext (fun x => sym x a), ih]; omega

theorem sum_eq_lsum {ι : Type} (F : ι → Nat) : ∀ L : List ι, (((L.map F).sum : Nat) : Int) = lsum (fun a => (F a : Int)) L
  | [] => rfl
  | a :: L => by simp only [List.map_cons, List.sum_cons, lsum, Int.natCast_add, sum_eq_lsum F L]

/-- the double sum over `p < q` as a sum over the pairs of a list -/
theorem sum_lt_eq_pairs {n : Nat} (F : Fin n → Fin n → Nat) : ∀ L : List (Fin n), L.Pairwise (· < ·) →
    lsum (fun p => lsum (fun q => ((if p < q then F p q else 0 : Nat) : Int)) L) L = pairs (fun p q => (F p q : Int)) L
  | [], _ => rfl
  | a :: L, h => by
    rw [List.pairwise_cons] at h
    have ih := sum_lt_eq_pairs F L h.2
    simp only [lsum, pairs]
    have h1 : lsum (fun q => ((if a < q then F a q else 0 : Nat) : Int)) L = lsum (fun q => (F a q : Int)) L :=
      lsum_congr fun q hq => by rw [ite_eq_left (h.1 q hq)]
    have h2 : lsum (fun p => ((if p < a then F p a else 0 : Nat) : Int) + lsum (fun q => ((if p < q then F p q else 0 : Nat) : Int)) L) L
        = lsum (fun p => lsum (fun q => ((if p < q then F p q else 0 : Nat) : Int)) L) L :=
      lsum_congr fun p hp => by
        have : ¬ p < a := fun h3 => absurd (h.1 p hp) (by simp only [Fin.lt_def] at *; omega)
        rw [ite_eq_right this]; simp
    rw [h1, h2, ih, ite_eq_right (Fin.lt_irrefl a)]; simp

/-- crossings between the edges at `b p` and the edges at `b q` -/
def cr {m n k : Nat} (D : BookDrawing m n k) (p q : Fin n) : Nat :=
  sumFin m fun i => sumFin m fun j => if D.page i p = D.page j q ∧ Alternate (D.a i) (D.b p) (D.a j) (D.b q) then 1 else 0

theorem crossings_eq_pairs {m n k : Nat} (D : BookDrawing m n k) : ((crossings D : Nat) : Int) = pairs (fun p q => (cr D p q : Int)) (List.finRange n) := by
  rw [← sum_lt_eq_pairs (cr D) _ (List.pairwise_lt_finRange n)]
  simp only [crossings, sumFin, sum_eq_lsum]
  rfl

theorem alternate_symm {x y u v : Nat} (_ : x ≠ y) (_ : u ≠ v) (_ : x ≠ v) (_ : u ≠ y) (_ : y ≠ v) : Alternate x y u v ↔ Alternate u v x y := by
  unfold Alternate; omega

theorem cr_symm {m n k : Nat} (D : BookDrawing m n k) {p q : Fin n} (hpq : p ≠ q) : cr D p q = cr D q p := by
  rw [cr, cr, sumFin_comm]
  apply sumFin_congr; intro j
  apply sumFin_congr; intro i
  have h := alternate_symm (D.ab i p) (D.ab j q) (D.ab i q) (D.ab j p) (fun e => hpq (D.b_inj _ _ e))
  by_cases e : D.page i p = D.page j q
  · by_cases e2 : Alternate (D.a i) (D.b p) (D.a j) (D.b q)
    · rw [ite_eq_left ⟨e, e2⟩, ite_eq_left ⟨e.symm, h.mp e2⟩]
    · rw [ite_eq_right fun h3 => e2 h3.2, ite_eq_right fun h3 => e2 (h.mpr h3.2)]
  · rw [ite_eq_right fun h3 => e h3.1, ite_eq_right fun h3 => e h3.1.symm]

end BookCrossing.OnePage
