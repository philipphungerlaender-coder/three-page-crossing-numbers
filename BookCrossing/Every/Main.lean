import BookCrossing.Every.Bound
import BookCrossing.Order.Drawing
import BookCrossing.Averaging
/-! A lower bound for every number of pages: first for two parts of the same size `n`, then for parts with `m ≥ n` and `n` vertices by averaging over the subgraphs `K_{n,n}`. -/
namespace BookCrossing.Every
open BookCrossing.Order

/-- **Two parts of the same size.** If `n` is small, then the left-hand side is smaller than the last term. -/
theorem square_bound {n k : Nat} (hk : 2 ≤ k) (D : BookDrawing n n k) : (8 * k + 3) * (n * n * (n * n)) ≤ 48 * (k * k * k) * crossings D + 48 * (k * k) * (n * n * n) := by
  rcases Nat.lt_or_ge (48 * (k * k)) ((8 * k + 3) * n) with h | h
  · have hn : 3 * k ≤ n := by
      apply Nat.le_of_not_lt
      intro h1
      have h2 := Nat.mul_le_mul_left (8 * k + 3) (Nat.le_of_lt h1)
      have h3 := Nat.mul_le_mul_right k hk
      have e1 : (8 * k + 3) * (3 * k) = 24 * (k * k) + 9 * k := by grind
      omega
    obtain ⟨K, α, β, hS⟩ := exists_sorted D (by omega) (by omega)
    have hpg : ∀ a b, pageN D (α a) (β b) < k := fun a b => by
      unfold pageN; split
      · exact (D.page _ _).isLt
      · omega
    have h1 := hS.crossings
    rw [crk_eq K _ k hpg] at h1
    rw [Int.ofNat_inj.1 h1]
    have h2 := Nat.div_add_mod (n + k) (4 * k)
    refine circle_bound (t := (n + k) / (4 * k)) (e := (n + k) % (4 * k)) K _ hpg hk ?_ h2.symm (Nat.le_of_lt (Nat.mod_lt _ (by omega)))
    exact (Nat.le_div_iff_mul_le (by omega)).2 (by omega)
  · refine Nat.le_trans ?_ (Nat.le_add_left _ _)
    have := Nat.mul_le_mul_right (n * n * n) h
    rw [show (8 * k + 3) * (n * n * (n * n)) = (8 * k + 3) * n * (n * n * n) by grind]; exact this

/-- **The first part is at least as large as the second one.** -/
theorem wide_bound {n k : Nat} (hk : 2 ≤ k) (d : Nat) (D : BookDrawing (n + d) n k) :
    (8 * k + 3) * ((n + d) * (n + d) * (n * n)) ≤ 48 * (k * k * k) * crossings D + 48 * (k * k) * ((n + d) * (n + d) * n) := by
  rcases Nat.lt_or_ge (48 * (k * k)) ((8 * k + 3) * n) with h | h
  · obtain ⟨w, hw⟩ : ∃ w, (8 * k + 3) * n = 48 * (k * k) + w := ⟨(8 * k + 3) * n - 48 * (k * k), by omega⟩
    have hn : 2 ≤ n := by
      apply Nat.le_of_not_lt
      intro h1
      have h2 := Nat.mul_le_mul_left (8 * k + 3) (show n ≤ 1 by omega)
      have h3 := Nat.mul_le_mul_right k hk
      omega
    have key : ∀ (d : Nat) (D : BookDrawing (n + d) n k), w * ((n + d) * (n + d - 1)) * (n * n) ≤ 48 * (k * k * k) * (n - 1) * crossings D + 0 * ((n + d) * (n + d - 1)) * 0 := by
      intro d
      induction d with
      | zero =>
        intro D
        have h1 : (8 * k + 3) * (n * n * (n * n)) ≤ 48 * (k * k * k) * crossings D + 48 * (k * k) * (n * n * n) := square_bound hk D
        show w * (n * (n - 1)) * (n * n) ≤ 48 * (k * k * k) * (n - 1) * crossings D + 0 * (n * (n - 1)) * 0
        rw [show (8 * k + 3) * (n * n * (n * n)) = (8 * k + 3) * n * (n * n * n) by grind, hw, Nat.add_mul] at h1
        have h2 := Nat.mul_le_mul_left (n - 1) (show w * (n * n * n) ≤ 48 * (k * k * k) * crossings D by omega)
        rw [Nat.mul_zero, Nat.add_zero, show w * (n * (n - 1)) * (n * n) = (n - 1) * (w * (n * n * n)) by grind,
          show 48 * (k * k * k) * (n - 1) * crossings D = (n - 1) * (48 * (k * k * k) * crossings D) by grind]
        exact h2
      | succ d ih => intro D; exact averaging (m := n + d) (by omega) ih D
    have h1 := key d D
    obtain ⟨p, hp⟩ : ∃ p, n = p + 1 := ⟨n - 1, by omega⟩
    have h2 : (n - 1) * (n + d) ≤ (n + d - 1) * n := by
      subst hp
      rw [Nat.add_sub_cancel, show p + 1 + d - 1 = p + d by omega]
      grind
    have h3 := Nat.mul_le_mul_left (w * ((n + d) * n)) h2
    have hp1 : 0 < n - 1 := by omega
    generalize crossings D = c at *
    generalize n - 1 = q at *
    generalize n + d - 1 = r at *
    generalize n + d = m at *
    have h4 : q * (w * (m * m * n)) ≤ q * (48 * (k * k * k) * c) := by
      have e1 : q * (w * (m * m * n)) = w * (m * n) * (q * m) := by grind
      have e2 : w * (m * r) * (n * n) = w * (m * n) * (r * n) := by grind
      have e3 : q * (48 * (k * k * k) * c) = 48 * (k * k * k) * q * c := by grind
      rw [e1, e3]; rw [e2] at h1; omega
    have h5 := Nat.le_of_mul_le_mul_left h4 hp1
    have e4 : (8 * k + 3) * (m * m * (n * n)) = (8 * k + 3) * n * (m * m * n) := by grind
    rw [e4, hw, Nat.add_mul]; omega
  · refine Nat.le_trans ?_ (Nat.le_add_left _ _)
    have := Nat.mul_le_mul_right ((n + d) * (n + d) * n) h
    rw [show (8 * k + 3) * ((n + d) * (n + d) * (n * n)) = (8 * k + 3) * n * ((n + d) * (n + d) * n) by grind]; exact this

/-- the same drawing with the two parts exchanged -/
def flip {m n k : Nat} (D : BookDrawing m n k) : BookDrawing n m k where
  a := D.b
  b := D.a
  a_inj := D.b_inj
  b_inj := D.a_inj
  ab p i h := D.ab i p h.symm
  page p i := D.page i p
theorem crossings_flip {m n k : Nat} (D : BookDrawing m n k) : crossings (flip D) = crossings D := by
  have h1 := two_crossings D
  have h2 := two_crossings (flip D)
  have e0 : ∀ i p j q, i < n → p < m → j < n → q < m → crX (flip D) i p j q = crX D p i q j := by
    intro i p j q hi hp hj hq
    unfold crX
    rw [pageN_eq _ hi hp, pageN_eq _ hj hq, posA_eq _ hi, posA_eq _ hj, posB_eq _ hp, posB_eq _ hq, pageN_eq D hp hi, pageN_eq D hq hj, posA_eq D hp, posA_eq D hq, posB_eq D hi, posB_eq D hj]
    show (if (D.page ⟨p, hp⟩ ⟨i, hi⟩).val = (D.page ⟨q, hq⟩ ⟨j, hj⟩).val ∧ Alternate (D.b ⟨i, hi⟩) (D.a ⟨p, hp⟩) (D.b ⟨j, hj⟩) (D.a ⟨q, hq⟩) then (1 : Int) else 0) = _
    refine ite_congr (propext (and_congr_right fun _ => ?_)) (fun _ => rfl) fun _ => rfl
    unfold Alternate; omega
  have e1 : (S m fun p => S m fun q => S n fun i => S n fun j => crX (flip D) i p j q) = S n fun i => S n fun j => S m fun p => S m fun q => crX D p i q j := by
    rw [S_congr fun p hp => S_congr fun q hq => S_congr fun i hi => S_congr fun j hj => e0 i p j q hi hp hj hq,
      S_ext (fun p => S_comm (fun q i => S n fun j => crX D p i q j) n m) m, S_comm (fun p i => S m fun q => S n fun j => crX D p i q j) n m]
    refine S_ext (fun i => ?_) n
    rw [S_ext (fun p => S_comm (fun q j => crX D p i q j) n m) m]
    exact S_comm (fun p j => S m fun q => crX D p i q j) n m
  rw [e1] at h2
  omega

/-- **A lower bound for every number `k ≥ 2` of pages:** at least `(8 k + 3) / (48 k³) m² n² - m n max(m, n) / k` crossings. -/
theorem lower_bound {m n k : Nat} (hk : 2 ≤ k) (D : BookDrawing m n k) : (8 * k + 3) * (m * m * (n * n)) ≤ 48 * (k * k * k) * crossings D + 48 * (k * k) * (m * n * max m n) := by
  rcases Nat.le_total n m with h | h
  · obtain ⟨d, rfl⟩ : ∃ d, m = n + d := ⟨m - n, by omega⟩
    have h1 := wide_bound hk d D
    rw [Nat.max_eq_left (by omega), show (n + d) * n * (n + d) = (n + d) * (n + d) * n by grind]
    exact h1
  · obtain ⟨d, rfl⟩ : ∃ d, n = m + d := ⟨n - m, by omega⟩
    have h1 := wide_bound hk d (flip D)
    rw [crossings_flip] at h1
    rw [Nat.max_eq_right (by omega), show m * (m + d) * (m + d) = (m + d) * (m + d) * m by grind, Nat.mul_comm (m * m)]
    exact h1
end BookCrossing.Every
