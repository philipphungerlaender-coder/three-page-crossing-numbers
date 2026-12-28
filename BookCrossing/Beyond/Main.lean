import BookCrossing.Beyond.Final
import BookCrossing.Every.Main
/-! **More than two thirds for all numbers of pages,** for all drawings of `K_{m,n}` with large `m` and `n`. -/
namespace BookCrossing.Beyond
open BookCrossing.Every BookCrossing.Order

/-- a drawing of `K_{N,N}` as a sequence of positions -/
theorem drawing_config {N k : Nat} (hN : 0 < N) (hk : 0 < k) (E : BookDrawing N N k) : ∃ β cl, Config β cl k N ∧ crossings E = TG cl k (2 * N) := by
  obtain ⟨K, α, β, hS⟩ := exists_sorted E hN hN
  have hpg : ∀ a b, pageN E (α a) (β b) < k := fun a b => by
    unfold pageN; split
    · exact (E.page _ _).isLt
    · exact hk
  have h1 := hS.crossings
  rw [crk_eq K _ k hpg] at h1
  refine ⟨kind K, colK K (fun a b => pageN E (α a) (β b)) k, ⟨kind_le K, fun x => by rw [Nat.two_mul]; exact kind_per K x, ?_, ?_, colK_lt K _ k hpg⟩, ?_⟩
  · have h := sum_a K fun _ => 1
    rw [sumN_const, Nat.mul_one, sumN_congr fun s _ => Nat.mul_one _] at h
    rw [Nat.two_mul]; exact h.symm
  · intro x y
    unfold colK
    by_cases c : kind K x = kind K y
    · rw [ite_eq_left c, ite_eq_left c.symm]
    · rw [ite_eq_right c, ite_eq_right (Ne.symm c)]
      have := kind_le K x
      have := kind_le K y
      by_cases c1 : kind K x = 1
      · rw [ite_eq_left c1, ite_eq_right (by omega)]
      · rw [ite_eq_right c1, ite_eq_left (by omega)]
  · rw [Nat.two_mul]; exact Int.ofNat_inj.1 h1

/-- **More vertices in the first part:** the lower bound relative to the square of their number does not get worse. -/
theorem larger_first {N p k x z Y : Nat} (hN : 2 ≤ N) (h : ∀ E : BookDrawing N p k, x * (N * N * Y) ≤ z * crossings E) (d : Nat) (E : BookDrawing (N + d) p k) :
    x * ((N + d) * (N + d) * Y) ≤ z * crossings E := by
  have key : ∀ (d : Nat) (E : BookDrawing (N + d) p k), x * N * ((N + d) * (N + d - 1)) * Y ≤ z * (N - 1) * crossings E + 0 * ((N + d) * (N + d - 1)) * 0 := by
    intro d
    induction d with
    | zero =>
      intro E
      have h1 := Nat.mul_le_mul_left (N - 1) (h E)
      show x * N * (N * (N - 1)) * Y ≤ z * (N - 1) * crossings E + 0 * (N * (N - 1)) * 0
      rw [Nat.mul_zero, Nat.add_zero]
      refine Nat.le_trans (Nat.le_of_eq (by grind)) (Nat.le_trans h1 (Nat.le_of_eq (by grind)))
    | succ d ih => intro E; exact averaging (m := N + d) (by omega) ih E
  have h1 := key d E
  rw [Nat.mul_zero, Nat.add_zero] at h1
  obtain ⟨p', rfl⟩ : ∃ p', N = p' + 2 := ⟨N - 2, by omega⟩
  rw [show p' + 2 - 1 = p' + 1 by omega, show p' + 2 + d - 1 = p' + 1 + d by omega] at h1
  have h2 : (p' + 1) * (p' + 2 + d) ≤ (p' + 1 + d) * (p' + 2) := by grind
  apply Nat.le_of_mul_le_mul_left _ (show 0 < p' + 1 by omega)
  have h3 := Nat.mul_le_mul_left (x * (p' + 2 + d) * Y) h2
  refine Nat.le_trans (Nat.le_of_eq (by grind)) (Nat.le_trans h3 (Nat.le_trans (Nat.le_of_eq (by grind)) (Nat.le_trans h1 (Nat.le_of_eq (by grind)))))
/-- a lower bound for `K_{N,N}` as a lower bound for all larger graphs -/
theorem larger_parts {N k x z : Nat} (hN : 2 ≤ N) (h : ∀ E : BookDrawing N N k, x * (N * N * (N * N)) ≤ z * crossings E) {m n : Nat} (hm : N ≤ m) (hn : N ≤ n) (E : BookDrawing m n k) :
    x * (m * m * (n * n)) ≤ z * crossings E := by
  obtain ⟨d, rfl⟩ : ∃ d, m = N + d := ⟨m - N, by omega⟩
  obtain ⟨e, rfl⟩ : ∃ e, n = N + e := ⟨n - N, by omega⟩
  refine larger_first hN (fun E' => ?_) d E
  have h1 := larger_first (Y := N * N) hN h e (flip E')
  rw [crossings_flip, Nat.mul_comm ((N + e) * (N + e))] at h1
  exact h1

/-- **For all numbers `k ≥ 2` of pages and all `m, n ≥ C k` there are at least `(1 + 1 / D) m² n² / (6 k²)` crossings.** The constants `D` and `C` do not depend on `k`. -/
theorem gap : ∃ D C : Nat, 0 < D ∧ ∀ m n k : Nat, 2 ≤ k → C * k ≤ m → C * k ≤ n → ∀ E : BookDrawing m n k, (D + 1) * (m * m * (n * n)) ≤ 6 * D * (k * k) * crossings E := by
  obtain ⟨D, ρ, k₀, hD, hρ, hk₀, hG⟩ := exists_gain
  refine ⟨2 * (D + 2 * k₀), ρ + 48 * k₀, by omega, fun m n k hk hm hn E => ?_⟩
  rw [Nat.add_mul] at hm hn
  rw [show 6 * (2 * (D + 2 * k₀)) * (k * k) * crossings E = 12 * (D + 2 * k₀) * (k * k * crossings E) by grind]
  rcases Nat.lt_or_ge k k₀ with h | h
  · -- few pages
    have h1 := lower_bound hk E
    have h2 : 48 * (k * k) ≤ min m n := by
      have := Nat.mul_le_mul_right k (Nat.le_of_lt h)
      rw [Nat.mul_assoc] at hm hn
      omega
    have h3 : 48 * (k * k) * (m * n * max m n) ≤ m * m * (n * n) := by
      refine Nat.le_trans (Nat.mul_le_mul_right _ h2) (Nat.le_of_eq ?_)
      rcases Nat.le_total m n with c | c
      · rw [Nat.min_eq_left c, Nat.max_eq_right c]; grind
      · rw [Nat.min_eq_right c, Nat.max_eq_left c]; grind
    generalize crossings E = c at *
    generalize m * m * (n * n) = R at *
    refine gain_mono (D := 2 * k) (by omega) ?_
    have h4 : (8 * k + 2) * R ≤ 48 * (k * k * k) * c := by
      rw [show (8 * k + 3) * R = (8 * k + 2) * R + R by grind] at h1
      omega
    apply Nat.le_of_mul_le_mul_left _ (show 0 < 2 by omega)
    exact Nat.le_trans (Nat.le_of_eq (by grind)) (Nat.le_trans h4 (Nat.le_of_eq (by grind)))
  · -- many pages
    have hN2 : 2 ≤ k * ρ := Nat.le_trans hk (Nat.le_mul_of_pos_right k hρ)
    have h1 : ∀ E : BookDrawing (k * ρ) (k * ρ) k, (2 * D + 1) * (k * ρ * (k * ρ) * (k * ρ * (k * ρ))) ≤ 12 * D * (k * k) * crossings E := by
      intro E
      obtain ⟨β, cl, hK, hc⟩ := drawing_config (by omega) (by omega) E
      have h2 := Nat.mul_le_mul_left (k * k) (hG β cl k (k * ρ) h rfl hK)
      rw [hc]
      refine Nat.le_trans (Nat.le_of_eq (by grind)) (Nat.le_trans h2 (Nat.le_of_eq (by grind)))
    have h2 := larger_parts hN2 h1 (show k * ρ ≤ m by rw [Nat.mul_comm]; omega) (show k * ρ ≤ n by rw [Nat.mul_comm]; omega) E
    rw [Nat.mul_assoc (12 * D)] at h2
    exact gain_mono (by omega) h2
end BookCrossing.Beyond

/-- **More than two thirds for all numbers of pages:** there are constants `D` and `C` such that for all `k ≥ 2` and all `m, n ≥ C k` the crossing number is at least `(1 + 1 / D) m² n² / (6 k²)`. -/
theorem BookCrossing.crossing_number_pages_gap : ∃ D C : Nat, 0 < D ∧ ∀ m n k c : Nat, 2 ≤ k → C * k ≤ m → C * k ≤ n → IsBookCrossingNumber m n k c →
    (D + 1) * (m * m * (n * n)) ≤ 6 * D * (k * k) * c := by
  obtain ⟨D, C, h0, h⟩ := Beyond.gap
  refine ⟨D, C, h0, fun m n k c hk hm hn hc => ?_⟩
  obtain ⟨⟨E, hE⟩, _⟩ := hc
  rw [← hE]; exact h m n k hk hm hn E
