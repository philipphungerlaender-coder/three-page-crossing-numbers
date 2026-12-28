import BookCrossing.Order.TwoPages
import BookCrossing.Order.Rotate
import BookCrossing.Order.AltDrawing
import BookCrossing.Order.Exact
import BookCrossing.Order.Equality
/-! # Drawings with a given order of the vertices: the statements for the paper -/
namespace BookCrossing
open Order

theorem Order.four_mul_eq {m k : Nat} : (((m / k * (m + m % k - k) : Nat)) : Int) = (m / k : Nat) * (2 * m - k * ((m / k : Nat) + 1)) := by
  have h1 := Nat.div_add_mod m k
  generalize m / k = p at *
  generalize m % k = r at *
  subst h1
  rcases Nat.eq_zero_or_pos p with h2 | h2
  · subst h2; simp
  · obtain ⟨p', rfl⟩ : ∃ p', p = p' + 1 := ⟨p - 1, by omega⟩
    rw [show k * (p' + 1) + r + r - k = k * p' + 2 * r by rw [Nat.mul_succ]; omega]
    push_cast; grind

/-- The drawing of de Klerk, Pasechnik and Salazar is optimal for its order of the vertices. Let `α` and `β` divide the vertices of the two parts into `k ≥ 2` classes whose sizes differ by at most one.
In this drawing the classes follow each other in the order `A₀, B₀, A₁, B₁, …`, the page of every edge is the sum of its two classes modulo `k`, and four times the number of crossings is the number below.
No `k`-page drawing with the same cyclic order of the vertices has fewer crossings. -/
theorem crossing_number_class_order (m n k : Nat) (hk : 2 ≤ k) (α : Fin m → Fin k) (β : Fin n → Fin k)
    (hα : ∀ c, classSize α c = m / k ∨ classSize α c = m / k + 1) (hβ : ∀ c, classSize β c = n / k ∨ classSize β c = n / k + 1) :
    (∃ D : BookDrawing m n k, ClassOrder D α β ∧ (∀ i p, (D.page i p).val = ((α i).val + (β p).val) % k) ∧ 4 * crossings D = m / k * (m + m % k - k) * (n / k * (n + n % k - k))) ∧
      ∀ D : BookDrawing m n k, ClassOrder D α β → m / k * (m + m % k - k) * (n / k * (n + n % k - k)) ≤ 4 * crossings D := by
  have low : ∀ D : BookDrawing m n k, ClassOrder D α β → m / k * (m + m % k - k) * (n / k * (n + n % k - k)) ≤ 4 * crossings D := by
    rintro D ⟨t, h⟩
    obtain ⟨D', h1, _, h2⟩ := exists_move D t
    have h3 := class_bound hk D' α β (fun i p => (h2 i p).trans (h i p)) (m / k) (n / k) (Nat.mul_div_le m k) (Nat.mul_div_le n k) (fun c => by have := hα c; omega) fun c => by have := hβ c; omega
    rw [h1, ← four_mul_eq, ← four_mul_eq] at h3
    exact Int.ofNat_le.1 (by push_cast at h3 ⊢; exact h3)
  have ord : ClassOrder (classDrawing (by omega) α β) α β := ⟨0, fun i p => by rw [← classDrawing_order (show 0 < k by omega) α β i p]; unfold Before; omega⟩
  refine ⟨⟨classDrawing (by omega) α β, ord, fun _ _ => rfl, Nat.le_antisymm ?_ (low _ ord)⟩, low⟩
  have h3 := classDrawing_le (show 0 < k by omega) α β (m / k) (n / k) hα hβ
  rw [← four_mul_eq, ← four_mul_eq] at h3
  exact Int.ofNat_le.1 (by push_cast at h3 ⊢; exact h3)

/-- Suppose that `k ≥ 2` divides `m` and `n`, and that the order of the vertices is invariant under a rotation by `(m + n) / k` positions. Then at least `(k² - 1) m² n² / (12 k²)` sets of two a-vertices and two b-vertices alternate,
and equality holds if and only if the order of the vertices is the same as in the drawing of de Klerk, Pasechnik and Salazar. -/
theorem alternations_periodic (m n k : Nat) (hk : 2 ≤ k) (hm : k ∣ m) (hn : k ∣ n) (hm0 : 0 < m) (hn0 : 0 < n) (D : BookDrawing m n k) (h : Periodic D) :
    (k ^ 2 - 1) * (m / k * n) ^ 2 ≤ 12 * alternations D ∧ ((k ^ 2 - 1) * (m / k * n) ^ 2 = 12 * alternations D ↔
      ∃ (α : Fin m → Fin k) (β : Fin n → Fin k), ClassOrder D α β ∧ (∀ c, classSize α c = m / k) ∧ ∀ c, classSize β c = n / k) := by
  obtain ⟨p, rfl⟩ := hm
  obtain ⟨q, rfl⟩ := hn
  have hp : 0 < p := Nat.pos_of_mul_pos_left hm0
  have hq : 0 < q := Nat.pos_of_mul_pos_left hn0
  have e : (((k ^ 2 - 1) * (p * (k * q)) ^ 2 : Nat) : Int) = (k * k - 1) * ((p * (k * q)) * (p * (k * q))) := by
    have h1 : 1 ≤ k ^ 2 := Nat.pow_pos (by omega)
    rw [Int.natCast_mul, Int.natCast_sub h1]; push_cast; grind
  obtain ⟨K, x, y, hS⟩ := exists_sorted D hm0 hn0
  have hR := periodic_rot hk hp h hS
  have h3 := arcs_nonneg hR
  have h4 := alternations_rot hS hR
  rw [Nat.mul_div_cancel_left _ (by omega), Nat.mul_div_cancel_left _ (by omega)]
  refine ⟨?_, fun h5 => ?_, ?_⟩
  · have := Int.mul_nonneg (show (0 : Int) ≤ 6 * k by omega) h3
    omega
  · have h6 : (6 * k : Int) * arcs K p q = 0 := by omega
    exact classOrder_of_arcs hk hp hq hS hR ((Int.mul_eq_zero.1 h6).resolve_left (by omega))
  · rintro ⟨α, β, ⟨t, ht⟩, hα, hβ⟩
    obtain ⟨D', _, h5, h6⟩ := exists_move D t
    obtain ⟨K', x', y', hS'⟩ := exists_sorted D' hm0 hn0
    have h7 := arcs_of_classes hk hp hq hS' α β (fun i j => (h6 i j).trans (ht i j)) hα hβ
    have h8 := alternations_rot hS' h7.1
    rw [h7.2, h5, Int.mul_zero] at h8
    omega

/-- Suppose that `k ≥ 2` divides `m` and `n`, and that the order of the vertices is invariant under a rotation by `(m + n) / k` positions. Let `t` be the number of sets of two a-vertices and two b-vertices that alternate.
Then a `k`-page drawing with this order has at least `periodicNumber m n k t / (12 k)` crossings. If the order is also invariant under a reflection, then there is a drawing with exactly this number of crossings.
For the drawing of de Klerk, Pasechnik and Salazar this number is `(m / k) (m - k) (n / k) (n - k) / 4`, and it is larger for every larger `t` if `k ≥ 3`. -/
theorem crossing_number_periodic (m n k : Nat) (hk : 2 ≤ k) (hm : k ∣ m) (hn : k ∣ n) (D : BookDrawing m n k) (h : Periodic D) :
    periodicNumber m n k (alternations D) ≤ 12 * k * crossings D ∧
      (Mirrored D → ∃ D' : BookDrawing m n k, D'.a = D.a ∧ D'.b = D.b ∧ 12 * k * (crossings D' : Int) = periodicNumber m n k (alternations D)) := by
  obtain ⟨p, rfl⟩ := hm
  obtain ⟨q, rfl⟩ := hn
  rw [periodicNumber_eq hk]
  exact periodic_bounds hk D h

/-- If the vertices of the two parts of `K_{n,n}` alternate, then the smallest number of crossings of a `k`-page drawing is `alternatingNumber n k ⌊n / k⌋ / 6`, for every `k ≥ 2`. -/
theorem crossing_number_alternating (n k : Nat) (hk : 2 ≤ k) :
    (∃ D : BookDrawing n n k, Alternating D ∧ 6 * (crossings D : Int) = alternatingNumber n k (n / k)) ∧
      ∀ D : BookDrawing n n k, Alternating D → alternatingNumber n k (n / k) ≤ 6 * crossings D := by
  constructor
  · obtain ⟨D, h1, h2⟩ := exists_altDrawing hk (Nat.le_of_lt (Nat.mod_lt n (show 0 < k by omega))) (Nat.div_add_mod n k).symm
    refine ⟨D, h1, h2.trans ?_⟩
    have h3 : (n : Int) = k * (n / k : Nat) + (n % k : Nat) := by have := Nat.div_add_mod n k; rw [← Int.natCast_mul, ← Int.natCast_add, this]
    unfold alternatingNumber
    generalize n / k = s at *
    generalize n % k = r at *
    rw [h3]; grind
  · intro D h
    have h1 := alternating_bound (s := n / k) hk D h (Nat.mul_div_le n k)
    unfold alternatingNumber
    generalize ((n / k : Nat) : Int) = s at *
    grind

/-- For two pages the crossing number is the Zarankiewicz number `⌊m / 2⌋ ⌊(m - 1) / 2⌋ ⌊n / 2⌋ ⌊(n - 1) / 2⌋`, for all `m` and `n`. -/
theorem crossing_number_two_pages (m n c : Nat) (h : IsBookCrossingNumber m n 2 c) : c = m / 2 * ((m - 1) / 2) * (n / 2 * ((n - 1) / 2)) := by
  obtain ⟨⟨D, hD⟩, hc⟩ := h
  have h1 := Order.two_pages D
  have h2 := OnePage.upper_bound_classes m n 2 (by decide)
  have h3 := hc (OnePage.classDrawing m n 2 (by decide))
  have h4 : ∀ m : Nat, m / 2 * (m + m % 2 - 2) = 2 * (m / 2 * ((m - 1) / 2)) := fun m => by
    rw [Nat.mul_left_comm, show m + m % 2 - 2 = 2 * ((m - 1) / 2) by omega]
  rw [h4, h4] at h2
  have h5 : 2 * (m / 2 * ((m - 1) / 2)) * (2 * (n / 2 * ((n - 1) / 2))) = 4 * (m / 2 * ((m - 1) / 2) * (n / 2 * ((n - 1) / 2))) := by grind
  omega
end BookCrossing
