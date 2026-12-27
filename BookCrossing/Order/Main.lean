import BookCrossing.Order.TwoPages
import BookCrossing.Order.Rotate
import BookCrossing.Order.AltDrawing
import BookCrossing.Order.Symmetric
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
    obtain ⟨D', h1, h2⟩ := exists_move D t
    have h3 := class_bound hk D' α β (fun i p => (h2 i p).trans (h i p)) (m / k) (n / k) (Nat.mul_div_le m k) (Nat.mul_div_le n k) (fun c => by have := hα c; omega) fun c => by have := hβ c; omega
    rw [h1, ← four_mul_eq, ← four_mul_eq] at h3
    exact Int.ofNat_le.1 (by push_cast at h3 ⊢; exact h3)
  have ord : ClassOrder (classDrawing (by omega) α β) α β := ⟨0, fun i p => by rw [← classDrawing_order (show 0 < k by omega) α β i p]; unfold Before; omega⟩
  refine ⟨⟨classDrawing (by omega) α β, ord, fun _ _ => rfl, Nat.le_antisymm ?_ (low _ ord)⟩, low⟩
  have h3 := classDrawing_le (show 0 < k by omega) α β (m / k) (n / k) hα hβ
  rw [← four_mul_eq, ← four_mul_eq] at h3
  exact Int.ofNat_le.1 (by push_cast at h3 ⊢; exact h3)

/-- Suppose that `k ≥ 2` divides `m` and `n`. Then the drawing of de Klerk, Pasechnik and Salazar has `(m / k) (m - k) (n / k) (n - k) / 4` crossings (see `crossing_number_class_order`), and
no `k`-page drawing whose order of the vertices is invariant under a rotation by `(m + n) / k` positions has fewer crossings. -/
theorem crossing_number_periodic (m n k : Nat) (hk : 2 ≤ k) (hm : k ∣ m) (hn : k ∣ n) (D : BookDrawing m n k) (h : Periodic D) :
    m / k * (m - k) * (n / k * (n - k)) ≤ 4 * crossings D := Order.periodic_bound hk hm hn D h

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
