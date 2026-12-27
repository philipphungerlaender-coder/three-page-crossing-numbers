import BookCrossing.Order.First
/-! # Several pages -/
namespace BookCrossing.Order
variable {m n p d : Nat}

/-- a sum over all pages -/
theorem S_pages {k c : Nat} (hc : c < k) (x : Int) : S k (fun e => if c = e then x else 0) = x := by
  rw [S_single_eq hc fun i _ hne => ite_eq_right (Ne.symm hne), ite_eq_left rfl]
/-- the number of crossings if the edge `a b` lies on the page `pg a b` -/
def crk (K : Circ m n) (pg : Nat → Nat → Nat) : Int :=
  S n fun b => S n fun b' => S m fun a => S m fun a' => if b < b' ∧ pg a b = pg a' b' ∧ a ≠ a' ∧ K.J a b a' b' ≠ 0 then 1 else 0
/-- The lower bound for `k` pages and every order of the vertices on the circle. -/
theorem k_pages (K : Circ m n) (hp : p < m) (hn : d + 1 < n) (k : Nat) (pg : Nat → Nat → Nat) (hpg : ∀ a b, a < m → b < n → pg a b < k) :
    2 * (p * (d + 1)) * (m * n) + k * Phi K p d ≤ 2 * crk K pg + k * (p * (d + 1) * (m * (d + 2) + (n - (d + 2)) * (p + 1))) + 2 * Phi K p d := by
  have h := S_mono (n := k) fun c _ => one_page K hp hn fun a b => decide (pg a b = c)
  simp only [S_add, S_mul, S_const] at h
  have h1 : S k (fun c => edges m n fun a b => decide (pg a b = c)) = m * n := by
    unfold edges
    rw [S_comm (fun c a => S n fun b => if (decide (pg a b = c)) = true then 1 else 0), S_congr (G := fun _ => (n : Int)) fun a ha => by
      rw [S_comm, S_congr (G := fun _ => 1) fun b hb => by simp only [decide_eq_true_eq]; exact S_pages (hpg a b ha hb) 1, S_const, Int.mul_one], S_const]
  have h2 : S k (fun c => PhiOn K p d fun a b => decide (pg a b = c)) = Phi K p d := by
    unfold PhiOn Phi
    rw [S_comm (fun c σ => S m fun a => S n fun b => if (decide (pg a b = c)) = true then phi K p d σ a b else 0)]
    apply S_ext; intro σ
    rw [S_comm (fun c a => S n fun b => if (decide (pg a b = c)) = true then phi K p d σ a b else 0)]
    apply S_congr; intro a ha
    rw [S_comm]
    apply S_congr; intro b hb
    simp only [decide_eq_true_eq]; exact S_pages (hpg a b ha hb) _
  have h3 : S k (fun c => crs K fun a b => decide (pg a b = c)) = crk K pg := by
    unfold crs crk
    rw [S_comm (fun c b => S n fun b' => S m fun a => S m fun a' => _)]
    apply S_congr; intro b hb
    rw [S_comm (fun c b' => S m fun a => S m fun a' => _)]
    apply S_ext; intro b'
    rw [S_comm (fun c a => S m fun a' => _)]
    apply S_congr; intro a ha
    rw [S_comm]
    apply S_ext; intro a'
    simp only [decide_eq_true_eq]
    by_cases h4 : b < b' ∧ pg a b = pg a' b' ∧ a ≠ a' ∧ K.J a b a' b' ≠ 0
    · rw [ite_eq_left h4, S_ext (G := fun e => if pg a b = e then 1 else 0) fun e => by
        by_cases h5 : pg a b = e
        · rw [ite_eq_left h5, ite_eq_left ⟨h4.1, h5, h4.2.1 ▸ h5, h4.2.2⟩]
        · rw [ite_eq_right h5, ite_eq_right fun h6 => h5 h6.2.1]]
      exact S_pages (hpg a b ha hb) 1
    · rw [ite_eq_right h4]
      exact S_eq_zero fun e _ => ite_eq_right fun h5 => h4 ⟨h5.1, h5.2.1.trans h5.2.2.1.symm, h5.2.2.2⟩
  rw [h1, h2, h3] at h
  grind
end BookCrossing.Order
