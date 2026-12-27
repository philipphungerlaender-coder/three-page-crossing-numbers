import BookCrossing.Every.Bound
import BookCrossing.Order.Drawing
/-! A lower bound for every number of pages: every vertex is replaced by copies, so that both parts have the same size `N = 4 k m n`. -/
namespace BookCrossing.Every
open BookCrossing.Order

/-- an order of the vertices with given kinds -/
theorem exists_circle {N : Nat} (hN : 0 < N) (κ : Nat → Nat) (hκ : ∀ x, κ x ≤ 1) (hs : sumN (N + N) κ = N) : ∃ K : Circ N N, ∀ x, x < N + N → kind K x = κ x := by
  have hL : 0 < N + N := by omega
  obtain ⟨K, hK⟩ := Circ.of_count hN hN (fun t => N * (t / (N + N)) + sumN (t % (N + N)) κ) (by simp [sumN]) (fun t => by
      rcases succ_mod_div (t := t) hL with ⟨h1, h2, h3⟩ | ⟨_, h2, h3⟩
      · rw [h2, h3, Nat.mul_succ]
        have h4 : sumN (t % (N + N) + 1) κ = N := by rw [h1, hs]
        have h5 : sumN 0 κ = 0 := rfl
        have h6 := hκ (t % (N + N))
        rw [show sumN (t % (N + N) + 1) κ = sumN (t % (N + N)) κ + κ (t % (N + N)) from rfl] at h4
        omega
      · rw [h2, h3, show sumN (t % (N + N) + 1) κ = sumN (t % (N + N)) κ + κ (t % (N + N)) from rfl]
        have h6 := hκ (t % (N + N))
        omega)
    (fun t => by rw [Nat.add_mod_right, Nat.add_div_right _ hL, Nat.mul_succ]; omega)
  have h1 : ∀ t, t ≤ N + N → K.c t = sumN t κ := fun t ht => by
    rw [hK]; dsimp only
    by_cases h : t = N + N
    · subst h; rw [Nat.div_self hL, Nat.mod_self, hs]; simp [sumN]
    · rw [Nat.div_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; simp
  refine ⟨K, fun x hx => ?_⟩
  unfold kind
  rw [h1 _ (by omega), h1 _ (by omega)]
  exact Nat.add_sub_cancel_left (n := sumN x κ) (m := κ x)

section
variable {m n : Nat} (K : Circ m n)
theorem kind_sums : sumN (m + n) (kind K) = m ∧ (sumN (m + n) fun i => 1 - kind K i) = n := by
  have h1 := sum_a K fun _ => 1
  have h2 := sum_b K fun _ => 1
  simp only [sumN_const, Nat.mul_one] at h1 h2
  exact ⟨h1.symm, h2.symm⟩
end

theorem final_copies (a b k t c ca cb cu cv : Int) (ha : 1 ≤ a) (hb : 1 ≤ b) (hk : 2 ≤ k) (h1 : 2 * ca = a * (a - 1)) (h2 : 2 * cb = b * (b - 1))
    (h3 : 2 * cu = 4 * k * a * (4 * k * a - 1)) (h4 : 2 * cv = 4 * k * b * (4 * k * b - 1))
    (T : t ≤ 4 * k * a * (4 * k * b) * (4 * k * a * (4 * k * b)) * c + (a * cb * (cv * (4 * k * a * (4 * k * a))) + b * ca * (cu * (4 * k * b * (4 * k * b)))) + a * b * (cu * cv))
    (H : 16 * (k * (8 * k + 3)) * (a * b * (a * b) * (a * b * (a * b))) + 12 * (k * k * (a * b * (a * b))) ≤ 3 * t + 96 * (k * k * k * (a * b * (a * b) * (a * b)))) :
    (8 * k + 3) * (a * b * (a * b)) ≤ 12 * (k * k * k) * (4 * c + a * b * (a + b - 1)) := by
  have e1 : 4 * (a * cb * (cv * (4 * k * a * (4 * k * a)))) = a * (b * (b - 1)) * (4 * k * b * (4 * k * b - 1) * (4 * k * a * (4 * k * a))) := by rw [← h2, ← h4]; grind
  have e2 : 4 * (b * ca * (cu * (4 * k * b * (4 * k * b)))) = b * (a * (a - 1)) * (4 * k * a * (4 * k * a - 1) * (4 * k * b * (4 * k * b))) := by rw [← h1, ← h3]; grind
  have e3 : 4 * (a * b * (cu * cv)) = a * b * (4 * k * a * (4 * k * a - 1) * (4 * k * b * (4 * k * b - 1))) := by rw [← h3, ← h4]; grind
  have hm : 1 ≤ a * b := Int.le_trans ha (by have := Int.mul_le_mul_of_nonneg_left hb (show 0 ≤ a by omega); rwa [Int.mul_one] at this)
  have T' : t ≤ 256 * (k * k * (k * k) * (a * b * (a * b)) * c) + 64 * (k * k * (k * k) * (a * b * (a * b) * (a * b)) * (a + b - 1)) - 32 * (k * k * k * (a * b * (a * b) * (a * b))) + 4 * (k * k * (a * b * (a * b))) := by
    have : 4 * (4 * k * a * (4 * k * b) * (4 * k * a * (4 * k * b)) * c + (a * cb * (cv * (4 * k * a * (4 * k * a))) + b * ca * (cu * (4 * k * b * (4 * k * b)))) + a * b * (cu * cv)) =
        4 * (256 * (k * k * (k * k) * (a * b * (a * b)) * c) + 64 * (k * k * (k * k) * (a * b * (a * b) * (a * b)) * (a + b - 1)) - 32 * (k * k * k * (a * b * (a * b) * (a * b))) + 4 * (k * k * (a * b * (a * b)))) := by
      rw [Int.mul_add, Int.mul_add, Int.mul_add, e1, e2, e3]; grind
    omega
  clear e1 e2 e3 T h1 h2 h3 h4
  generalize a * b = p at *
  generalize a + b - 1 = s at *
  have h5 : 0 < 16 * (k * (p * p)) := Int.mul_pos (by omega) (Int.mul_pos (by omega) (Int.mul_pos (by omega) (by omega)))
  refine Int.le_of_mul_le_mul_left ?_ h5
  have h6 : 16 * (k * (p * p)) * ((8 * k + 3) * (p * p)) = 16 * (k * (8 * k + 3)) * (p * p * (p * p)) := by grind
  have h7 : 16 * (k * (p * p)) * (12 * (k * k * k) * (4 * c + p * s)) = 768 * (k * k * (k * k) * (p * p) * c) + 192 * (k * k * (k * k) * (p * p * p) * s) := by grind
  rw [h6, h7]
  omega

/-- The lower bound for an order of the vertices on the circle and an arbitrary choice of the pages. -/
theorem ordered_bound {m n k : Nat} (K : Circ m n) (pg : Nat → Nat → Nat) (hpg : ∀ a b, pg a b < k) (hk : 2 ≤ k) (hm : 1 ≤ m) (hn : 1 ≤ n) :
    (8 * k + 3) * (m * n * (m * n)) ≤ 12 * (k * k * k) * (4 * TG (colK K pg k) k (m + n) + m * n * (m + n - 1)) := by
  obtain ⟨s1, s2⟩ := kind_sums K
  obtain ⟨c, hc⟩ : ∃ c, c = cp (4 * k * m) (4 * k * n) (kind K) := ⟨_, rfl⟩
  obtain ⟨N, hN⟩ : ∃ N, N = 4 * k * (m * n) := ⟨_, rfl⟩
  have hmn : 1 ≤ m * n := Nat.mul_pos hm hn
  have hN0 : 0 < N := by rw [hN]; exact Nat.mul_pos (by omega) hmn
  have hst : st c (m + n) = N + N := by
    rw [hc, copied_vertices _ _ _ _ (kind_le K), s1, s2, hN]; grind
  have hsum : sumN (N + N) (fun x => kind K (org c (m + n) x)) = N := by
    rw [← hst, copies1 c (m + n) (kind K) (m + n) (Nat.le_refl _), sumN_congr (G := fun i => 4 * k * n * kind K i) fun i _ => by
      rw [hc]; unfold cp; rcases bit_cases (kind_le K i) with h | h <;> rw [h] <;> simp, sumN_mul, s1, hN]
    grind
  obtain ⟨K', hK'⟩ := exists_circle hN0 (fun x => kind K (org c (m + n) x)) (fun x => kind_le K _) hsum
  have hlt := colK_lt K pg k hpg
  -- the pages of the copies
  obtain ⟨pg', hpg'⟩ : ∃ pg' : Nat → Nat → Nat, pg' = fun a b => if colK K pg k (org c (m + n) (K'.pa a)) (org c (m + n) (K'.pb b)) < k then colK K pg k (org c (m + n) (K'.pa a)) (org c (m + n) (K'.pb b)) else 0 := ⟨_, rfl⟩
  have h1 : ∀ a b, pg' a b < k := fun a b => by rw [hpg']; dsimp only; split <;> omega
  have h2 : ∀ x y, x < N + N → y < N + N → colK K' pg' k x y = colK K pg k (org c (m + n) x) (org c (m + n) y) := by
    have key : ∀ x y, x < N + N → y < N + N → kind K' x = 1 → kind K' y = 0 → pg' (K'.c x) (K'.d y) = colK K pg k (org c (m + n) x) (org c (m + n) y) := fun x y hx hy h3 h4 => by
      have h5 := kind_cases K' x
      have h6 := kind_cases K' y
      rw [hpg']; dsimp only
      rw [show K'.pa (K'.c x) = x by rcases h5 with h | h; exact h.2.2.2; omega, show K'.pb (K'.d y) = y by rcases h6 with h | h; omega; exact h.2.2.2]
      rw [hK' x hx] at h3
      rw [hK' y hy] at h4
      exact ite_eq_left ((hlt _ _).2 (by rw [h3, h4]; decide))
    intro x y hx hy
    have e1 := hK' x hx
    have e2 := hK' y hy
    rcases bit_cases (kind_le K' x) with h3 | h3 <;> rcases bit_cases (kind_le K' y) with h4 | h4
    · unfold colK; rw [h3, h4, ← e1, ← e2, h3, h4]; rfl
    · rw [colK_symm K pg, ← key y x hy hx h4 h3]; unfold colK; rw [h3, h4]; rfl
    · rw [← key x y hx hy h3 h4]; unfold colK; rw [h3, h4]; rfl
    · unfold colK; rw [h3, h4, ← e1, ← e2, h3, h4]; rfl
  have h3 : TG (colK K' pg' k) k (N + N) = TG (fun x y => colK K pg k (org c (m + n) x) (org c (m + n) y)) k (N + N) := by
    unfold TG
    exact t4_congr fun x y z w _ _ _ _ => by rw [h2 x z (by omega) (by omega), h2 y w (by omega) (by omega)]
  have H := circle_bound K' pg' h1 hk hmn hN
  have T := copied_crossings (colK K pg k) k (4 * k * m) (4 * k * n) (m + n) (kind K) (kind_le K) hlt
  rw [← hc, hst, ← h3, s1, s2] at T
  generalize TG (colK K' pg' k) k (N + N) = t at *
  have hz := final_copies (m : Int) n k t (TG (colK K pg k) k (m + n)) (ch m) (ch n) (ch (4 * k * m)) (ch (4 * k * n)) (by omega) (by omega) (by omega) (ch_int m) (ch_int n)
    (by have := ch_int (4 * k * m); exact_mod_cast this) (by have := ch_int (4 * k * n); exact_mod_cast this) (by exact_mod_cast T) (by exact_mod_cast H)
  have c2 : ((m + n - 1 : Nat) : Int) = m + n - 1 := by omega
  rw [← c2] at hz
  exact_mod_cast hz

/-- **A lower bound for every number `k ≥ 2` of pages:** at least `(8 k + 3) / (48 k³) m² n² - m n (m + n - 1) / 4` crossings. -/
theorem lower_bound {m n k : Nat} (hk : 2 ≤ k) (D : BookDrawing m n k) : (8 * k + 3) * (m * n * (m * n)) ≤ 12 * (k * k * k) * (4 * crossings D + m * n * (m + n - 1)) := by
  rcases Nat.eq_zero_or_pos m with hm | hm
  · subst hm; simp
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn; simp
  obtain ⟨K, α, β, h⟩ := exists_sorted D hm hn
  have hpg : ∀ a b, pageN D (α a) (β b) < k := fun a b => by
    unfold pageN; split
    · exact (D.page _ _).isLt
    · omega
  have h1 := h.crossings
  rw [crk_eq K _ k hpg] at h1
  rw [Int.ofNat_inj.1 h1]
  exact ordered_bound K _ hpg hk hm hn
end BookCrossing.Every
