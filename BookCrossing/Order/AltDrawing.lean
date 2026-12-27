import BookCrossing.Order.Matchings
/-! # The drawing for alternating vertices, and its number of crossings -/
namespace BookCrossing.Order
open BookCrossing
variable {n k s r : Nat}

/-- the drawing: the page of an edge depends only on the number of its set of parallel edges -/
def altDrawing {pg : Nat → Nat} (hpg : ∀ c, c < n → pg c < k) : BookDrawing n n k where
  a i := 2 * i.val
  b p := 2 * p.val + 1
  a_inj i j h := Fin.ext (by omega)
  b_inj p q h := Fin.ext (by omega)
  ab i p h := by omega
  page i p := ⟨pg (par n i.val p.val), hpg _ (par_pla_lt i.isLt p.isLt).1⟩
theorem altDrawing_alternating {pg : Nat → Nat} (hpg : ∀ c, c < n → pg c < k) : Alternating (altDrawing hpg) := by
  constructor
  · intro i j h
    have h1 : 2 * i.val < 2 * j.val := h
    exact ⟨i, show 2 * i.val < 2 * i.val + 1 ∧ 2 * i.val + 1 < 2 * j.val by omega⟩
  · intro p q h
    have h1 : 2 * p.val + 1 < 2 * q.val + 1 := h
    exact ⟨q, show 2 * p.val + 1 < 2 * q.val ∧ 2 * q.val < 2 * q.val + 1 by omega⟩

/-- If the numbers of two sets on the same page differ by at most `n / 2`, then the crossings can be counted for every pair of sets. -/
theorem crossings_altDrawing {pg : Nat → Nat} (hpg : ∀ c, c < n → pg c < k) (hd : ∀ c c', c < n → c' < n → pg c = pg c' → 2 * dist c c' ≤ n) :
    2 * (crossings (altDrawing hpg) : Int) = S n fun c => S n fun c' => if pg c = pg c' then cro n (dist c c') else 0 := by
  obtain ⟨H, hH⟩ : ∃ H : Nat → Nat → Nat → Nat → Int, H = fun c z c' w => if pg c = pg c' ∧ Tri n (dist c c') z w then 1 else 0 := ⟨_, rfl⟩
  have h1 : ∀ i p j q, i < n → p < n → j < n → q < n → crX (altDrawing hpg) i p j q = H (par n i p) (pla n i p) (par n j q) (pla n j q) := fun i p j q hi hp hj hq => by
    unfold crX
    rw [pageN_eq _ hi hp, pageN_eq _ hj hq, posA_eq _ hi, posA_eq _ hj, posB_eq _ hp, posB_eq _ hq, hH]
    have h2 := alternate_par hi hp hj hq
    show _ = if pg (par n i p) = pg (par n j q) ∧ Tri n (dist (par n i p) (par n j q)) (pla n i p) (pla n j q) then 1 else 0
    by_cases h3 : pg (par n i p) = pg (par n j q) ∧ Tri n (dist (par n i p) (par n j q)) (pla n i p) (pla n j q)
    · exact (ite_eq_left (show _ ∧ _ from ⟨h3.1, h2.2 h3.2⟩)).trans (ite_eq_left h3).symm
    · exact (ite_eq_right fun h4 => h3 ⟨h4.1, h2.1 h4.2⟩).trans (ite_eq_right h3).symm
  have perm : ∀ G : Nat → Nat → Int, S n (fun p => S n fun i => G (par n i p) (pla n i p)) = S n fun c => S n fun z => G c z := fun G =>
    S_perm2 (f := fun p i => par n i p) (g := fun p i => pla n i p) (fun p i hp hi => par_pla_lt hi hp) (fun p i q j hp hi hq hj h h' => (par_pla_inj hi hp hj hq h h').symm) G
  rw [two_crossings, S_congr (G := fun p => S n fun i => S n fun c' => S n fun w => H (par n i p) (pla n i p) c' w) fun p hp => by
    rw [S_comm]
    apply S_congr; intro i hi
    exact (S_congr fun q hq => S_congr fun j hj => h1 i p j q hi hp hj hq).trans (perm fun c' w => H (par n i p) (pla n i p) c' w)]
  rw [perm fun c z => S n fun c' => S n fun w => H c z c' w]
  apply S_congr; intro c hc
  rw [S_comm]
  apply S_congr; intro c' hc'
  rw [hH]
  by_cases h2 : pg c = pg c'
  · rw [ite_eq_left h2]
    have h3 : S n (fun z => S n fun w => if pg c = pg c' ∧ Tri n (dist c c') z w then 1 else 0) = S n fun z => S n fun w => if Tri n (dist c c') z w then 1 else 0 :=
      S_ext (fun z => S_ext (fun w => by simp only [h2, true_and]) n) n
    refine h3.trans ?_
    unfold cro
    by_cases h4 : dist c c' = 0
    · rw [ite_eq_left h4, h4]; exact S_zero2 fun z w _ _ => ite_eq_right fun h5 => by unfold Tri at h5; omega
    · rw [ite_eq_right h4]; exact count_Tri (by omega) (hd c c' hc hc' h2)
  · rw [ite_eq_right h2]; exact S_zero2 fun z w _ _ => ite_eq_right fun h5 => h2 h5.1

/-! ### Consecutive intervals on the pages -/
theorem exists_block {l : Nat → Nat} (h0 : l 0 = 0) {c : Nat} : ∀ k, c < l k → ∃ e, e < k ∧ l e ≤ c ∧ c < l (e + 1)
  | 0, h => absurd h (by omega)
  | k + 1, h => by
    by_cases h1 : c < l k
    · obtain ⟨e, h2, h3⟩ := exists_block h0 k h1; exact ⟨e, by omega, h3⟩
    · exact ⟨k, by omega, by omega, h⟩
/-- `s + 1` sets on each of the first `r` pages and `s` sets on each of the other pages -/
theorem exists_altDrawing (hk : 2 ≤ k) (hr : r ≤ k) (hn : n = k * s + r) : ∃ D : BookDrawing n n k, Alternating D ∧
    6 * (crossings D : Int) = r * ((s + 1) * s * (n * (2 * s + 1) - (s + 1) * (s + 2))) + (k - r) * (s * (s - 1) * (n * (2 * s - 1) - s * (s + 1))) := by
  obtain ⟨l, hl⟩ : ∃ l : Nat → Nat, l = fun e => e * s + min e r := ⟨_, rfl⟩
  have l0 : l 0 = 0 := by rw [hl]; simp
  have lk : l k = n := by rw [hl, hn]; dsimp only; rw [Nat.min_eq_right hr]
  have ls : ∀ e, l (e + 1) = l e + (s + if e < r then 1 else 0) := fun e => by rw [hl]; dsimp only; rw [Nat.succ_mul]; split <;> omega
  have lm : ∀ e e', e ≤ e' → l e ≤ l e' := fun e e' h => by rw [hl]; dsimp only; have := Nat.mul_le_mul_right s h; omega
  -- the page of a set
  obtain ⟨pg, hpg⟩ : ∃ pg : Nat → Nat, ∀ c, c < n → pg c < k ∧ l (pg c) ≤ c ∧ c < l (pg c + 1) :=
    ⟨fun c => if h : c < l k then Classical.choose (exists_block l0 k h) else 0, fun c hc => by
      have h : c < l k := by omega
      simp only [h, dite_true]; exact Classical.choose_spec (exists_block l0 k h)⟩
  have uniq : ∀ c e, c < n → l e ≤ c → c < l (e + 1) → pg c = e := fun c e hc h1 h2 => by
    have h3 := hpg c hc
    rcases Nat.lt_trichotomy (pg c) e with h4 | h4 | h4
    · have := lm (pg c + 1) e h4; omega
    · exact h4
    · have := lm (e + 1) (pg c) h4; omega
  have h2s : 2 * s ≤ n := by rw [hn]; exact Nat.le_trans (Nat.mul_le_mul_right s hk) (Nat.le_add_right _ _)
  have hd : ∀ c c', c < n → c' < n → pg c = pg c' → 2 * dist c c' ≤ n := fun c c' hc hc' h => by
    have h1 := hpg c hc
    have h2 := hpg c' hc'
    rw [← h, ls] at h2
    rw [ls] at h1
    unfold dist
    by_cases h3 : pg c < r <;> simp only [h3, ite_true, ite_false] at h1 h2 <;> omega
  refine ⟨altDrawing fun c hc => (hpg c hc).1, altDrawing_alternating _, ?_⟩
  have blocks : ∀ F : Nat → Int, S n F = S k fun e => S (s + if e < r then 1 else 0) fun u => F (l e + u) := fun F => by
    rw [← lk, S_blocks F l0 k fun e _ => lm _ _ (by omega)]
    exact S_ext (fun e => by rw [ls, Nat.add_sub_cancel_left]) k
  have h1 := crossings_altDrawing (fun c hc => (hpg c hc).1) hd
  have h2 : (S n fun c => S n fun c' => if pg c = pg c' then cro n (dist c c') else 0) = S k fun e => S (s + if e < r then 1 else 0) fun u => S (s + if e < r then 1 else 0) fun u' => cro n (dist u u') := by
    rw [blocks]
    apply S_congr; intro e he
    apply S_congr; intro u hu
    have b1 : l (e + 1) ≤ n := by rw [← lk]; exact lm _ _ he
    have b2 := ls e
    have h3 := uniq (l e + u) e (by omega) (by omega) (by omega)
    rw [blocks, h3, S_single_eq he fun e' he' hne => ?_]
    · apply S_congr; intro u' hu'
      rw [ite_eq_left (uniq (l e + u') e (by omega) (by omega) (by omega)).symm]
      unfold dist; rw [Nat.add_sub_add_left, Nat.add_sub_add_left]
    · apply S_eq_zero; intro u' hu'
      have b3 : l (e' + 1) ≤ n := by rw [← lk]; exact lm _ _ he'
      have b4 := ls e'
      exact ite_eq_right fun h4 => hne (by rw [h4]; exact (uniq (l e' + u') e' (by omega) (by omega) (by omega)).symm)
  have h3 : 3 * (S k fun e => S (s + if e < r then 1 else 0) fun u => S (s + if e < r then 1 else 0) fun u' => cro n (dist u u')) =
      r * ((s + 1) * s * (n * (2 * s + 1) - (s + 1) * (s + 2))) + (k - r) * (s * (s - 1) * (n * (2 * s - 1) - s * (s + 1))) := by
    obtain ⟨f, rfl⟩ : ∃ f, k = r + f := ⟨k - r, by omega⟩
    rw [← S_mul, S_append, S_congr (n := r) (G := fun _ => ((s : Int) + 1) * s * (n * (2 * s + 1) - (s + 1) * (s + 2))) fun e he => by
      rw [ite_eq_left he, count_page]; push_cast; grind, S_const]
    rw [S_ext (F := fun i => 3 * S (s + if r + i < r then 1 else 0) fun u => S (s + if r + i < r then 1 else 0) fun u' => cro n (dist u u')) (G := fun _ => (s : Int) * (s - 1) * (n * (2 * s - 1) - s * (s + 1))) (fun e => by
      rw [ite_eq_right (by omega), Nat.add_zero, count_page]), S_const]
    push_cast; grind
  rw [h2] at h1
  omega
end BookCrossing.Order
