import BookCrossing.Finite.Sets
/-! Least costs of sets of 4 to 8 types for `m = 8`, from three searches. -/
namespace BookCrossing.Finite

/-- the parts of the search are given in order: for every first element `s` the ranges of the second element follow each other from `0` to `N` -/
def chain (N : Nat) : List (Nat × Nat × Nat) → Nat → Nat → Bool
  | [], s, _ => Nat.beq s N
  | x :: L, s, a => Nat.beq x.1 s && (Nat.beq x.2.1 a && bif Nat.beq x.2.2 N then chain N L (s + 1) 0 else chain N L s x.2.2)
theorem chain_spec {N : Nat} : ∀ {L : List (Nat × Nat × Nat)} {s a : Nat}, chain N L s a = true → ∀ {s' t : Nat}, s < s' ∨ (s' = s ∧ a ≤ t) → s' < N → t < N → ∃ x, x ∈ L ∧ x.1 = s' ∧ x.2.1 ≤ t ∧ t < x.2.2
  | [], s, a, h, s', t, h1, h2, _ => by
    have : s = N := beq_true h
    omega
  | x :: L, s, a, h, s', t, h1, h2, h3 => by
    have h : (Nat.beq x.1 s && (Nat.beq x.2.1 a && bif Nat.beq x.2.2 N then chain N L (s + 1) 0 else chain N L s x.2.2)) = true := h
    rw [Bool.and_eq_true, Bool.and_eq_true] at h
    have e1 := beq_true h.1
    have e2 := beq_true h.2.1
    have h4 := h.2.2
    cases c : Nat.beq x.2.2 N
    · rw [c] at h4
      by_cases d : s' = s ∧ t < x.2.2
      · exact ⟨x, by simp, by omega, by omega, d.2⟩
      · obtain ⟨y, y1, y2⟩ := chain_spec (L := L) h4 (s' := s') (t := t) (by omega) h2 h3
        exact ⟨y, List.mem_cons_of_mem _ y1, y2⟩
    · rw [c] at h4
      have e3 := beq_true c
      by_cases d : s' = s
      · exact ⟨x, by simp, by omega, by omega, by omega⟩
      · obtain ⟨y, y1, y2⟩ := chain_spec (L := L) h4 (s' := s') (t := t) (by omega) h2 h3
        exact ⟨y, List.mem_cons_of_mem _ y1, y2⟩

/-- the result of a search in the form that is needed for the induction on the number of types -/
theorem reach_one {A : Mat} {w O H M E p TB lo hi k k' : Nat} {Ks : List Nat} (P : Par A w O H M E) (hhi : hi ≤ 256) (hk : k ≤ 255) (hk' : k' ≤ 255) (hKs : ∀ x, x ∈ Ks → x ≤ 255) (hl : Ks.length ≤ 4)
    {L : List (Nat × Nat × Nat)} (hL : ∀ x, x ∈ L → part w p TB O H M A.R E lo hi k k' Ks x.1 x.2.1 x.2.2 = true) (hc : chain A.N L 0 0 = true) : Reach A lo hi 1 0 (k' :: (Ks ++ [k])) := by
  intro T hT hN _
  match T, hT with
  | [s], _ =>
    refine ⟨[s], .refl _, fun t ht hc' hle => ?_⟩
    have hs := hN s (by simp)
    obtain ⟨x, h1, h2, h3, h4⟩ := chain_spec hc (s' := s) (t := t) (by omega) hs ht
    have h5 := hL x h1
    rw [h2] at h5
    exact part_sound P hhi hk hk' hKs hl hs h5 ht h3 h4 hc' hle
theorem Reach.lo {A : Mat} (sym : ∀ i j, A.D i j = A.D j i) {lo hi j k : Nat} (r : Reach A lo hi j k []) (hk : lo ≤ k + 1) (T : List Nat) (hT : T.length = j) (hN : ∀ x, x ∈ T → x < A.N) : lo ≤ cost A.D T := by
  rcases Nat.lt_or_ge k (cost A.D T) with h | h
  · omega
  · obtain ⟨S, q, h1⟩ := r T hT hN h
    rw [cost_perm sym q]; exact h1.1
theorem Reach.hi {A : Mat} (sym : ∀ i j, A.D i j = A.D j i) {lo hi j k : Nat} (r : Reach A lo hi (j + 1) k []) (hk : j * hi < (j + 2) * (k + 1) + j) (T : List Nat) (hT : T.length = j + 2) (hN : ∀ x, x ∈ T → x < A.N) : hi ≤ cost A.D T := by
  apply Nat.le_of_not_lt; intro hlt
  obtain ⟨x, S0, q, h1, h2⟩ := remove sym (T := T) (by intro e; rw [e] at hT; simp at hT) hN
  have hl := q.length_eq
  rw [hT, List.length_cons] at hl
  rw [hT] at h2
  have h3 : (j + 2) * cost A.D S0 ≤ j * cost A.D T := by rw [Nat.add_mul j 2 (cost A.D T)] at h2; omega
  have h4 : j * (cost A.D T + 1) ≤ j * hi := Nat.mul_le_mul_left j hlt
  rw [Nat.mul_add] at h4
  have h5 : cost A.D S0 ≤ k := Nat.le_of_lt_succ (Nat.lt_of_mul_lt_mul_left (a := j + 2) (by show (j + 2) * cost A.D S0 < (j + 2) * (k + 1); omega))
  obtain ⟨S, q', h6⟩ := r S0 (by omega) (fun y hy => hN y (q.mem_iff.mpr (List.mem_cons_of_mem _ hy))) h5
  have := h6.2 x (hN x (q.mem_iff.mpr (by simp)))
  rw [cost_perm sym (q.trans (q'.cons x))] at hlt; omega

/-- the least costs of 4, 5, 6, 7 and 8 types are at least 4, 12, 20, 32 and 47 -/
theorem costs8 {A : Mat} {w O H M E p TB : Nat} (P : Par A w O H M E) {L1 L2 L3 : List (Nat × Nat × Nat)}
    (h1 : ∀ x, x ∈ L1 → part w p TB O H M A.R E 0 4 1 0 [] x.1 x.2.1 x.2.2 = true) (c1 : chain A.N L1 0 0 = true)
    (h2 : ∀ x, x ∈ L2 → part w p TB O H M A.R E 12 20 12 1 [3, 7] x.1 x.2.1 x.2.2 = true) (c2 : chain A.N L2 0 0 = true)
    (h3 : ∀ x, x ∈ L3 → part w p TB O H M A.R E 32 47 34 1 [4, 9, 16, 24] x.1 x.2.1 x.2.2 = true) (c3 : chain A.N L3 0 0 = true) :
    (∀ T : List Nat, T.length = 4 → (∀ x, x ∈ T → x < A.N) → 4 ≤ cost A.D T) ∧ (∀ T : List Nat, T.length = 5 → (∀ x, x ∈ T → x < A.N) → 12 ≤ cost A.D T) ∧
    (∀ T : List Nat, T.length = 6 → (∀ x, x ∈ T → x < A.N) → 20 ≤ cost A.D T) ∧ (∀ T : List Nat, T.length = 7 → (∀ x, x ∈ T → x < A.N) → 32 ≤ cost A.D T) ∧
    (∀ T : List Nat, T.length = 8 → (∀ x, x ∈ T → x < A.N) → 47 ≤ cost A.D T) := by
  have r1 : Reach A 0 4 1 0 [0, 1] := reach_one P (by decide) (by decide) (by decide) (by decide) (by decide) h1 c1
  have r2 : Reach A 12 20 1 0 [1, 3, 7, 12] := reach_one P (by decide) (by decide) (by decide) (by decide) (by decide) h2 c2
  have r3 : Reach A 32 47 1 0 [1, 4, 9, 16, 24, 34] := reach_one P (by decide) (by decide) (by decide) (by decide) (by decide) h3 c3
  have s1 : Reach A 0 4 3 1 [] := (r1.step P.sym (by decide)).step P.sym (by decide)
  have s2 : Reach A 12 20 5 12 [] := (((r2.step P.sym (by decide)).step P.sym (by decide)).step P.sym (by decide)).step P.sym (by decide)
  have s3 : Reach A 32 47 7 34 [] := (((((r3.step P.sym (by decide)).step P.sym (by decide)).step P.sym (by decide)).step P.sym (by decide)).step P.sym (by decide)).step P.sym (by decide)
  exact ⟨s1.hi P.sym (by decide), s2.lo P.sym (by decide), s2.hi P.sym (by decide), s3.lo P.sym (by decide), s3.hi P.sym (by decide)⟩
end BookCrossing.Finite
