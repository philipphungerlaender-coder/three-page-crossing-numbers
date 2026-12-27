import BookCrossing.Optimal.Good
/-! # Reflection of the line, and the estimate for every vertex -/
namespace BookCrossing.Stable.Star
open BookCrossing
namespace Line
variable {M N : Nat} (X : Line M N)

/-- the mirror image -/
def refl : Line M N where
  P w := X.Λ - X.P w
  Q s := X.Λ - X.Q s
  σ w := 6 - X.σ w
  τ s := 6 - X.τ s
  pg w s := (2 + 2 * X.pg w s) % 3
  hσ w := by omega
  hτ s := by omega
  par w s := by have := X.par w s; have := X.hσ w; have := X.hτ s; omega
  hpg w s := by omega
  Pinj w w' h := X.Pinj _ _ (by have := X.hP w; have := X.hP w'; omega)
  Qinj s t h := X.Qinj _ _ (by have := X.hQ s; have := X.hQ t; omega)
  PQ w s h := X.PQ w s (by have := X.hP w; have := X.hQ s; omega)
  oPP w w' h := by have := X.oPP w' w; have := X.hσ w; have := X.hσ w'; have := X.hP w; have := X.hP w'; omega
  oQQ s t h := by have := X.oQQ t s; have := X.hτ s; have := X.hτ t; have := X.hQ s; have := X.hQ t; omega
  oPQ w s h := by have := X.oQP w s; have := X.hσ w; have := X.hτ s; have := X.hP w; have := X.hQ s; omega
  oQP w s h := by have := X.oPQ w s; have := X.hσ w; have := X.hτ s; have := X.hP w; have := X.hQ s; omega
  Λ := X.Λ + 1
  hP w := by omega
  hQ s := by omega

theorem refl_ivR (w : Fin N) (s : Fin M) : X.refl.ivR w s ↔ X.ivL w s := by
  show (6 - X.τ s = 6 - X.σ w + 1 ∧ X.Λ - X.Q s < X.Λ - X.P w) ↔ (X.σ w = X.τ s + 1 ∧ X.P w < X.Q s)
  have := X.hσ w; have := X.hτ s; have := X.hP w; have := X.hQ s; omega
theorem refl_ivL (w : Fin N) (s : Fin M) : X.refl.ivL w s ↔ X.ivR w s := by
  show (6 - X.σ w = 6 - X.τ s + 1 ∧ X.Λ - X.P w < X.Λ - X.Q s) ↔ (X.τ s = X.σ w + 1 ∧ X.Q s < X.P w)
  have := X.hσ w; have := X.hτ s; have := X.hP w; have := X.hQ s; omega
theorem refl_off (w : Fin N) (s : Fin M) : X.refl.off w s ↔ X.off w s := by
  show ((2 + 2 * X.pg w s) % 3 ≠ (6 - X.σ w + (6 - X.τ s) - 1) / 2 % 3) ↔ (X.pg w s ≠ (X.σ w + X.τ s - 1) / 2 % 3)
  have := X.hσ w; have := X.hτ s; have := X.par w s; have := X.hpg w s; omega
theorem refl_left (w w' : Fin N) : X.refl.left w w' ↔ X.left w' w := by
  show (6 - X.σ w = 6 - X.σ w' ∧ X.Λ - X.P w < X.Λ - X.P w' ∨ 6 - X.σ w = 6 - X.σ w' + 6) ↔ (X.σ w' = X.σ w ∧ X.P w' < X.P w ∨ X.σ w' = X.σ w + 6)
  have := X.hσ w; have := X.hσ w'; have := X.hP w; have := X.hP w'; omega
theorem refl_nb (q : Fin N) (s : Fin M) : X.refl.nb q s = 2 - X.nb q s := by
  show (6 - X.τ s + 5 - (6 - X.σ q)) / 2 % 3 = 2 - (X.τ s + 5 - X.σ q) / 2 % 3
  have := X.hσ q; have := X.hτ s; have := X.par q s; omega
theorem refl_cr (q : Fin N) : X.refl.cr q = X.cr q := by
  refine Su_ext fun s => Su_ext fun t => Su_ext fun w => ic_congr ?_
  show (w ≠ q ∧ (2 + 2 * X.pg q s) % 3 = (2 + 2 * X.pg w t) % 3 ∧ Alternate (X.Λ - X.P q) (X.Λ - X.Q s) (X.Λ - X.P w) (X.Λ - X.Q t)) ↔ _
  have h1 := X.hP q; have h2 := X.hP w; have h3 := X.hQ s; have h4 := X.hQ t
  have h5 := X.hpg q s; have h6 := X.hpg w t
  have e : Alternate (X.Λ - X.P q) (X.Λ - X.Q s) (X.Λ - X.P w) (X.Λ - X.Q t) ↔ Alternate (X.P q) (X.Q s) (X.P w) (X.Q t) := by
    rw [Flag.alternate_iff, Flag.alternate_iff]; omega
  have e2 : (2 + 2 * X.pg q s) % 3 = (2 + 2 * X.pg w t) % 3 ↔ X.pg q s = X.pg w t := by omega
  rw [e, e2]
theorem refl_gM (q : Fin N) (i : Nat) (hi : i < 3) : X.refl.gM i = X.gM ((2 * i + 2 + X.σ q % 2) % 3) := Su_ext fun s => ic_congr (by
  show ((6 - X.τ s) / 2 % 3 = i) ↔ _
  have h1 := X.hτ s; have h2 := X.par q s
  rcases (by omega : X.τ s = 0 ∨ X.τ s = 1 ∨ X.τ s = 2 ∨ X.τ s = 3 ∨ X.τ s = 4 ∨ X.τ s = 5 ∨ X.τ s = 6) with h | h | h | h | h | h | h <;> rw [h] at h2 ⊢ <;> omega)
theorem refl_gN (hM : M ≠ 0) (q : Fin N) (j : Nat) (hj : j < 3) : X.refl.gN j = X.gN ((2 * j + 2 * (X.σ q % 2)) % 3) := Su_ext fun w => ic_congr (by
  show ((6 - X.σ w) / 2 % 3 = j) ↔ _
  have h1 := X.hσ w; have h2 := X.par2 w q hM
  rcases (by omega : X.σ w = 0 ∨ X.σ w = 1 ∨ X.σ w = 2 ∨ X.σ w = 3 ∨ X.σ w = 4 ∨ X.σ w = 5 ∨ X.σ w = 6) with h | h | h | h | h | h | h <;> rw [h] at h2 ⊢ <;> omega)
variable {a b : Nat}
theorem Glob.refl {T : Int} (h : X.Glob a b T) (q : Fin N) (hM : M ≠ 0) : X.refl.Glob a b T := by
  refine ⟨fun i hi => ?_, fun j hj => ?_, ?_, ?_⟩
  · rw [X.refl_gM q i hi]; exact h.sM _ (Nat.mod_lt _ (by omega))
  · rw [X.refl_gN hM q j hj]; exact h.sN _ (Nat.mod_lt _ (by omega))
  · rw [Su_ext fun w => Su_ext fun t => ic_congr (X.refl_off w t)]; exact h.off
  · rw [Su_ext fun w => Su_ext fun s => ic_congr (show X.refl.ivR w s ∨ X.refl.ivL w s ↔ X.ivR w s ∨ X.ivL w s by rw [X.refl_ivR, X.refl_ivL]; exact Or.comm)]; exact h.iv
theorem fine_refl {K : Int} (q : Fin N) (h : X.refl.Fine a b K q) : X.Fine a b K q := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  rw [Su_ext fun s => ic_congr (show X.refl.ivR q s ∨ X.refl.ivL q s ↔ X.ivR q s ∨ X.ivL q s by rw [X.refl_ivR, X.refl_ivL]; exact Or.comm)] at h1
  rw [Su_ext fun s => ic_congr (show X.refl.nb q s = 1 ∧ X.refl.off q s ↔ X.nb q s = 1 ∧ X.off q s by
    rw [X.refl_off, X.refl_nb]; have := X.nb_lt q s; exact and_congr_left' (by omega))] at h2
  rw [Su_ext fun s => ic_congr (show X.refl.nb q s = 0 ∧ X.refl.off q s ↔ X.nb q s = 2 ∧ X.off q s by
    rw [X.refl_off, X.refl_nb]; have := X.nb_lt q s; exact and_congr_left' (by omega)), Su_ext fun w => ic_congr (X.refl_left q w)] at h3
  rw [Su_ext fun s => ic_congr (show X.refl.nb q s = 2 ∧ X.refl.off q s ↔ X.nb q s = 0 ∧ X.off q s by
    rw [X.refl_off, X.refl_nb]; have := X.nb_lt q s; exact and_congr_left' (by omega)), Su_ext fun w => ic_congr (X.refl_left w q)] at h4
  exact ⟨h1, h2, h4, h3⟩

/-- **Every vertex with few crossings lies almost as in the normal drawing.** -/
theorem fine (hm : M ≤ 3 * a) (hm2 : 3 * a ≤ M + 2) {K : Int} (hK : 1 ≤ K) (ha : 2000000 * (K * K) ≤ a) (hb : 2000000 * (K * K) ≤ b)
    (hX : X.Glob a b (2000000 * (K * K))) (q : Fin N) (h10 : 10 * (Su fun s => ic (X.ivR q s ∨ X.ivL q s)) ≤ 9 * a)
    (hc : 2 * X.cr q ≤ 3 * ((a : Int) * a * b) + 40 * ((a : Int) * a)) : X.Fine a b K q := by
  have hKK : 1 ≤ K * K := by have := Int.mul_nonneg (show 0 ≤ K - 1 by omega) (show 0 ≤ K + 1 by omega); grind
  by_cases h : ∃ s, X.ivL q s
  · obtain ⟨s, hs⟩ := h
    apply X.fine_refl
    refine X.refl.fine_R hm hm2 hK ha hb (Glob.refl X hX q (by omega)) q (fun t ht => ?_) ?_ (by rw [X.refl_cr]; exact hc)
    · have ht := (X.refl_ivL q t).1 ht
      unfold ivL at hs; unfold ivR at ht
      have := X.oQQ s t (by omega); omega
    · rw [Su_ext fun s => ic_congr (show X.refl.ivR q s ∨ X.refl.ivL q s ↔ X.ivR q s ∨ X.ivL q s by rw [X.refl_ivR, X.refl_ivL]; exact Or.comm)]; exact h10
  · exact X.fine_R hm hm2 hK ha hb hX q (fun s hs => h ⟨s, hs⟩) h10 hc

end Line
end BookCrossing.Stable.Star
