import BookCrossing.Optimal.Arith
import BookCrossing.Defs
/-!
# An almost normal drawing on the line, seen from one vertex

`P`, `σ` are the positions and the sections of the vertices of one part of `K_{m,n}`, `Q`, `τ` those of the other part.
The sections `0, …, 6` follow each other on the line. The sections 0 and 6 belong to the same group.
In the normal drawing the edge between the sections `σ` and `τ` has page `(σ + τ - 1) / 2` modulo 3.
-/
namespace BookCrossing.Stable.Star
open BookCrossing

structure Line (M N : Nat) where
  P : Fin N → Nat
  Q : Fin M → Nat
  σ : Fin N → Nat
  τ : Fin M → Nat
  pg : Fin N → Fin M → Nat
  hσ : ∀ w, σ w ≤ 6
  hτ : ∀ s, τ s ≤ 6
  par : ∀ w s, (σ w + τ s) % 2 = 1
  hpg : ∀ w s, pg w s < 3
  Pinj : ∀ w w', P w = P w' → w = w'
  Qinj : ∀ s t, Q s = Q t → s = t
  PQ : ∀ w s, P w ≠ Q s
  oPP : ∀ w w', σ w + 2 ≤ σ w' → P w < P w'
  oQQ : ∀ s t, τ s + 2 ≤ τ t → Q s < Q t
  oPQ : ∀ w s, σ w + 2 ≤ τ s → P w < Q s
  oQP : ∀ w s, τ s + 2 ≤ σ w → Q s < P w
  /-- a bound for all positions -/
  Λ : Nat
  hP : ∀ w, P w < Λ
  hQ : ∀ s, Q s < Λ

namespace Line
variable {M N : Nat} (X : Line M N)

/-- vertices of neighbouring sections in the wrong order: `s` should be on the right, on the left of `w` -/
def ivR (w : Fin N) (s : Fin M) : Prop := X.τ s = X.σ w + 1 ∧ X.Q s < X.P w
def ivL (w : Fin N) (s : Fin M) : Prop := X.σ w = X.τ s + 1 ∧ X.P w < X.Q s
/-- wrong page -/
def off (w : Fin N) (s : Fin M) : Prop := X.pg w s ≠ (X.σ w + X.τ s - 1) / 2 % 3
/-- `w` is left of `w'` in the same group -/
def left (w w' : Fin N) : Prop := X.σ w = X.σ w' ∧ X.P w < X.P w' ∨ X.σ w = X.σ w' + 6
instance (w w' : Fin N) : Decidable (X.left w w') := by unfold left; infer_instance

/-- group of a vertex of the other part, counted from `q`: 0 right neighbour, 1 opposite, 2 left neighbour -/
def nb (q : Fin N) (s : Fin M) : Nat := (X.τ s + 5 - X.σ q) / 2 % 3

/-- position counted from `q` to the right, around the circle -/
def rel (q : Fin N) (p : Nat) : Nat := if X.P q < p then p - X.P q else p + X.Λ - X.P q

theorem side (q : Fin N) (hq : ∀ s, ¬ X.ivL q s) (s : Fin M) : (X.τ s = X.σ q + 1 ∧ X.Q s < X.P q) ∨ (X.σ q < X.τ s ∧ X.P q < X.Q s) ∨ (X.τ s < X.σ q ∧ X.Q s < X.P q) := by
  have a3 := X.oPQ q s; have a5 := X.oQP q s; have a7 := hq s; have h4 := X.PQ q s; have b4 := X.par q s
  unfold ivL at a7
  omega

/-- everything seen from `q`, if no vertex on the left of `q` is in the wrong order -/
def data (q : Fin N) (hq : ∀ s, ¬ X.ivL q s) : Data M N where
  ps s := X.rel q (X.Q s)
  pw w := X.rel q (X.P w)
  y s := if X.τ s = X.σ q + 1 ∧ X.Q s < X.P q then 3 else X.nb q s
  z w := if w = q then 4 else if X.σ w % 6 = X.σ q % 6 then (if X.left q w then 0 else 3) else (X.σ w + 6 - X.σ q) / 2 % 3
  d s := (X.pg q s + 2 * X.σ q) % 3
  c w t := if w = q then 3 else (X.pg w t + 2 * X.σ q) % 3
  hy s := by unfold nb; split <;> omega
  hz w := by split <;> (try split) <;> (try split) <;> omega
  hd s := by omega
  inj s t h := by
    apply X.Qinj
    have := X.hQ s; have := X.hQ t; have := X.hP q; have := X.PQ q s; have := X.PQ q t
    unfold rel at h
    split at h <;> split at h <;> omega
  ord s t h := by
    have h1 := X.hQ s; have h2 := X.hQ t; have h3 := X.hP q
    have a1 := X.oQQ s t; have a2 := X.oQQ t s
    have s1 := X.side q hq s
    have t1 := X.side q hq t
    have b1 := X.hσ q; have b2 := X.hτ s; have b3 := X.hτ t; have b4 := X.par q s; have b5 := X.par q t
    unfold nb at h
    unfold rel
    rcases s1 with ⟨s1, s2⟩ | ⟨s1, s2⟩ | ⟨s1, s2⟩ <;> rcases t1 with ⟨t1, t2⟩ | ⟨t1, t2⟩ | ⟨t1, t2⟩
    · rw [ite_eq_left ⟨s1, s2⟩, ite_eq_left ⟨t1, t2⟩] at h; omega
    · rw [ite_eq_left ⟨s1, s2⟩, ite_eq_right (by omega)] at h; omega
    · rw [ite_eq_left ⟨s1, s2⟩, ite_eq_right (by omega)] at h; omega
    · rw [ite_eq_left s2, ite_eq_right (by omega)]; omega
    · rw [ite_eq_right (by omega), ite_eq_right (by omega)] at h
      rw [ite_eq_left s2, ite_eq_left t2]
      have := a1 (by omega); omega
    · rw [ite_eq_left s2, ite_eq_right (by omega)]; omega
    · rw [ite_eq_right (by omega), ite_eq_right (by omega)]
      have := a1 (by omega); omega
    · rw [ite_eq_right (by omega), ite_eq_right (by omega)] at h; omega
    · rw [ite_eq_right (by omega), ite_eq_right (by omega)] at h
      rw [ite_eq_right (by omega), ite_eq_right (by omega)]
      have := a1 (by omega); omega

/-- number of crossings on the edges at `q` -/
noncomputable def cr (q : Fin N) : Int := Su fun s => Su fun t => Su fun w => ic (w ≠ q ∧ X.pg q s = X.pg w t ∧ Alternate (X.P q) (X.Q s) (X.P w) (X.Q t))
theorem cost_eq (q : Fin N) (hq : ∀ s, ¬ X.ivL q s) : (X.data q hq).cost = X.cr q := by
  refine Su_ext fun s => Su_ext fun t => Su_ext fun w => ic_congr ?_
  show (if w = q then 3 else (X.pg w t + 2 * X.σ q) % 3) = (X.pg q s + 2 * X.σ q) % 3 ∧
    (X.rel q (X.P w) < X.rel q (X.Q s) ∧ X.rel q (X.Q s) < X.rel q (X.Q t) ∨ X.rel q (X.Q t) < X.rel q (X.Q s) ∧ X.rel q (X.Q s) < X.rel q (X.P w)) ↔ _
  have p1 := X.hpg q s; have p2 := X.hpg w t
  by_cases hw : w = q
  · rw [ite_eq_left hw]
    constructor
    · intro h; omega
    · intro h; exact absurd hw h.1
  · rw [ite_eq_right hw]
    have h0 : X.P w ≠ X.P q := fun h => hw (X.Pinj _ _ h)
    have h1 := X.hQ s; have h2 := X.hQ t; have h3 := X.hP q; have h4 := X.hP w
    have h5 := X.PQ q s; have h6 := X.PQ q t; have h7 := X.PQ w s; have h8 := X.PQ w t
    have e : (X.rel q (X.P w) < X.rel q (X.Q s) ∧ X.rel q (X.Q s) < X.rel q (X.Q t) ∨ X.rel q (X.Q t) < X.rel q (X.Q s) ∧ X.rel q (X.Q s) < X.rel q (X.P w)) ↔ Alternate (X.P q) (X.Q s) (X.P w) (X.Q t) := by
      rw [Flag.alternate_iff]
      unfold rel
      split <;> split <;> split <;> omega
    rw [e]
    constructor
    · intro h; exact ⟨hw, by omega, h.2⟩
    · intro h; exact ⟨by rw [h.2.1], h.2.2⟩

theorem n1_le (q : Fin N) (hq : ∀ s, ¬ X.ivL q s) : (X.data q hq).n1 ≤ Su fun w => Su fun t => ic (X.off w t) := by
  refine Su_mono fun w => Su_mono fun t => ic_mono fun h => ?_
  obtain ⟨h1, h2⟩ := h
  have b1 := X.hσ q; have b2 := X.hσ w; have b3 := X.hτ t; have b4 := X.par q t; have b5 := X.par w t
  have p := X.hpg w t
  intro ho
  apply h2
  show (if w = q then 3 else (X.pg w t + 2 * X.σ q) % 3) = ((if w = q then 4 else if X.σ w % 6 = X.σ q % 6 then (if X.left q w then 0 else 3) else (X.σ w + 6 - X.σ q) / 2 % 3)
    + (if X.τ t = X.σ q + 1 ∧ X.Q t < X.P q then 3 else X.nb q t)) % 3
  have hw : w ≠ q := by
    intro hw
    have h3 : (if w = q then 4 else if X.σ w % 6 = X.σ q % 6 then (if X.left q w then 0 else 3) else (X.σ w + 6 - X.σ q) / 2 % 3) < 4 := h1
    rw [ite_eq_left hw] at h3; omega
  rw [ite_eq_right hw, ite_eq_right hw, ho]
  unfold nb
  by_cases c1 : X.σ w % 6 = X.σ q % 6 <;> by_cases c2 : X.τ t = X.σ q + 1 ∧ X.Q t < X.P q
  · rw [ite_eq_left c1, ite_eq_left c2]; split <;> omega
  · rw [ite_eq_left c1, ite_eq_right c2]; split <;> omega
  · rw [ite_eq_right c1, ite_eq_left c2]; omega
  · rw [ite_eq_right c1, ite_eq_right c2]; omega

theorem n2_le (q : Fin N) (hq : ∀ s, ¬ X.ivL q s) : (X.data q hq).n2 ≤ Su fun w => Su fun s => ic (X.ivR w s ∨ X.ivL w s) := by
  refine Su_mono fun w => Su_mono fun s => ic_mono fun h => ?_
  obtain ⟨h1, h2⟩ := h
  refine Classical.byContradiction fun hn => h2 ?_
  have n1 : ¬ (X.τ s = X.σ w + 1 ∧ X.Q s < X.P w) := fun h => hn (Or.inl h)
  have n2 : ¬ (X.σ w = X.τ s + 1 ∧ X.P w < X.Q s) := fun h => hn (Or.inr h)
  have hw : w ≠ q := by
    intro hw
    have h3 : (if w = q then 4 else if X.σ w % 6 = X.σ q % 6 then (if X.left q w then 0 else 3) else (X.σ w + 6 - X.σ q) / 2 % 3) < 4 := h1
    rw [ite_eq_left hw] at h3; omega
  have h0 : X.P w ≠ X.P q := fun h => hw (X.Pinj _ _ h)
  have e1 : (X.data q hq).z w = if X.σ w % 6 = X.σ q % 6 then (if X.left q w then 0 else 3) else (X.σ w + 6 - X.σ q) / 2 % 3 := ite_eq_right hw
  have e2 : (X.data q hq).y s = if X.τ s = X.σ q + 1 ∧ X.Q s < X.P q then 3 else X.nb q s := rfl
  have e3 : (X.data q hq).pw w = X.rel q (X.P w) := rfl
  have e4 : (X.data q hq).ps s = X.rel q (X.Q s) := rfl
  rw [e1, e2, e3, e4]
  have q1 := X.hQ s; have q2 := X.hP q; have q3 := X.hP w
  have b1 := X.hσ q; have b2 := X.hσ w; have b3 := X.hτ s; have b4 := X.par q s; have b5 := X.par w s
  have o1 := X.oPP w q; have o2 := X.oPP q w; have o3 := X.oPQ w s; have o4 := X.oQP w s; have o5 := X.PQ w s
  -- position of `w` relative to `s`
  have w1 : (X.σ w < X.τ s ∧ X.P w < X.Q s) ∨ (X.τ s < X.σ w ∧ X.Q s < X.P w) := by omega
  have s1 := X.side q hq s
  unfold nb rel left
  clear n1 n2 o3 o4 h1 h2 hn e1 e2 e3 e4
  by_cases c1 : X.σ w % 6 = X.σ q % 6
  · rw [ite_eq_left c1]
    rcases s1 with ⟨s1, s2⟩ | ⟨s1, s2⟩ | ⟨s1, s2⟩ <;> rcases w1 with ⟨w1, w2⟩ | ⟨w1, w2⟩ <;> repeat' split
    all_goals omega
  · rw [ite_eq_right c1]
    rcases s1 with ⟨s1, s2⟩ | ⟨s1, s2⟩ | ⟨s1, s2⟩ <;> rcases w1 with ⟨w1, w2⟩ | ⟨w1, w2⟩ <;> repeat' split
    all_goals omega
end Line
end BookCrossing.Stable.Star
