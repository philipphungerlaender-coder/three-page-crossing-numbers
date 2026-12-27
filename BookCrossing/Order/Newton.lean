import BookCrossing.Order.Poly
/-! # Finite differences and an explicit sum of squares

`B` is the form in the proof of the positivity lemma. Its difference in the direction of the diagonal is twice a sum of squares. -/
namespace BookCrossing.Order

/-- the binomial coefficient `t + i - 1` over `i` -/
def rr : Nat → Nat → Int
  | 0, _ => 1
  | i + 1, t => S t fun s => rr i (s + 1)
theorem rr_zero (t : Nat) : rr 0 t = 1 := rfl
theorem rr_nil (i : Nat) : rr (i + 1) 0 = 0 := rfl
theorem rr_step (i t : Nat) : rr (i + 1) (t + 1) = rr (i + 1) t + rr i (t + 1) := rfl
theorem rr_absorb : ∀ i : Nat, (∀ t : Nat, (t : Int) * rr i (t + 1) = (t + i) * rr i t) ∧ ∀ t : Nat, ((i : Int) + 1) * rr (i + 1) t = t * rr i (t + 1)
  | 0 => by
    refine ⟨fun t => by simp [rr_zero], fun t => ?_⟩
    induction t with
    | zero => simp [rr_nil]
    | succ t ih => simp only [rr_step, rr_zero] at ih ⊢; push_cast at ih ⊢; omega
  | i + 1 => by
    have h := rr_absorb i
    have h1 : ∀ t : Nat, (t : Int) * rr (i + 1) (t + 1) = (t + (i + 1 : Nat)) * rr (i + 1) t := fun t => by
      have := h.2 t
      rw [rr_step]; push_cast; grind
    refine ⟨h1, fun t => ?_⟩
    induction t with
    | zero => simp [rr_nil]
    | succ t ih =>
      have := h1 (t + 1)
      rw [rr_step]; push_cast at *; grind

/-- iterated differences -/
def dd : Nat → (Int → Int) → Int → Int
  | 0, f, u => f u
  | i + 1, f, u => dd i f (u + 1) - dd i f u
theorem P1.diff : ∀ {d : Nat} {f : Int → Int}, P1 (d + 1) f → P1 d fun u => f (u + 1) - f u
  | 0, _, ⟨c, k, hk, e⟩ => fun x => by dsimp only; rw [e, e, hk, hk]; simp
  | d + 1, _, ⟨c, k, hk, e⟩ => (hk.diff.mulx.add (hk.shift 1)).congr fun x => by rw [e, e]; grind
theorem P1.dd {f : Int → Int} {d : Nat} : ∀ {i : Nat}, P1 (d + i) f → P1 d (dd i f)
  | 0, h => h
  | i + 1, h => (P1.dd (i := i) (d := d + 1) (h.mono (by omega))).diff
theorem dd_zero {f : Int → Int} {d i : Nat} (h : P1 d f) (hi : d ≤ i) (u : Int) : dd i f u = 0 :=
  P1.dd (d := 0) (i := i) (h.mono (by omega)) u

/-- the sign `(-1) ^ i` -/
def sg : Nat → Int
  | 0 => 1
  | i + 1 => - sg i
theorem sg_mul : ∀ i, sg i * sg i = 1
  | 0 => rfl
  | i + 1 => by simp only [sg]; have := sg_mul i; grind

/-- `F i + F (i + 1) + ⋯`, `n` terms -/
def T : Nat → Nat → (Nat → Int) → Int
  | 0, _, _ => 0
  | n + 1, i, F => F i + T n (i + 1) F
theorem T_eq_zero {F : Nat → Int} : ∀ {n i : Nat}, (∀ k, i ≤ k → F k = 0) → T n i F = 0
  | 0, _, _ => rfl
  | n + 1, i, h => by rw [T, h i (by omega), T_eq_zero fun k hk => h k (by omega)]; rfl
/-- a term of Newton's formula -/
def ph (t : Nat) (f : Nat → Int) (k : Nat) : Int := sg k * rr k t * f k
/-- the differences at the next point -/
def nx (f : Nat → Int) (k : Nat) : Int := f k + f (k + 1)
theorem T_step (t : Nat) (f : Nat → Int) : ∀ n i : Nat, T n i (ph (t + 1) (nx f)) = T n i (ph t f) + sg i * (rr i (t + 1) - rr i t) * f i - sg (i + n) * (rr (i + n) (t + 1) - rr (i + n) t) * f (i + n)
  | 0, i => by simp only [T, Nat.add_zero]; omega
  | n + 1, i => by
    have h := T_step t f n (i + 1)
    rw [show i + 1 + n = i + (n + 1) by omega] at h
    simp only [T]
    rw [h]
    simp only [ph, nx, rr_step i t, sg]
    grind
/-- Newton's formula -/
theorem newton {f : Int → Int} {q : Nat} (hf : P1 (q + 1) f) (x : Int) : ∀ t : Nat, T (q + 1) 0 (ph t fun k => dd k f (x + t)) = f x
  | 0 => by
    rw [T, T_eq_zero fun k hk => by obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩; simp [ph, rr_nil]]
    simp [ph, sg, rr_zero, dd]
  | t + 1 => by
    have h1 := newton hf x t
    have h2 := T_step t (fun k => dd k f (x + t)) (q + 1) 0
    rw [dd_zero hf (i := 0 + (q + 1)) (by omega), h1] at h2
    have h3 : nx (fun k => dd k f (x + t)) = fun k => dd k f (x + (t + 1 : Nat)) := funext fun k => by
      simp only [nx, dd]; rw [show x + ((t + 1 : Nat) : Int) = x + t + 1 by push_cast; omega]; omega
    rw [h3] at h2
    rw [h2, rr_zero, rr_zero]; simp

/-- the antisymmetric part of the form -/
def Off : Nat → Nat → Nat → Nat → (Nat → Int) → (Nat → Int) → Int
  | 0, _, _, _, _, _ => 0
  | n + 1, i, s, t, f, g => ph t f i * T n (i + 1) (ph s g) - ph s g i * T n (i + 1) (ph t f) + Off n (i + 1) s t f g
def B (n i s t : Nat) (f g : Nat → Int) : Int := ((s : Int) - t) * Off n i s t f g + T n i fun k => ((s : Int) + t + 2 * k) * rr k s * rr k t * f k * g k
/-- the difference of the form -/
def En (n i s t : Nat) (f g : Nat → Int) : Int :=
  T n i fun k => ((k : Int) + 1) * (f k * rr k (s + 1) + f (k + 1) * rr (k + 1) (s + 1)) * (g k * rr k (t + 1) + g (k + 1) * rr (k + 1) (t + 1))
theorem step_identity (s t i e a a0 A0 b b0 B0 f f' g g' P Q : Int) (he : e * e = 1)
    (h1 : s * a = (s + i) * a0) (h2 : (i + 1) * A0 = s * a) (h3 : t * b = (t + i) * b0) (h4 : (i + 1) * B0 = t * b) :
    ((s - t) * ((e * b * (f + f')) * (P - e * a * g') - (e * a * (g + g')) * (Q - e * b * f')) + (s + t + 2 + 2 * i) * a * b * (f + f') * (g + g'))
    - ((s - t) * ((e * b0 * f) * P - (e * a0 * g) * Q) + (s + t + 2 * i) * a0 * b0 * f * g)
    - 2 * (i + 1) * (f * a + f' * (A0 + a)) * (g * b + g' * (B0 + b))
    + ((s - t) * (- e) * (b * f' * (P + e * A0 * g') - a * g' * (Q + e * B0 * f')) + f' * g' * (s * (A0 + a) * b + t * (B0 + b) * a))
    = (s - t) * e * ((b - b0) * f * P - (a - a0) * g * Q) + f * g * (s * a * (b - b0) + t * b * (a - a0)) := by
  grind
/-- If the sequences end before `i + n`, then the difference of the form is `2 En`, up to a term that vanishes for `i = 0`. -/
theorem B_step (s t : Nat) (f g : Nat → Int) : ∀ n i : Nat, f (i + n) = 0 → g (i + n) = 0 →
    B n i (s + 1) (t + 1) (nx f) (nx g) = B n i s t f g + 2 * En n i s t f g
      + (((s : Int) - t) * sg i * ((rr i (t + 1) - rr i t) * f i * (T n i (ph s g) - ph s g i) - (rr i (s + 1) - rr i s) * g i * (T n i (ph t f) - ph t f i))
        + f i * g i * (s * rr i (s + 1) * (rr i (t + 1) - rr i t) + t * rr i (t + 1) * (rr i (s + 1) - rr i s)))
  | 0, i, hf, hg => by
    rw [Nat.add_zero] at hf hg
    simp [B, En, Off, T, hf, hg]
  | n + 1, i, hf, hg => by
    have e : i + 1 + n = i + (n + 1) := by omega
    have ih := B_step s t f g n (i + 1) (by rw [e]; exact hf) (by rw [e]; exact hg)
    have hP := T_step s g n (i + 1)
    have hQ := T_step t f n (i + 1)
    rw [e, hg] at hP
    rw [e, hf] at hQ
    have key := step_identity s t i (sg i) (rr i (s + 1)) (rr i s) (rr (i + 1) s) (rr i (t + 1)) (rr i t) (rr (i + 1) t) (f i) (f (i + 1)) (g i) (g (i + 1))
      (T n (i + 1) (ph s g)) (T n (i + 1) (ph t f)) (sg_mul i) ((rr_absorb i).1 s) ((rr_absorb i).2 s) ((rr_absorb i).1 t) ((rr_absorb i).2 t)
    simp only [B, En, Off, T] at ih ⊢
    rw [hP, hQ]
    simp only [ph, nx, sg, rr_step] at ih key ⊢
    push_cast at ih key ⊢
    grind
end BookCrossing.Order
