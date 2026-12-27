import BookCrossing.Near.Middle
/-! # Choosing six vertices -/
namespace BookCrossing.Struct
open BookCrossing

section
variable {m n : Nat} (D : BookDrawing m n 3)
/-- number of the page -/
def pg (x : Fin m) (y : Fin n) : Nat := (D.page x y).val
theorem pg_lt (x : Fin m) (y : Fin n) : pg D x y < 3 := (D.page x y).isLt
/-- `x` has almost the same number of edges on every page -/
def BalA (E : Nat) (x : Fin m) : Prop := ∀ c, c < 3 → E * (3 * cn fun y => pg D x y = c) ≤ E * n + n ∧ E * n ≤ E * (3 * cn fun y => pg D x y = c) + n
def BalB (E : Nat) (y : Fin n) : Prop := ∀ c, c < 3 → E * (3 * cn fun x => pg D x y = c) ≤ E * m + m ∧ E * m ≤ E * (3 * cn fun x => pg D x y = c) + m
/-- `x` is in the middle of its class at `y` -/
def MidA (y : Fin n) (x : Fin m) : Prop := Mid D.a (fun x => pg D x y) (D.b y) x
def MidB (x : Fin m) (y : Fin n) : Prop := Mid D.b (fun y => pg D x y) (D.a x) y

theorem class_mid {k : Nat} {C : Fin k → Nat} {M : Fin k → Prop} {q E : Nat} (hE : 100 ≤ E) (hk : 1000 ≤ k) (h1 : E * k ≤ E * (3 * cn fun x => C x = q) + k)
    (h2 : 24 * cn (fun x => C x = q ∧ ¬ M x) ≤ 2 * (k + 23)) : k ≤ 5 * cn fun x => C x = q ∧ M x := by
  have h3 := cn_split (fun x => C x = q) M
  generalize cn (fun x => C x = q) = u at *
  generalize cn (fun x => C x = q ∧ M x) = v at *
  generalize cn (fun x => C x = q ∧ ¬ M x) = w at *
  have h4 : 100 * k ≤ 100 * (3 * u) + k := by
    refine Classical.byContradiction fun h => ?_
    have h5 : 100 * (3 * u) + k + 1 ≤ 100 * k := by omega
    -- `k - 3 u > k / 100`, multiplied by `E`
    have h6 : 3 * u ≤ k := by omega
    obtain ⟨d, hd⟩ := Nat.le.dest h6
    have h7 : E * k = E * (3 * u) + E * d := by rw [← Nat.mul_add, hd]
    have h8 : 100 * d ≤ E * d := Nat.mul_le_mul_right d hE
    omega
  omega

theorem sum_not_mid {k : Nat} {C : Fin k → Nat} {M : Fin k → Prop} (hC : ∀ x, C x < 3) (h : ∀ q, 24 * cn (fun x => C x = q ∧ ¬ M x) ≤ 2 * (k + 23)) : 4 * cn (fun x => ¬ M x) ≤ k + 23 := by
  have h1 : cn (fun x => ¬ M x) ≤ cn (fun x => (C x = 0 ∧ ¬ M x) ∨ ((C x = 1 ∧ ¬ M x) ∨ (C x = 2 ∧ ¬ M x))) := by
    refine cn_mono fun x hx => ?_
    have := hC x
    have h2 : C x = 0 ∨ C x = 1 ∨ C x = 2 := by omega
    rcases h2 with h2 | h2 | h2
    · exact Or.inl ⟨h2, hx⟩
    · exact Or.inr (Or.inl ⟨h2, hx⟩)
    · exact Or.inr (Or.inr ⟨h2, hx⟩)
  have h2 := cn_or (fun x => C x = 0 ∧ ¬ M x) (fun x => (C x = 1 ∧ ¬ M x) ∨ (C x = 2 ∧ ¬ M x))
  have h3 := cn_or (fun x => C x = 1 ∧ ¬ M x) (fun x => C x = 2 ∧ ¬ M x)
  have a0 := h 0
  have a1 := h 1
  have a2 := h 2
  omega

theorem not_midA (y : Fin n) (q : Nat) : 24 * cn (fun x => pg D x y = q ∧ ¬ MidA D y x) ≤ 2 * (m + 23) := not_mid D.a D.a_inj _ _ (fun i => D.ab i y) q
theorem not_midB (x : Fin m) (q : Nat) : 24 * cn (fun y => pg D x y = q ∧ ¬ MidB D x y) ≤ 2 * (n + 23) := not_mid D.b D.b_inj _ _ (fun i h => D.ab x i h.symm) q

/-- the first two vertices -/
def Pair (E : Nat) (x : Fin m) (y : Fin n) : Prop := BalA D E x ∧ BalB D E y ∧ MidA D y x ∧ MidB D x y
open Classical in
theorem many_pairs {E : Nat} (hm : 1000 ≤ m) (hn : 1000 ≤ n) (hA : 100 * cn (fun x => ¬ BalA D E x) ≤ m) (hB : 100 * cn (fun y => ¬ BalB D E y) ≤ n) :
    m ≤ 5 * cn fun x => n ≤ 6 * cn (Pair D E x) := by
  have h0 : ∀ x, cn (fun y => ¬ Pair D E x y) ≤ (if BalA D E x then 0 else n) + (cn (fun y => ¬ BalB D E y) + (cn (fun y => ¬ MidA D y x) + cn fun y => ¬ MidB D x y)) := by
    intro x
    have a1 : cn (fun y => ¬ Pair D E x y) ≤ cn (fun y => ¬ BalA D E x ∨ (¬ BalB D E y ∨ (¬ MidA D y x ∨ ¬ MidB D x y))) := by
      refine cn_mono fun y hy => ?_
      unfold Pair at hy
      by_cases b1 : BalA D E x
      · by_cases b2 : BalB D E y
        · by_cases b3 : MidA D y x
          · exact Or.inr (Or.inr (Or.inr fun b4 => hy ⟨b1, b2, b3, b4⟩))
          · exact Or.inr (Or.inr (Or.inl b3))
        · exact Or.inr (Or.inl b2)
      · exact Or.inl b1
    have a2 := cn_or (fun _ : Fin n => ¬ BalA D E x) (fun y => ¬ BalB D E y ∨ (¬ MidA D y x ∨ ¬ MidB D x y))
    have a3 := cn_or (fun y => ¬ BalB D E y) (fun y => ¬ MidA D y x ∨ ¬ MidB D x y)
    have a4 := cn_or (fun y => ¬ MidA D y x) (fun y => ¬ MidB D x y)
    have a5 : cn (fun _ : Fin n => ¬ BalA D E x) ≤ if BalA D E x then 0 else n := by
      by_cases b : BalA D E x
      · simp only [b, ite_true]
        have := cn_mono (p := fun _ : Fin n => ¬ True) (q := fun _ : Fin n => ¬ True) fun _ h => h
        have h9 := cn_not (n := n) fun _ => True
        rw [cn_true] at h9
        omega
      · simp only [b, ite_false]; exact cn_le _
    omega
  have h1 := sum_le h0
  rw [sumFin_add, sumFin_add, sumFin_add, sum_const] at h1
  have e1 : sumFin m (fun x => if BalA D E x then 0 else n) = cn (fun x => ¬ BalA D E x) * n := by
    unfold cn
    rw [← sum_mul_right]
    refine sumFin_congr fun x => ?_
    by_cases b : BalA D E x <;> simp [b]
  have e2 : sumFin m (fun x => cn fun y => ¬ MidA D y x) = sumFin n fun y => cn fun x => ¬ MidA D y x := cn_comm _
  have e3 : 4 * sumFin n (fun y => cn fun x => ¬ MidA D y x) ≤ n * (m + 23) := by
    rw [← sum_mul, ← sum_const]
    exact sum_le fun y => sum_not_mid (fun x => pg_lt D x y) (not_midA D y)
  have e4 : 4 * sumFin m (fun x => cn fun y => ¬ MidB D x y) ≤ m * (n + 23) := by
    rw [← sum_mul, ← sum_const]
    exact sum_le fun x => sum_not_mid (fun y => pg_lt D x y) (not_midB D x)
  rw [e1, e2] at h1
  -- the exceptional vertices of the first part
  have h2 : cn (fun x => ¬ n ≤ 6 * cn (Pair D E x)) * (5 * n) ≤ sumFin m fun x => 6 * cn fun y => ¬ Pair D E x y := by
    refine sum_ge _ _ fun x hx => ?_
    have := cn_not (Pair D E x)
    omega
  rw [sum_mul] at h2
  have h3 := cn_not fun x => n ≤ 6 * cn (Pair D E x)
  generalize cn (fun x => n ≤ 6 * cn (Pair D E x)) = u at *
  generalize cn (fun x => ¬ n ≤ 6 * cn (Pair D E x)) = v at *
  generalize sumFin m (fun x => cn fun y => ¬ Pair D E x y) = S at *
  generalize sumFin n (fun y => cn fun x => ¬ MidA D y x) = S1 at *
  generalize sumFin m (fun x => cn fun y => ¬ MidB D x y) = S2 at *
  have k1 := Nat.mul_le_mul_right n hA
  have k2 := Nat.mul_le_mul_left m hB
  have k3 : 1000 * n ≤ m * n := Nat.mul_le_mul_right n hm
  have k4 : m * 1000 ≤ m * n := Nat.mul_le_mul_left m hn
  have k5 : n * (m + 23) = m * n + 23 * n := by grind
  have k6 : m * (n + 23) = m * n + 23 * m := by grind
  have k7 : m * (100 * cn fun y => ¬ BalB D E y) = 100 * (m * cn fun y => ¬ BalB D E y) := by grind
  have k8 : 100 * cn (fun x => ¬ BalA D E x) * n = 100 * (cn (fun x => ¬ BalA D E x) * n) := by grind
  rw [k7] at k2
  rw [k8] at k1
  rw [k5] at e3
  rw [k6] at e4
  have k9 : v * (5 * n) = 5 * (v * n) := by grind
  rw [k9] at h2
  have k10 : 10 * (v * n) ≤ 8 * (m * n) := by omega
  have k11 : 10 * v ≤ 8 * m := by
    refine Nat.le_of_mul_le_mul_right (c := n) ?_ (by omega)
    have c1 : 10 * v * n = 10 * (v * n) := by grind
    have c2 : 8 * m * n = 8 * (m * n) := by grind
    omega
  omega

theorem select {E : Nat} (hE : 100 ≤ E) (hm : 1000 ≤ m) (hn : 1000 ≤ n) (hA : 100 * cn (fun x => ¬ BalA D E x) ≤ m) (hB : 100 * cn (fun y => ¬ BalB D E y) ≤ n)
    (Φ : Fin m → Fin n → Fin m → Fin m → Fin n → Fin n → Nat) : ∃ t0 w0 t1 t2 w1 w2, Pair D E t0 w0 ∧
      (pg D t1 w0 = (pg D t0 w0 + 1) % 3 ∧ MidA D w0 t1) ∧ (pg D t2 w0 = (pg D t0 w0 + 2) % 3 ∧ MidA D w0 t2) ∧
      (pg D t0 w1 = (pg D t0 w0 + 1) % 3 ∧ MidB D t0 w1) ∧ (pg D t0 w2 = (pg D t0 w0 + 2) % 3 ∧ MidB D t0 w2) ∧
      n * (n * (m * (m * (n * (m * Φ t0 w0 t1 t2 w1 w2))))) ≤ 18750 * sumFin m fun t0 => sumFin n fun w0 => sumFin m fun t1 => sumFin m fun t2 => sumFin n fun w1 => sumFin n fun w2 => Φ t0 w0 t1 t2 w1 w2 := by
  have hm0 : 0 < m := by omega
  have hn0 : 0 < n := by omega
  obtain ⟨t0, h0, k0⟩ := choose (fun t0 => sumFin n fun w0 => sumFin m fun t1 => sumFin m fun t2 => sumFin n fun w1 => sumFin n fun w2 => Φ t0 w0 t1 t2 w1 w2) (many_pairs D hm hn hA hB) hm0
  obtain ⟨w0, h1, k1⟩ := choose (fun w0 => sumFin m fun t1 => sumFin m fun t2 => sumFin n fun w1 => sumFin n fun w2 => Φ t0 w0 t1 t2 w1 w2) h0 hn0
  have cA : ∀ q, q < 3 → m ≤ 5 * cn fun x => pg D x w0 = q ∧ MidA D w0 x := fun q hq => class_mid hE hm (h1.2.1 q hq).2 (not_midA D w0 q)
  have cB : ∀ q, q < 3 → n ≤ 5 * cn fun y => pg D t0 y = q ∧ MidB D t0 y := fun q hq => class_mid hE hn (h1.1 q hq).2 (not_midB D t0 q)
  obtain ⟨t1, h2, k2⟩ := choose (fun t1 => sumFin m fun t2 => sumFin n fun w1 => sumFin n fun w2 => Φ t0 w0 t1 t2 w1 w2) (cA ((pg D t0 w0 + 1) % 3) (Nat.mod_lt _ (by decide))) hm0
  obtain ⟨t2, h3, k3⟩ := choose (fun t2 => sumFin n fun w1 => sumFin n fun w2 => Φ t0 w0 t1 t2 w1 w2) (cA ((pg D t0 w0 + 2) % 3) (Nat.mod_lt _ (by decide))) hm0
  obtain ⟨w1, h4, k4⟩ := choose (fun w1 => sumFin n fun w2 => Φ t0 w0 t1 t2 w1 w2) (cB ((pg D t0 w0 + 1) % 3) (Nat.mod_lt _ (by decide))) hn0
  obtain ⟨w2, h5, k5⟩ := choose (fun w2 => Φ t0 w0 t1 t2 w1 w2) (cB ((pg D t0 w0 + 2) % 3) (Nat.mod_lt _ (by decide))) hn0
  refine ⟨t0, w0, t1, t2, w1, w2, h1, h2, h3, h4, h5, ?_⟩
  -- multiply the six inequalities
  have step : ∀ {c d k K x y z : Nat}, c * x ≤ k * y → d * y ≤ K * z → c * (d * x) ≤ k * K * z := by
    intro c d k K x y z a1 a2
    have b1 := Nat.mul_le_mul_left d a1
    have b2 := Nat.mul_le_mul_left k a2
    have e1 : d * (c * x) = c * (d * x) := by grind
    have e2 : d * (k * y) = k * (d * y) := by grind
    have e3 : k * (K * z) = k * K * z := by grind
    omega
  have s1 := step k5 k4
  have s2 := step (x := n * Φ t0 w0 t1 t2 w1 w2) s1 k3
  have s3 := step (x := m * (n * Φ t0 w0 t1 t2 w1 w2)) s2 k2
  have s4 := step (x := m * (m * (n * Φ t0 w0 t1 t2 w1 w2))) s3 k1
  have s5 := step (x := n * (m * (m * (n * Φ t0 w0 t1 t2 w1 w2)))) s4 k0
  have e : n * (m * (n * (m * (m * (n * Φ t0 w0 t1 t2 w1 w2))))) = n * (n * (m * (m * (n * (m * Φ t0 w0 t1 t2 w1 w2))))) := by grind
  rw [e] at s5
  exact s5
end
end BookCrossing.Struct
