/-! Sums over `i < n`, over pairs `a < b < n`, triples and quadruples. -/
namespace BookCrossing.Every

/-! ## Sums over `i < n` -/
/-- `∑ i < n, F i` for natural numbers -/
def sumN : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | n + 1, F => sumN n F + F n

theorem sumN_congr {n : Nat} {F G : Nat → Nat} (h : ∀ i, i < n → F i = G i) : sumN n F = sumN n G := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [sumN]; rw [ih fun i hi => h i (by omega), h n (by omega)]
theorem sumN_add (n : Nat) (F G : Nat → Nat) : sumN n (fun i => F i + G i) = sumN n F + sumN n G := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [sumN, ih]; omega
theorem sumN_zero (n : Nat) : sumN n (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [sumN, ih]
theorem sumN_mul (n c : Nat) (F : Nat → Nat) : sumN n (fun i => c * F i) = c * sumN n F := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [sumN, ih, Nat.mul_add]
theorem sumN_comm (m n : Nat) (F : Nat → Nat → Nat) : sumN m (fun i => sumN n fun j => F i j) = sumN n fun j => sumN m fun i => F i j := by
  induction m with
  | zero => exact (sumN_zero n).symm
  | succ m ih => simp only [sumN, ih, sumN_add]
theorem sumN_le {n : Nat} {F G : Nat → Nat} (h : ∀ i, i < n → F i ≤ G i) : sumN n F ≤ sumN n G := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih => exact Nat.add_le_add (ih fun i hi => h i (by omega)) (h n (by omega))
theorem sumN_const (n c : Nat) : sumN n (fun _ => c) = n * c := by
  induction n with
  | zero => simp [sumN]
  | succ n ih => simp only [sumN, ih, Nat.succ_mul]
theorem sumN_first (F : Nat → Nat) : ∀ n, sumN (n + 1) F = F 0 + sumN n fun i => F (i + 1)
  | 0 => by simp [sumN]
  | n + 1 => by
    rw [show sumN (n + 1 + 1) F = sumN (n + 1) F + F (n + 1) from rfl, sumN_first F n]
    simp only [sumN]; omega
theorem sumN_rev (F : Nat → Nat) : ∀ n, sumN n (fun i => F (n - 1 - i)) = sumN n F
  | 0 => rfl
  | n + 1 => by
    rw [sumN_first, show sumN (n + 1) F = sumN n F + F n from rfl, ← sumN_rev F n, Nat.add_comm]
    congr 1
    exact sumN_congr fun i hi => by congr 1; omega
theorem sumN_split (F : Nat → Nat) (a : Nat) : ∀ b, sumN (a + b) F = sumN a F + sumN b fun i => F (a + i)
  | 0 => by simp [sumN]
  | b + 1 => by
    rw [show sumN (a + (b + 1)) F = sumN (a + b) F + F (a + b) from rfl, sumN_split F a b]
    simp only [sumN]; omega
theorem sumN_mul_right (n c : Nat) (F : Nat → Nat) : sumN n (fun i => F i * c) = sumN n F * c := by
  rw [Nat.mul_comm, ← sumN_mul]; exact sumN_congr fun i _ => Nat.mul_comm _ _

/-! ## Sums over pairs `a < b < n` -/
def t2 (n : Nat) (F : Nat → Nat → Nat) : Nat := sumN n fun b => sumN b fun a => F a b
theorem t2_congr {n : Nat} {F G : Nat → Nat → Nat} (h : ∀ a b, a < b → b < n → F a b = G a b) : t2 n F = t2 n G :=
  sumN_congr fun b hb => sumN_congr fun a ha => h a b ha hb
theorem t2_le {n : Nat} {F G : Nat → Nat → Nat} (h : ∀ a b, a < b → b < n → F a b ≤ G a b) : t2 n F ≤ t2 n G :=
  sumN_le fun b hb => sumN_le fun a ha => h a b ha hb
theorem t2_add (n : Nat) (F G : Nat → Nat → Nat) : t2 n (fun a b => F a b + G a b) = t2 n F + t2 n G := by simp only [t2, sumN_add]
theorem t2_mul (n c : Nat) (F : Nat → Nat → Nat) : t2 n (fun a b => c * F a b) = c * t2 n F := by simp only [t2, sumN_mul]
theorem t2_succ (n : Nat) (F : Nat → Nat → Nat) : t2 (n + 1) F = t2 n F + sumN n fun a => F a n := rfl
/-- summation by rows -/
theorem t2_rows (F : Nat → Nat → Nat) : ∀ n, t2 n F = sumN n fun a => sumN (n - 1 - a) fun j => F a (a + 1 + j)
  | 0 => rfl
  | n + 1 => by
    rw [t2_succ, t2_rows F n, show (sumN (n + 1) fun a => sumN (n + 1 - 1 - a) fun j => F a (a + 1 + j)) =
      (sumN n fun a => sumN (n + 1 - 1 - a) fun j => F a (a + 1 + j)) + sumN (n + 1 - 1 - n) fun j => F n (n + 1 + j) from rfl, show n + 1 - 1 - n = 0 by omega, ← sumN_add]
    show _ = _ + 0
    rw [Nat.add_zero]
    refine sumN_congr fun a ha => ?_
    rw [show n + 1 - 1 - a = (n - 1 - a) + 1 by omega]
    show _ = _ + F a (a + 1 + (n - 1 - a))
    rw [show a + 1 + (n - 1 - a) = n by omega]
theorem t2_fst (φ : Nat → Nat) (n : Nat) : t2 n (fun a _ => φ a) = sumN n fun a => φ a * (n - 1 - a) := by
  rw [t2_rows]
  exact sumN_congr fun a _ => by rw [sumN_const, Nat.mul_comm]
theorem t2_snd (φ : Nat → Nat) (n : Nat) : t2 n (fun _ b => φ b) = sumN n fun b => φ b * b :=
  sumN_congr fun b _ => by rw [sumN_const, Nat.mul_comm]
theorem t2_sumN (k n : Nat) (F : Nat → Nat → Nat → Nat) : t2 n (fun a b => sumN k fun i => F i a b) = sumN k fun i => t2 n (F i) := by
  unfold t2
  rw [sumN_comm]
  exact sumN_congr fun b _ => sumN_comm _ _ _

/-! ## Sums over triples and quadruples -/
def t3 (n : Nat) (F : Nat → Nat → Nat → Nat) : Nat := sumN n fun c => t2 c fun a b => F a b c
def t4 (n : Nat) (F : Nat → Nat → Nat → Nat → Nat) : Nat := sumN n fun d => t3 d fun a b c => F a b c d
theorem t3_congr {n : Nat} {F G : Nat → Nat → Nat → Nat} (h : ∀ a b c, a < b → b < c → c < n → F a b c = G a b c) : t3 n F = t3 n G :=
  sumN_congr fun c hc => t2_congr fun a b hab hb => h a b c hab hb hc
theorem t3_add (n : Nat) (F G : Nat → Nat → Nat → Nat) : t3 n (fun a b c => F a b c + G a b c) = t3 n F + t3 n G := by simp only [t3, t2_add, sumN_add]
theorem t3_mul (n k : Nat) (F : Nat → Nat → Nat → Nat) : t3 n (fun a b c => k * F a b c) = k * t3 n F := by simp only [t3, t2_mul, sumN_mul]
theorem t3_succ (n : Nat) (F : Nat → Nat → Nat → Nat) : t3 (n + 1) F = t3 n F + t2 n fun a b => F a b n := rfl
theorem t3_sumN (k n : Nat) (F : Nat → Nat → Nat → Nat → Nat) : t3 n (fun a b c => sumN k fun i => F i a b c) = sumN k fun i => t3 n (F i) := by
  unfold t3
  rw [sumN_comm]
  exact sumN_congr fun c _ => t2_sumN _ _ _
theorem t4_congr {n : Nat} {F G : Nat → Nat → Nat → Nat → Nat} (h : ∀ a b c d, a < b → b < c → c < d → d < n → F a b c d = G a b c d) : t4 n F = t4 n G :=
  sumN_congr fun d hd => t3_congr fun a b c hab hbc hc => h a b c d hab hbc hc hd
theorem t4_succ (n : Nat) (F : Nat → Nat → Nat → Nat → Nat) : t4 (n + 1) F = t4 n F + t3 n fun a b c => F a b c n := rfl
theorem t4_sumN (k n : Nat) (F : Nat → Nat → Nat → Nat → Nat → Nat) : t4 n (fun a b c d => sumN k fun i => F i a b c d) = sumN k fun i => t4 n (F i) := by
  unfold t4
  rw [sumN_comm]
  exact sumN_congr fun d _ => t3_sumN _ _ _
/-- a function of the first and the last of three elements -/
theorem t3_outer (F : Nat → Nat → Nat) (n : Nat) : t3 n (fun a _ c => F a c) = t2 n fun a c => F a c * (c - 1 - a) :=
  sumN_congr fun c _ => by rw [t2_fst fun a => F a c]
/-- a function of the element in the middle -/
theorem t3_mid (φ : Nat → Nat) : ∀ n, t3 n (fun _ b _ => φ b) = sumN n fun b => φ b * (b * (n - 1 - b))
  | 0 => rfl
  | n + 1 => by
    rw [t3_succ, t3_mid φ n, t2_snd]
    show _ = (sumN n fun b => φ b * (b * (n + 1 - 1 - b))) + φ n * (n * (n + 1 - 1 - n))
    rw [show n + 1 - 1 - n = 0 by omega, Nat.mul_zero, Nat.mul_zero, Nat.add_zero, ← sumN_add]
    refine sumN_congr fun b hb => ?_
    rw [show n + 1 - 1 - b = (n - 1 - b) + 1 by omega, Nat.mul_add, Nat.mul_add, Nat.mul_one]

/-! ## A sum over four indices in increasing order as a sum over all indices -/
theorem sumN_ite (n : Nat) (P : Prop) [Decidable P] (F : Nat → Nat) : sumN n (fun i => if P then F i else 0) = if P then sumN n F else 0 := by
  by_cases h : P
  · simp only [h, ite_true]
  · simp only [h, ite_false, sumN_zero]
theorem sumN_lt (F : Nat → Nat) (b n : Nat) (h : b ≤ n) : sumN n (fun a => if a < b then F a else 0) = sumN b F := by
  have h1 := sumN_split (fun a => if a < b then F a else 0) b (n - b)
  rw [show b + (n - b) = n by omega] at h1
  rw [h1, sumN_congr (n := b) (G := F) fun a ha => ite_eq_left ha, sumN_congr (n := n - b) (G := fun _ => 0) fun a _ => ite_eq_right (by omega), sumN_zero, Nat.add_zero]
theorem swap3 (n : Nat) (G : Nat → Nat → Nat → Nat) : (sumN n fun a => sumN n fun b => sumN n fun c => G a b c) = sumN n fun c => sumN n fun b => sumN n fun a => G a b c := by
  rw [sumN_congr fun a _ => sumN_comm n n (G a), sumN_comm]
  exact sumN_congr fun c _ => sumN_comm n n fun a b => G a b c
theorem swap4 (n : Nat) (G : Nat → Nat → Nat → Nat → Nat) : (sumN n fun a => sumN n fun b => sumN n fun c => sumN n fun d => G a b c d) = sumN n fun d => sumN n fun c => sumN n fun b => sumN n fun a => G a b c d := by
  rw [sumN_congr fun a _ => swap3 n (G a), sumN_comm]
  refine sumN_congr fun d _ => ?_
  rw [sumN_comm]
  exact sumN_congr fun c _ => sumN_comm n n fun a b => G a b c d
theorem full4 (n : Nat) (F : Nat → Nat → Nat → Nat → Nat) :
    (sumN n fun a => sumN n fun b => sumN n fun c => sumN n fun d => if a < b ∧ b < c ∧ c < d then F a b c d else 0) = t4 n F := by
  rw [swap4 n fun a b c d => if a < b ∧ b < c ∧ c < d then F a b c d else 0]
  unfold t4 t3 t2
  refine sumN_congr fun d hd => ?_
  rw [← sumN_lt _ d n (by omega)]
  refine sumN_congr fun c hc => ?_
  rw [← sumN_lt _ c n (by omega), ← sumN_ite]
  refine sumN_congr fun b hb => ?_
  rw [← sumN_lt _ b n (by omega), ← sumN_ite, ← sumN_ite]
  refine sumN_congr fun a ha => ?_
  by_cases h1 : a < b <;> by_cases h2 : b < c <;> by_cases h3 : c < d <;> simp [h1, h2, h3]
end BookCrossing.Every
