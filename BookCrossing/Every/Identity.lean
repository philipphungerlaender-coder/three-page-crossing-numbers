import BookCrossing.Every.Levels
/-! The number of crossings on one page in terms of the numbers `L`. -/
namespace BookCrossing.Every

/-- the other edges -/
def co (g : Nat → Nat → Nat) (a b : Nat) : Nat := 1 - g a b
theorem co_le (g : Nat → Nat → Nat) (a b : Nat) : co g a b ≤ 1 := by unfold co; omega
/-- number of crossings on the page `g` -/
def X (g : Nat → Nat → Nat) (n : Nat) : Nat := t4 n fun a b c d => g a c * g b d

section
variable {g : Nat → Nat → Nat} (hg : ∀ a b, g a b ≤ 1)
theorem L_succ (n a b : Nat) (hb : b < n) : L g (n + 1) a b = L g n a b + g a n := by
  unfold L R
  rw [show n + 1 - 1 - b = (n - 1 - b) + 1 by omega]
  simp only [sumN]
  rw [show b + 1 + (n - 1 - b) = n by omega]; omega
theorem L_last (n a : Nat) : L g (n + 1) a n = U g a n + (1 - g a n) * (n - 1 - a) := by
  unfold L R
  rw [show n + 1 - 1 - n = 0 by omega, show n - a - 1 = n - 1 - a by omega]
  simp only [sumN]; omega
include hg
/-- the two sides of an edge -/
theorem L_co : ∀ (n a b : Nat), a < b → b < n → L g n a b + L (co g) n a b = n - 2
  | n + 1, a, b, hab, hb => by
    have hU : ∀ a b, U g a b + U (co g) a b = a := by
      intro a b
      unfold U
      rw [← sumN_add, sumN_congr (G := fun _ => 1) fun r _ => by have := hg r b; unfold co; omega, sumN_const, Nat.mul_one]
    rcases Nat.lt_or_ge b n with h | h
    · have ih := L_co n a b hab h
      rw [L_succ n a b h, L_succ n a b h]
      have := hg a n
      unfold co at *; omega
    · have e : b = n := by omega
      subst e
      rw [L_last, L_last]
      have := hU a b
      rcases bit_cases (hg a b) with h1 | h1
      · unfold co at *; rw [h1]; simp only [Nat.sub_zero, Nat.one_mul, Nat.sub_self, Nat.zero_mul]; omega
      · unfold co at *; rw [h1]; simp only [Nat.sub_zero, Nat.one_mul, Nat.sub_self, Nat.zero_mul]; omega
omit hg in
/-- a weighted sum of the numbers `L` as a sum over triples of vertices -/
theorem triple (w : Nat → Nat → Nat) : ∀ n, t2 n (fun a b => w a b * L g n a b) = t3 n fun a b c => w a b * g a c + w a c * (1 - g a c) + w b c * g a c
  | 0 => rfl
  | n + 1 => by
    rw [t2_succ, t3_succ, ← triple w n, t2_congr (G := fun a b => w a b * L g n a b + w a b * g a n) fun a b _ hb => by rw [L_succ n a b hb, Nat.mul_add], t2_add, t2_add, t2_add,
      t2_fst fun a => w a n * (1 - g a n)]
    have e1 : t2 n (fun a b => w b n * g a n) = sumN n fun b => w b n * U g b n := sumN_congr fun b _ => sumN_mul _ _ _
    have e2 : (sumN n fun a => w a n * L g (n + 1) a n) = (sumN n fun b => w b n * U g b n) + sumN n fun a => w a n * (1 - g a n) * (n - 1 - a) := by
      rw [← sumN_add]
      exact sumN_congr fun a _ => by rw [L_last, Nat.mul_add, Nat.mul_assoc]
    rw [e1, e2]; omega
/-- every quadruple of vertices has three pairs of edges `e`, `f` such that `e` separates the ends of `f`, up to the crossings on the page and among the other edges -/
theorem level_sum : ∀ n, t2 n (fun a b => L g n a b * L (co g) n a b) + X g n + X (co g) n = 3 * t4 n fun _ _ _ _ => 1
  | 0 => rfl
  | n + 1 => by
    have ih := level_sum n
    have e1 : t2 n (fun a b => L g (n + 1) a b * L (co g) (n + 1) a b) = t2 n (fun a b => L g n a b * L (co g) n a b) + t2 n (fun a b => co g a n * L g n a b) + t2 n fun a b => g a n * L (co g) n a b := by
      rw [← t2_add, ← t2_add]
      refine t2_congr fun a b _ hb => ?_
      rw [L_succ n a b hb, L_succ n a b hb]
      rcases bit_cases (hg a n) with h | h <;> unfold co <;> rw [h] <;> grind
    have e2 : (sumN n fun a => L g (n + 1) a n * L (co g) (n + 1) a n) = t3 n fun _ _ _ => 1 := by
      rw [t3_mid fun _ => 1, ← col_bij n (fun a => g a n) (fun x => 1 * (x * (n - 1 - x))) fun a => hg _ _]
      refine sumN_congr fun a ha => ?_
      have h := L_co hg (n + 1) a n ha (Nat.lt_succ_self n)
      rw [L_last] at h ⊢
      show _ = 1 * ((U g a n + (1 - g a n) * (n - 1 - a)) * _)
      rw [Nat.one_mul]
      congr 1; unfold U at *; omega
    have e3 : t2 n (fun a b => co g a n * L g n a b) + t2 n (fun a b => g a n * L (co g) n a b) + t3 n (fun _ _ _ => 1) + t3 n (fun a b c => g a c * g b n) + t3 n (fun a b c => co g a c * co g b n) =
        3 * t3 n fun _ _ _ => 1 := by
      rw [triple fun a _ => co g a n, triple fun a _ => g a n, ← t3_add, ← t3_add, ← t3_add, ← t3_add, ← t3_mul]
      refine t3_congr fun a b c _ _ _ => ?_
      rcases bit_cases (hg a n) with h | h <;> rcases bit_cases (hg a c) with h1 | h1 <;> rcases bit_cases (hg b n) with h2 | h2 <;> unfold co <;> rw [h, h1, h2]
    rw [t2_succ, e1, e2, show X g (n + 1) = X g n + t3 n fun a b c => g a c * g b n from rfl, show X (co g) (n + 1) = X (co g) n + t3 n fun a b c => co g a c * co g b n from rfl, t4_succ]
    omega
/-- crossings between the other edges -/
theorem outer_sum : ∀ n, X (co g) n + t2 n (fun a b => g a b * ((b - a - 1) * out n a b)) = t4 n (fun _ _ _ _ => 1) + X g n
  | 0 => rfl
  | n + 1 => by
    have ih := outer_sum n
    have e1 : t2 n (fun a b => g a b * ((b - a - 1) * out (n + 1) a b)) = t2 n (fun a b => g a b * ((b - a - 1) * out n a b)) + t3 n fun a _ c => g a c := by
      rw [t3_outer, ← t2_add]
      refine t2_congr fun a b _ hb => ?_
      rw [show out (n + 1) a b = out n a b + 1 by unfold out; omega, show b - 1 - a = b - a - 1 by omega, Nat.mul_add, Nat.mul_add, Nat.mul_one]
    have e2 : (sumN n fun a => g a n * ((n - a - 1) * out (n + 1) a n)) = t3 n fun _ b _ => g b n := by
      rw [t3_mid fun b => g b n]
      refine sumN_congr fun a _ => ?_
      rw [show out (n + 1) a n = a by unfold out; omega, show n - a - 1 = n - 1 - a by omega, Nat.mul_comm (n - 1 - a)]
    have e3 : t3 n (fun a b c => co g a c * co g b n) + t3 n (fun a _ c => g a c) + t3 n (fun _ b _ => g b n) = t3 n (fun _ _ _ => 1) + t3 n fun a b c => g a c * g b n := by
      rw [← t3_add, ← t3_add, ← t3_add]
      refine t3_congr fun a b c _ _ _ => ?_
      rcases bit_cases (hg a c) with h1 | h1 <;> rcases bit_cases (hg b n) with h2 | h2 <;> unfold co <;> rw [h1, h2]
    rw [t2_succ, e1, e2, t4_succ, show X g (n + 1) = X g n + t3 n fun a b c => g a c * g b n from rfl, show X (co g) (n + 1) = X (co g) n + t3 n fun a b c => co g a c * co g b n from rfl]
    omega
omit hg in
theorem product_sum (n : Nat) : t2 n (fun a b => (b - a - 1) * out n a b) = 2 * t4 n fun _ _ _ _ => 1 := by
  have h := outer_sum (g := fun _ _ => 1) (fun _ _ => Nat.le_refl 1) n
  have e1 : X (co fun _ _ => 1) n = 0 := by
    have : ∀ n, t4 n (fun _ _ _ _ => 0) = 0 := by
      intro n; unfold t4 t3 t2; simp only [sumN_zero]
    exact this n
  have e2 : t2 n (fun a b => 1 * ((b - a - 1) * out n a b)) = t2 n fun a b => (b - a - 1) * out n a b := t2_congr fun a b _ _ => Nat.one_mul _
  have e3 : X (fun _ _ => 1) n = t4 n fun _ _ _ _ => 1 := rfl
  rw [e1, e2, e3] at h; omega
/-- the number of crossings on one page -/
theorem crossing_identity (n : Nat) : 2 * X g n + t2 n (fun a b => L g n a b * L (co g) n a b) = t2 n (fun a b => (b - a - 1) * out n a b) + t2 n fun a b => g a b * ((b - a - 1) * out n a b) := by
  have h1 := level_sum hg n
  have h2 := outer_sum hg n
  have h3 := product_sum n
  omega
end
end BookCrossing.Every
