/-! Numbers with digits of 9 bits. -/
namespace BookCrossing.K6.Exact

/-- the number with the digits `F 0, ..., F (n - 1)` -/
def pk : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | n + 1, F => pk n F + 2 ^ (9 * n) * F n

theorem pk_nil (F : Nat → Nat) : pk 0 F = 0 := rfl
theorem pk_succ (n : Nat) (F : Nat → Nat) : pk (n + 1) F = pk n F + 2 ^ (9 * n) * F n := rfl
theorem pk_congr : ∀ {n : Nat} {F G : Nat → Nat}, (∀ i, i < n → F i = G i) → pk n F = pk n G
  | 0, _, _, _ => rfl
  | n + 1, F, G, h => by simp only [pk]; rw [pk_congr fun i hi => h i (by omega), h n (by omega)]
theorem pk_add (F G : Nat → Nat) : ∀ n, pk n (fun i => F i + G i) = pk n F + pk n G
  | 0 => rfl
  | n + 1 => by simp only [pk, pk_add F G n, Nat.mul_add]; omega
theorem pk_smul (c : Nat) (F : Nat → Nat) : ∀ n, pk n (fun i => c * F i) = c * pk n F
  | 0 => rfl
  | n + 1 => by simp only [pk, pk_smul c F n]; grind
theorem pk_zero : ∀ n, pk n (fun _ => 0) = 0
  | 0 => rfl
  | n + 1 => by simp only [pk, pk_zero n, Nat.mul_zero]
theorem pk_append (F : Nat → Nat) (a : Nat) : ∀ b, pk (a + b) F = pk a F + 2 ^ (9 * a) * pk b (fun i => F (a + i))
  | 0 => by simp [pk]
  | b + 1 => by
    show pk (a + b) F + 2 ^ (9 * (a + b)) * F (a + b) = _
    rw [pk_append F a b]
    simp only [pk]
    rw [Nat.mul_add 9, Nat.pow_add]; grind
theorem pk_lt : ∀ {n : Nat} {F : Nat → Nat}, (∀ i, i < n → F i < 512) → pk n F < 2 ^ (9 * n)
  | 0, _, _ => by show 0 < 1; decide
  | n + 1, F, h => by
    have h1 := pk_lt (n := n) fun i hi => h i (by omega)
    have h2 := h n (by omega)
    have e : 2 ^ (9 * (n + 1)) = 2 ^ (9 * n) * 512 := by rw [Nat.mul_add, Nat.pow_add]
    have h3 : 2 ^ (9 * n) * F n ≤ 2 ^ (9 * n) * 511 := Nat.mul_le_mul_left _ (by omega)
    simp only [pk]; rw [e]; omega
theorem pk_ones (n : Nat) : 511 * pk n (fun _ => 1) + 1 = 2 ^ (9 * n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have e : 2 ^ (9 * (n + 1)) = 2 ^ (9 * n) * 512 := by rw [Nat.mul_add, Nat.pow_add]
    simp only [pk]; rw [e]; omega

/-- a digit of the number -/
theorem pk_dig {n i : Nat} {F : Nat → Nat} (h : ∀ i, i < n → F i < 512) (hi : i < n) : pk n F / 2 ^ (9 * i) % 512 = F i := by
  obtain ⟨b, rfl⟩ : ∃ b, n = i + (b + 1) := ⟨n - i - 1, by omega⟩
  rw [pk_append, Nat.add_mul_div_left _ _ (Nat.pow_pos (by decide)), Nat.div_eq_of_lt (pk_lt fun j hj => h j (by omega)), Nat.zero_add]
  have e : pk (b + 1) (fun j => F (i + j)) = F i + 512 * pk b (fun j => F (i + (1 + j))) := by
    rw [Nat.add_comm b 1, pk_append]; simp [pk]
  rw [e, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (h i (by omega))]
theorem pk_mod {a b : Nat} {F : Nat → Nat} (h : ∀ i, i < a → F i < 512) : pk (a + b) F % 2 ^ (9 * a) = pk a F := by
  rw [pk_append, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (pk_lt h)]
theorem pk_div {a b : Nat} {F : Nat → Nat} (h : ∀ i, i < a → F i < 512) : pk (a + b) F / 2 ^ (9 * a) = pk b (fun i => F (a + i)) := by
  rw [pk_append, Nat.add_mul_div_left _ _ (Nat.pow_pos (by decide)), Nat.div_eq_of_lt (pk_lt h), Nat.zero_add]

/-! ### Bitwise operations -/
theorem split_op (f : Bool → Bool → Bool) (op : Nat → Nat → Nat) (hop : ∀ x y i, (op x y).testBit i = f (x.testBit i) (y.testBit i)) (h0 : ∀ {x y k : Nat}, x < 2 ^ k → y < 2 ^ k → op x y < 2 ^ k)
    {k x y a b : Nat} (hx : x < 2 ^ k) (hy : y < 2 ^ k) : op (x + 2 ^ k * a) (y + 2 ^ k * b) = op x y + 2 ^ k * op a b := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [hop, Nat.add_comm x, Nat.add_comm y, Nat.add_comm (op x y), Nat.testBit_two_pow_mul_add _ hx, Nat.testBit_two_pow_mul_add _ hy, Nat.testBit_two_pow_mul_add _ (h0 hx hy)]
  split
  · rw [hop]
  · rw [hop]
theorem pk_op (f : Bool → Bool → Bool) (op : Nat → Nat → Nat) (hop : ∀ x y i, (op x y).testBit i = f (x.testBit i) (y.testBit i)) (h0 : ∀ {x y k : Nat}, x < 2 ^ k → y < 2 ^ k → op x y < 2 ^ k)
    (hz : op 0 0 = 0) {F G : Nat → Nat} : ∀ {n : Nat}, (∀ i, i < n → F i < 512) → (∀ i, i < n → G i < 512) → op (pk n F) (pk n G) = pk n fun i => op (F i) (G i)
  | 0, _, _ => hz
  | n + 1, hF, hG => by
    simp only [pk]
    rw [split_op f op hop h0 (pk_lt fun i hi => hF i (by omega)) (pk_lt fun i hi => hG i (by omega)), pk_op f op hop h0 hz (fun i hi => hF i (by omega)) (fun i hi => hG i (by omega))]
theorem pk_and {n : Nat} {F G : Nat → Nat} (hF : ∀ i, i < n → F i < 512) (hG : ∀ i, i < n → G i < 512) : pk n F &&& pk n G = pk n fun i => F i &&& G i :=
  pk_op (· && ·) (· &&& ·) (fun x y i => Nat.testBit_and x y i) (fun _ hy => Nat.and_lt_two_pow _ hy) rfl hF hG
theorem pk_xor {n : Nat} {F G : Nat → Nat} (hF : ∀ i, i < n → F i < 512) (hG : ∀ i, i < n → G i < 512) : pk n F ^^^ pk n G = pk n fun i => F i ^^^ G i :=
  pk_op (fun a b => a ^^ b) (· ^^^ ·) (fun x y i => Nat.testBit_xor x y i) (fun hx hy => Nat.xor_lt_two_pow hx hy) rfl hF hG

/-- the mark (highest bit) of a digit -/
theorem pk_mark {n i : Nat} {F : Nat → Nat} (h : ∀ i, i < n → F i < 512) (hi : i < n) : (pk n F).testBit (9 * i + 8) = decide (256 ≤ F i) := by
  have h1 := pk_dig h hi
  have h2 := h i hi
  rw [Nat.testBit_eq_decide_div_mod_eq, Nat.pow_add, ← Nat.div_div_eq_div_mul]
  have h3 : pk n F / 2 ^ (9 * i) / 2 ^ 8 % 2 = pk n F / 2 ^ (9 * i) % 512 / 256 := by
    show pk n F / 2 ^ (9 * i) / 256 % 2 = _
    omega
  rw [h3, h1]
  by_cases c : 256 ≤ F i
  · rw [decide_eq_true c, decide_eq_true]; omega
  · rw [decide_eq_false c, decide_eq_false]; omega
attribute [irreducible] pk

/-! ### The functions of the kernel and the usual notation -/
theorem n_add (a b : Nat) : Nat.add a b = a + b := rfl
theorem n_mul (a b : Nat) : Nat.mul a b = a * b := rfl
theorem n_sub (a b : Nat) : Nat.sub a b = a - b := rfl
theorem n_div (a b : Nat) : Nat.div a b = a / b := rfl
theorem n_mod (a b : Nat) : Nat.mod a b = a % b := rfl
theorem n_pow (a b : Nat) : Nat.pow a b = a ^ b := rfl
theorem n_land (a b : Nat) : Nat.land a b = a &&& b := rfl
theorem n_lor (a b : Nat) : Nat.lor a b = a ||| b := rfl
theorem n_xor (a b : Nat) : Nat.xor a b = a ^^^ b := rfl
theorem n_shr (a b : Nat) : Nat.shiftRight a b = a / 2 ^ b := Nat.shiftRight_eq_div_pow a b
theorem n_shl (a b : Nat) : Nat.shiftLeft a b = a * 2 ^ b := Nat.shiftLeft_eq a b
end BookCrossing.K6.Exact
