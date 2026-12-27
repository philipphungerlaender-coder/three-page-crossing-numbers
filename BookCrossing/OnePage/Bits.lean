/-! Large natural numbers whose digits in base `2 ^ b` are the values of a function of `d` truth values.
Truth values are given by a function `f : Nat → Bool`; only the values below `d` matter, the others are `false`. -/
namespace BookCrossing.OnePage

def upd (f : Nat → Bool) (d : Nat) (x : Bool) : Nat → Bool := fun i => bif Nat.beq i d then x else f i
def zero : Nat → Bool := fun _ => false
/-- `2 ^ (b * 2 ^ d)` -/
def W (b d : Nat) : Nat := Nat.pow 2 (Nat.mul b (Nat.pow 2 d))

/-- the number with digits `F f` -/
def pack (b : Nat) : (d : Nat) → ((Nat → Bool) → Nat) → Nat
  | 0, F => F zero
  | d + 1, F => pack b d (fun f => F (upd f d false)) + W b d * pack b d (fun f => F (upd f d true))

/-- all values from `d` on are `false` -/
def Low (d : Nat) (f : Nat → Bool) : Prop := ∀ n, d ≤ n → f n = false

theorem beq_ne {i j : Nat} (h : i ≠ j) : Nat.beq i j = false := by
  cases hb : Nat.beq i j
  · rfl
  · exact absurd (Nat.eq_of_beq_eq_true hb) h
theorem upd_same (f : Nat → Bool) (d : Nat) (x : Bool) : upd f d x d = x := by
  show (bif Nat.beq d d then x else f d) = x
  rw [Nat.beq_refl]; rfl
theorem upd_ne (f : Nat → Bool) {d i : Nat} (x : Bool) (h : i ≠ d) : upd f d x i = f i := by
  show (bif Nat.beq i d then x else f i) = f i
  rw [beq_ne h]; rfl
theorem upd_upd (f : Nat → Bool) (d : Nat) (x y : Bool) : upd (upd f d x) d y = upd f d y := by
  funext i
  by_cases h : i = d
  · subst h; rw [upd_same, upd_same]
  · rw [upd_ne _ _ h, upd_ne _ _ h, upd_ne _ _ h]
theorem upd_comm (f : Nat → Bool) {d e : Nat} (x y : Bool) (h : d ≠ e) : upd (upd f d x) e y = upd (upd f e y) d x := by
  funext i
  by_cases h1 : i = d
  · subst h1; rw [upd_ne _ _ h, upd_same, upd_same]
  · by_cases h2 : i = e
    · subst h2; rw [upd_same, upd_ne _ _ h1, upd_same]
    · rw [upd_ne _ _ h2, upd_ne _ _ h1, upd_ne _ _ h1, upd_ne _ _ h2]
theorem upd_self (f : Nat → Bool) (d : Nat) : upd f d (f d) = f := by
  funext i
  by_cases h : i = d
  · subst h; rw [upd_same]
  · rw [upd_ne _ _ h]
theorem low_upd {d : Nat} {f : Nat → Bool} (h : Low d f) (x : Bool) : Low (d + 1) (upd f d x) := by
  intro n hn
  rw [upd_ne _ _ (by omega)]; exact h n (by omega)
theorem low_drop {d : Nat} {f : Nat → Bool} (h : Low (d + 1) f) : Low d (upd f d false) := by
  intro n hn
  by_cases e : n = d
  · subst e; exact upd_same _ _ _
  · rw [upd_ne _ _ e]; exact h n (by omega)
theorem W_eq (b d : Nat) : W b d = 2 ^ (b * 2 ^ d) := rfl
theorem W_pos (b d : Nat) : 0 < W b d := Nat.pow_pos (by decide)
theorem W_zero (b : Nat) : W b 0 = 2 ^ b := by rw [W_eq]; simp
theorem W_succ (b d : Nat) : W b (d + 1) = W b d * W b d := by
  rw [W_eq, W_eq, ← Nat.pow_add, Nat.pow_succ, ← Nat.mul_add]; congr 2; omega
theorem W_wide (b m d : Nat) : W b (m + d) = W (b * 2 ^ m) d := by
  rw [W_eq, W_eq, Nat.pow_add, Nat.mul_assoc]

theorem pack_congr {b : Nat} : ∀ {d : Nat} {F G : (Nat → Bool) → Nat}, (∀ f, Low d f → F f = G f) → pack b d F = pack b d G
  | 0, _, _, h => h _ fun _ _ => rfl
  | d + 1, F, G, h => by
    simp only [pack]
    rw [pack_congr fun f hf => h _ (low_upd hf false), pack_congr fun f hf => h _ (low_upd hf true)]
theorem pack_add (b : Nat) : ∀ (d : Nat) (F G : (Nat → Bool) → Nat), pack b d (fun f => F f + G f) = pack b d F + pack b d G
  | 0, _, _ => rfl
  | d + 1, F, G => by
    simp only [pack, pack_add b d, Nat.mul_add]; omega
theorem pack_smul (b c : Nat) : ∀ (d : Nat) (F : (Nat → Bool) → Nat), pack b d (fun f => c * F f) = c * pack b d F
  | 0, _ => rfl
  | d + 1, F => by
    simp only [pack, pack_smul b c d, Nat.mul_add]
    rw [Nat.mul_left_comm]
theorem pack_zero (b : Nat) : ∀ d : Nat, pack b d (fun _ => 0) = 0
  | 0 => rfl
  | d + 1 => by simp only [pack, pack_zero b d]; rfl
theorem pack_lt (b : Nat) : ∀ (d : Nat) (F : (Nat → Bool) → Nat), (∀ f, F f < 2 ^ b) → pack b d F < W b d
  | 0, F, h => by rw [W_zero]; exact h _
  | d + 1, F, h => by
    have h1 := pack_lt b d (fun f => F (upd f d false)) fun f => h _
    have h2 := pack_lt b d (fun f => F (upd f d true)) fun f => h _
    simp only [pack]
    rw [W_succ]
    generalize pack b d (fun f => F (upd f d false)) = x at *
    generalize pack b d (fun f => F (upd f d true)) = y at *
    generalize W b d = w at *
    calc x + w * y < w + w * y := by omega
      _ = w * (y + 1) := by rw [Nat.mul_add, Nat.mul_one, Nat.add_comm]
      _ ≤ w * w := Nat.mul_le_mul_left _ h2

/-! ## Comparison of all digits -/
theorem split_mod {w x y : Nat} (h : x < w) : (x + w * y) % w = x := by
  rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h]
theorem split_div {w x y : Nat} (h : x < w) : (x + w * y) / w = y := by
  rw [Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt h, Nat.zero_add]
/-! ## Masks and exchange of two arguments -/
theorem land_split {k x y x' y' : Nat} (h : x < 2 ^ k) (h' : x' < 2 ^ k) : (x + 2 ^ k * y) &&& (x' + 2 ^ k * y') = (x &&& x') + 2 ^ k * (y &&& y') := by
  have h1 : (x &&& x') < 2 ^ k := Nat.lt_of_le_of_lt Nat.and_le_left h
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.add_comm x, Nat.add_comm x', Nat.add_comm (x &&& x'), Nat.testBit_and, Nat.testBit_two_pow_mul_add _ h, Nat.testBit_two_pow_mul_add _ h', Nat.testBit_two_pow_mul_add _ h1]
  by_cases hi : i < k <;> simp [hi]
theorem pack_land (b : Nat) : ∀ (d : Nat) (F G : (Nat → Bool) → Nat), (∀ f, F f < 2 ^ b) → (∀ f, G f < 2 ^ b) → Nat.land (pack b d F) (pack b d G) = pack b d fun f => Nat.land (F f) (G f)
  | 0, _, _, _, _ => rfl
  | d + 1, F, G, hF, hG => by
    simp only [pack]
    rw [← pack_land b d _ _ (fun f => hF _) (fun f => hG _), ← pack_land b d _ _ (fun f => hF _) (fun f => hG _)]
    exact land_split (pack_lt b d _ fun f => hF _) (pack_lt b d _ fun f => hG _)
/-- `c` for all arguments whose values at `p` and `q` are `x` and `y`, otherwise `0` -/
def mask (c b p q : Nat) (x y : Bool) : Nat → Nat
  | 0 => c
  | d + 1 =>
    bif Nat.beq d p then (bif x then Nat.mul (W b d) (mask c b p q x y d) else mask c b p q x y d)
    else bif Nat.beq d q then (bif y then Nat.mul (W b d) (mask c b p q x y d) else mask c b p q x y d)
    else Nat.add (mask c b p q x y d) (Nat.mul (W b d) (mask c b p q x y d))
def cond (p q : Nat) (x y : Bool) (d : Nat) (f : Nat → Bool) : Bool := (Nat.ble d p || f p == x) && (Nat.ble d q || f q == y)
theorem ble_true {m n : Nat} (h : m ≤ n) : Nat.ble m n = true := Nat.ble_eq_true_of_le h
theorem ble_false {m n : Nat} (h : n < m) : Nat.ble m n = false := by
  cases hb : Nat.ble m n
  · rfl
  · exact absurd (Nat.le_of_ble_eq_true hb) (by omega)
theorem cond_upd {p q : Nat} (hpq : p ≠ q) (x y : Bool) (d : Nat) (f : Nat → Bool) (z : Bool) :
    cond p q x y (d + 1) (upd f d z) = (cond p q x y d f && ((!(Nat.beq d p) || z == x) && (!(Nat.beq d q) || z == y))) := by
  unfold cond
  by_cases h1 : d = p
  · subst h1
    rw [ble_false (Nat.lt_succ_self d), ble_true (Nat.le_refl d), upd_same, Nat.beq_refl, beq_ne hpq, upd_ne _ _ (Ne.symm hpq)]
    rcases Nat.lt_or_ge q d with h2 | h2
    · rw [ble_false h2, ble_false (Nat.lt_succ_of_lt h2)]; cases (z == x) <;> cases (f q == y) <;> rfl
    · rw [ble_true h2, ble_true (show d + 1 ≤ q by omega)]; cases (z == x) <;> rfl
  · by_cases h2 : d = q
    · subst h2
      rw [ble_false (Nat.lt_succ_self d), ble_true (Nat.le_refl d), upd_same, Nat.beq_refl, beq_ne h1, upd_ne _ _ hpq]
      rcases Nat.lt_or_ge p d with h3 | h3
      · rw [ble_false h3, ble_false (Nat.lt_succ_of_lt h3)]; cases (z == y) <;> cases (f p == x) <;> rfl
      · rw [ble_true h3, ble_true (show d + 1 ≤ p by omega)]; cases (z == y) <;> rfl
    · rw [beq_ne h1, beq_ne h2, upd_ne _ _ (Ne.symm h1), upd_ne _ _ (Ne.symm h2)]
      have e1 : Nat.ble (d + 1) p = Nat.ble d p := by
        rcases Nat.lt_or_ge p d with h3 | h3
        · rw [ble_false h3, ble_false (Nat.lt_succ_of_lt h3)]
        · rw [ble_true h3, ble_true (show d + 1 ≤ p by omega)]
      have e2 : Nat.ble (d + 1) q = Nat.ble d q := by
        rcases Nat.lt_or_ge q d with h3 | h3
        · rw [ble_false h3, ble_false (Nat.lt_succ_of_lt h3)]
        · rw [ble_true h3, ble_true (show d + 1 ≤ q by omega)]
      rw [e1, e2]; simp
theorem mask_eq (c b : Nat) {p q : Nat} (hpq : p ≠ q) (x y : Bool) : ∀ d : Nat, mask c b p q x y d = pack b d fun f => bif cond p q x y d f then c else 0
  | 0 => by
    show c = bif cond p q x y 0 zero then c else 0
    unfold cond
    rw [ble_true (Nat.zero_le p), ble_true (Nat.zero_le q)]; rfl
  | d + 1 => by
    have ih := mask_eq c b hpq x y d
    simp only [pack, cond_upd hpq, mask]
    show (bif Nat.beq d p then (bif x then W b d * mask c b p q x y d else mask c b p q x y d)
      else bif Nat.beq d q then (bif y then W b d * mask c b p q x y d else mask c b p q x y d) else mask c b p q x y d + W b d * mask c b p q x y d) = _
    rw [ih]
    by_cases h1 : d = p
    · subst h1
      rw [Nat.beq_refl, beq_ne hpq]
      cases x <;> simp [pack_zero]
    · by_cases h2 : d = q
      · subst h2
        rw [Nat.beq_refl, beq_ne h1]
        cases y <;> simp [pack_zero]
      · rw [beq_ne h1, beq_ne h2]; simp
theorem land_full {b x : Nat} (h : x < 2 ^ b) : Nat.land x (2 ^ b - 1) = x := by
  show x &&& (2 ^ b - 1) = x
  rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt h]
theorem land_mask {b d : Nat} {p q : Nat} (hpq : p ≠ q) (hp : p < d) (hq : q < d) (x y : Bool) (F : (Nat → Bool) → Nat) (hF : ∀ f, F f < 2 ^ b) :
    Nat.land (pack b d F) (mask (2 ^ b - 1) b p q x y d) = pack b d fun f => bif f p == x && f q == y then F f else 0 := by
  have hb : 2 ^ b - 1 < 2 ^ b := Nat.sub_lt (Nat.pow_pos (by decide)) (by decide)
  rw [mask_eq _ b hpq, pack_land b d F _ hF fun f => by cases cond p q x y d f <;> simp <;> omega]
  apply pack_congr
  intro f _
  have : cond p q x y d f = (f p == x && f q == y) := by unfold cond; rw [ble_false hp, ble_false hq]; rfl
  rw [this]
  cases (f p == x && f q == y)
  · exact Nat.and_zero _
  · exact land_full (hF f)

/-- A function that vanishes unless the argument `p` is true is a multiple of `2 ^ (b * 2 ^ p)`. -/
theorem pack_bit (b : Nat) {p : Nat} : ∀ {d : Nat}, p < d → ∀ H : (Nat → Bool) → Nat, pack b d (fun f => bif f p then H f else 0) = W b p * pack b d (fun f => bif f p then 0 else H (upd f p true))
  | d + 1, hp, H => by
    simp only [pack]
    by_cases e : d = p
    · subst e
      simp only [upd_same, upd_upd, Bool.cond_false, Bool.cond_true, pack_zero]; simp
    · have hp' : p < d := by omega
      have e' : p ≠ d := Ne.symm e
      have h1 := pack_bit b hp' fun f => H (upd f d false)
      have h2 := pack_bit b hp' fun f => H (upd f d true)
      simp only [upd_ne _ _ e']
      rw [h1, h2, Nat.mul_add, Nat.mul_left_comm]
      congr 2
      · apply pack_congr; intro f _; rw [upd_comm f _ _ e']
      · congr 1; apply pack_congr; intro f _; rw [upd_comm f _ _ e']

/-- exchange of the arguments `p` and `q` -/
def swp (p q : Nat) (f : Nat → Bool) : Nat → Bool := fun i => bif Nat.beq i p then f q else bif Nat.beq i q then f p else f i
/-- The digits with `p` true and `q` false are compared with their partners by exclusive or. This needs only six large numbers. -/
def swapN (b d p q T : Nat) : Nat :=
  let s := Nat.mul b (Nat.sub (Nat.pow 2 q) (Nat.pow 2 p))
  let t := Nat.land (Nat.xor T (Nat.shiftRight T s)) (mask (Nat.sub (Nat.pow 2 b) 1) b p q true false d)
  Nat.xor (Nat.xor T t) (Nat.shiftLeft t s)
theorem swp_self {p q : Nat} (f : Nat → Bool) (h : f p = f q) : swp p q f = f := by
  funext i
  by_cases h1 : i = p
  · subst h1; show (bif Nat.beq i i then f q else _) = _; rw [Nat.beq_refl]; exact h.symm
  · by_cases h2 : i = q
    · subst h2; show (bif Nat.beq i p then f i else bif Nat.beq i i then f p else f i) = _
      rw [beq_ne h1, Nat.beq_refl]; exact h
    · show (bif Nat.beq i p then f q else bif Nat.beq i q then f p else f i) = _
      rw [beq_ne h1, beq_ne h2]; rfl
theorem swp_true1 {p q : Nat} (hpq : p ≠ q) (f : Nat → Bool) (hp : f p = false) (hq : f q = false) : swp p q (upd f q true) = upd f p true := by
  funext i
  by_cases h1 : i = p
  · subst h1; show (bif Nat.beq i i then upd f q true q else _) = _; rw [Nat.beq_refl, upd_same, upd_same]; rfl
  · by_cases h2 : i = q
    · subst h2; show (bif Nat.beq i p then _ else bif Nat.beq i i then upd f i true p else _) = _
      rw [beq_ne h1, Nat.beq_refl, upd_ne _ _ hpq, upd_ne _ _ h1, hp, hq]; rfl
    · show (bif Nat.beq i p then _ else bif Nat.beq i q then _ else upd f q true i) = _
      rw [beq_ne h1, beq_ne h2, upd_ne _ _ h2, upd_ne _ _ h1]; rfl
theorem xor_split {k x y x' y' : Nat} (h : x < 2 ^ k) (h' : x' < 2 ^ k) : (x + 2 ^ k * y) ^^^ (x' + 2 ^ k * y') = (x ^^^ x') + 2 ^ k * (y ^^^ y') := by
  have h1 : (x ^^^ x') < 2 ^ k := Nat.xor_lt_two_pow h h'
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.add_comm x, Nat.add_comm x', Nat.add_comm (x ^^^ x'), Nat.testBit_xor, Nat.testBit_two_pow_mul_add _ h, Nat.testBit_two_pow_mul_add _ h', Nat.testBit_two_pow_mul_add _ h1]
  by_cases hi : i < k <;> simp [hi]
theorem pack_xor (b : Nat) : ∀ (d : Nat) (F G : (Nat → Bool) → Nat), (∀ f, F f < 2 ^ b) → (∀ f, G f < 2 ^ b) → Nat.xor (pack b d F) (pack b d G) = pack b d fun f => Nat.xor (F f) (G f)
  | 0, _, _, _, _ => rfl
  | d + 1, F, G, hF, hG => by
    simp only [pack]
    rw [← pack_xor b d _ _ (fun f => hF _) (fun f => hG _), ← pack_xor b d _ _ (fun f => hF _) (fun f => hG _)]
    exact xor_split (pack_lt b d _ fun f => hF _) (pack_lt b d _ fun f => hG _)
theorem swp_swp {p q : Nat} (hpq : p ≠ q) (f : Nat → Bool) : swp p q (swp p q f) = f := by
  funext i
  by_cases h1 : i = p
  · subst h1
    show (bif Nat.beq i i then swp i q f q else _) = _
    rw [Nat.beq_refl]
    show (bif Nat.beq q i then f q else bif Nat.beq q q then f i else f q) = _
    rw [beq_ne (Ne.symm hpq), Nat.beq_refl]; rfl
  · by_cases h2 : i = q
    · subst h2
      show (bif Nat.beq i p then _ else bif Nat.beq i i then swp p i f p else _) = _
      rw [beq_ne h1, Nat.beq_refl]
      show (bif Nat.beq p p then f i else _) = _
      rw [Nat.beq_refl]; rfl
    · show (bif Nat.beq i p then _ else bif Nat.beq i q then _ else (bif Nat.beq i p then _ else bif Nat.beq i q then _ else f i)) = _
      rw [beq_ne h1, beq_ne h2]; rfl
/-- the digits with `p` false and `q` true are the partners of the digits with `p` true and `q` false -/
theorem pack_move (b : Nat) {d p q : Nat} (hpq : p < q) (hq : q < d) (F : (Nat → Bool) → Nat) :
    pack b d (fun f => bif f p == false && f q == true then F (swp p q f) else 0) = 2 ^ (b * (2 ^ q - 2 ^ p)) * pack b d (fun f => bif f p == true && f q == false then F f else 0) := by
  have hp : p < d := Nat.lt_trans hpq hq
  have hne : p ≠ q := Nat.ne_of_lt hpq
  have hle : 2 ^ p ≤ 2 ^ q := Nat.pow_le_pow_right (by decide) (Nat.le_of_lt hpq)
  have hs : W b q = 2 ^ (b * (2 ^ q - 2 ^ p)) * W b p := by
    rw [W_eq, W_eq, ← Nat.pow_add, ← Nat.mul_add]; congr 2; omega
  let Z1 := pack b d fun f => bif f p || f q then 0 else F (upd f p true)
  have a1 : pack b d (fun f => bif f p == true && f q == false then F f else 0) = W b p * Z1 := by
    have h := pack_bit b hp fun f => bif f q then 0 else F f
    rw [show pack b d (fun f => bif f p == true && f q == false then F f else 0) = pack b d (fun f => bif f p then (bif f q then 0 else F f) else 0) from
      pack_congr fun f _ => by cases f p <;> cases f q <;> rfl, h]
    congr 1; apply pack_congr; intro f _
    rw [upd_ne _ _ (Ne.symm hne)]; cases f p <;> cases f q <;> rfl
  have a2 : pack b d (fun f => bif f p == false && f q == true then F (swp p q f) else 0) = W b q * Z1 := by
    have h := pack_bit b hq fun f => bif f p then 0 else F (swp p q f)
    rw [show pack b d (fun f => bif f p == false && f q == true then F (swp p q f) else 0) = pack b d (fun f => bif f q then (bif f p then 0 else F (swp p q f)) else 0) from
      pack_congr fun f _ => by cases f p <;> cases f q <;> rfl, h]
    congr 1; apply pack_congr; intro f _
    rw [upd_ne _ _ hne]
    cases h1 : f p <;> cases h2 : f q
    · rw [swp_true1 hne f h1 h2]; rfl
    · rfl
    · rfl
    · rfl
  rw [a1, a2, hs, Nat.mul_assoc]
theorem pack_swap (b : Nat) {d p q : Nat} (hpq : p < q) (hq : q < d) (F : (Nat → Bool) → Nat) (hF : ∀ f, F f < 2 ^ b) : pack b d (fun f => F (swp p q f)) = swapN b d p q (pack b d F) := by
  have hp : p < d := Nat.lt_trans hpq hq
  have hne : p ≠ q := Nat.ne_of_lt hpq
  have hb : 0 < 2 ^ b := Nat.pow_pos (by decide)
  have hlt : ∀ x y : Nat, x < 2 ^ b → y < 2 ^ b → Nat.xor x y < 2 ^ b := fun x y h1 h2 => Nat.xor_lt_two_pow h1 h2
  have hX : ∀ f, Nat.xor (F f) (F (swp p q f)) < 2 ^ b := fun f => hlt _ _ (hF _) (hF _)
  -- the comparison `t`
  have t1 : Nat.land (Nat.xor (pack b d F) (Nat.shiftRight (pack b d F) (b * (2 ^ q - 2 ^ p)))) (mask (2 ^ b - 1) b p q true false d) =
      pack b d (fun f => bif f p == true && f q == false then Nat.xor (F f) (F (swp p q f)) else 0) := by
    have m1 : mask (2 ^ b - 1) b p q false true d = 2 ^ (b * (2 ^ q - 2 ^ p)) * mask (2 ^ b - 1) b p q true false d := by
      have h := pack_move b hpq hq fun _ => 2 ^ b - 1
      rw [mask_eq _ b hne, mask_eq _ b hne]
      have e : ∀ x y, pack b d (fun f => bif cond p q x y d f then 2 ^ b - 1 else 0) = pack b d (fun f => bif f p == x && f q == y then 2 ^ b - 1 else 0) := by
        intro x y
        apply pack_congr
        intro f _
        unfold cond; rw [ble_false hp, ble_false hq]; rfl
      rw [e, e]; exact h
    have c1 := land_mask hne hp hq true false F hF
    have c2 := land_mask hne hp hq false true F hF
    have c3 : pack b d (fun f => bif f p == false && f q == true then F f else 0) = 2 ^ (b * (2 ^ q - 2 ^ p)) * pack b d (fun f => bif f p == true && f q == false then F (swp p q f) else 0) := by
      rw [← pack_move b hpq hq fun f => F (swp p q f)]
      apply pack_congr
      intro f _
      rw [swp_swp hne]
    have c4 : Nat.land (Nat.shiftRight (pack b d F) (b * (2 ^ q - 2 ^ p))) (mask (2 ^ b - 1) b p q true false d) = pack b d (fun f => bif f p == true && f q == false then F (swp p q f) else 0) := by
      have h0 : 0 < 2 ^ (b * (2 ^ q - 2 ^ p)) := Nat.pow_pos (by decide)
      apply Nat.eq_of_mul_eq_mul_left h0
      rw [← c3, ← c2, m1]
      generalize pack b d F = T
      generalize mask (2 ^ b - 1) b p q true false d = M
      generalize b * (2 ^ q - 2 ^ p) = s
      show 2 ^ s * ((T >>> s) &&& M) = T &&& (2 ^ s * M)
      apply Nat.eq_of_testBit_eq
      intro i
      rw [Nat.testBit_and, Nat.testBit_two_pow_mul, Nat.testBit_two_pow_mul, Nat.testBit_and, Nat.testBit_shiftRight]
      by_cases hi : s ≤ i
      · rw [show s + (i - s) = i by omega]; cases T.testBit i <;> simp [hi]
      · simp [hi]
    have c5 : ∀ x y z : Nat, Nat.land (Nat.xor x y) z = Nat.xor (Nat.land x z) (Nat.land y z) := by
      intro x y z
      show (x ^^^ y) &&& z = (x &&& z) ^^^ (y &&& z)
      apply Nat.eq_of_testBit_eq
      intro i
      rw [Nat.testBit_and, Nat.testBit_xor, Nat.testBit_xor, Nat.testBit_and, Nat.testBit_and]
      cases x.testBit i <;> cases y.testBit i <;> cases z.testBit i <;> rfl
    rw [c5, c1, c4, pack_xor b d _ _ (fun f => by cases (f p == true && f q == false) <;> simp [hF, hb]) (fun f => by cases (f p == true && f q == false) <;> simp [hF, hb])]
    apply pack_congr
    intro f _
    cases (f p == true && f q == false)
    · exact Nat.xor_self 0
    · rfl
  have t2 : Nat.shiftLeft (pack b d (fun f => bif f p == true && f q == false then Nat.xor (F f) (F (swp p q f)) else 0)) (b * (2 ^ q - 2 ^ p)) =
      pack b d (fun f => bif f p == false && f q == true then Nat.xor (F f) (F (swp p q f)) else 0) := by
    show pack b d (fun f => bif f p == true && f q == false then Nat.xor (F f) (F (swp p q f)) else 0) <<< (b * (2 ^ q - 2 ^ p)) = _
    rw [Nat.shiftLeft_eq, Nat.mul_comm, ← pack_move b hpq hq fun f => Nat.xor (F f) (F (swp p q f))]
    apply pack_congr
    intro f _
    rw [swp_swp hne, show Nat.xor (F (swp p q f)) (F f) = Nat.xor (F f) (F (swp p q f)) from Nat.xor_comm _ _]
  show _ = Nat.xor (Nat.xor (pack b d F) (Nat.land (Nat.xor (pack b d F) (Nat.shiftRight (pack b d F) (b * (2 ^ q - 2 ^ p)))) (mask (2 ^ b - 1) b p q true false d)))
    (Nat.shiftLeft (Nat.land (Nat.xor (pack b d F) (Nat.shiftRight (pack b d F) (b * (2 ^ q - 2 ^ p)))) (mask (2 ^ b - 1) b p q true false d)) (b * (2 ^ q - 2 ^ p)))
  have b0 : ∀ (c : Bool) (f : Nat → Bool), (bif c then Nat.xor (F f) (F (swp p q f)) else 0) < 2 ^ b := by
    intro c f; cases c
    · exact hb
    · exact hX f
  rw [t1, t2, pack_xor b d F _ hF fun f => b0 _ f, pack_xor b d _ _ (fun f => hlt _ _ (hF f) (b0 _ f)) fun f => b0 _ f]
  apply pack_congr
  intro f _
  have x1 : ∀ x y : Nat, Nat.xor (Nat.xor (Nat.xor x (Nat.xor x y)) 0) 0 = y := by
    intro x y
    show (x ^^^ (x ^^^ y)) ^^^ 0 ^^^ 0 = y
    rw [Nat.xor_zero, Nat.xor_zero, ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]
  cases h1 : f p <;> cases h2 : f q
  · rw [swp_self f (h1.trans h2.symm)]
    show F f = (F f ^^^ 0) ^^^ 0
    rw [Nat.xor_zero, Nat.xor_zero]
  · show F (swp p q f) = (F f ^^^ 0) ^^^ (F f ^^^ F (swp p q f))
    rw [Nat.xor_zero, ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]
  · show F (swp p q f) = (F f ^^^ (F f ^^^ F (swp p q f))) ^^^ 0
    rw [Nat.xor_zero, ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]
  · rw [swp_self f (h1.trans h2.symm)]
    show F f = (F f ^^^ 0) ^^^ 0
    rw [Nat.xor_zero, Nat.xor_zero]

/-- several exchanges one after the other -/
def perm (b d : Nat) : List (Nat × Nat) → Nat → Nat
  | [], T => T
  | s :: L, T => swapN b d s.1 s.2 (perm b d L T)
def comp : List (Nat × Nat) → (Nat → Bool) → Nat → Bool
  | [], f => f
  | s :: L, f => comp L (swp s.1 s.2 f)
def good (d : Nat) (L : List (Nat × Nat)) : Bool := L.all fun s => Nat.blt s.1 s.2 && Nat.blt s.2 d
theorem lt_of_blt {m n : Nat} (h : Nat.blt m n = true) : m < n := Nat.le_of_ble_eq_true h
theorem pack_perm (b d : Nat) (F : (Nat → Bool) → Nat) (hF : ∀ f, F f < 2 ^ b) : ∀ L : List (Nat × Nat), good d L = true → pack b d (fun f => F (comp L f)) = perm b d L (pack b d F)
  | [], _ => rfl
  | s :: L, h => by
    have h' : (Nat.blt s.1 s.2 && Nat.blt s.2 d && good d L) = true := h
    rw [Bool.and_eq_true, Bool.and_eq_true] at h'
    show pack b d (fun f => (fun g => F (comp L g)) (swp s.1 s.2 f)) = swapN b d s.1 s.2 (perm b d L (pack b d F))
    rw [pack_swap b (lt_of_blt h'.1.1) (lt_of_blt h'.1.2) _ fun f => hF _, pack_perm b d F hF L h'.2]
/-- packed form of the value at `p` -/
def bitN (b p : Nat) : Nat → Nat
  | 0 => 1
  | d + 1 => bif Nat.beq d p then Nat.mul (W b d) (bitN b p d) else Nat.add (bitN b p d) (Nat.mul (W b d) (bitN b p d))
theorem bitN_eq (b p : Nat) : ∀ d : Nat, bitN b p d = pack b d fun f => bif Nat.ble d p || f p then 1 else 0
  | 0 => by
    show 1 = bif Nat.ble 0 p || zero p then 1 else 0
    rw [ble_true (Nat.zero_le p)]; rfl
  | d + 1 => by
    have ih := bitN_eq b p d
    show (bif Nat.beq d p then W b d * bitN b p d else bitN b p d + W b d * bitN b p d) =
      pack b d (fun f => bif Nat.ble (d + 1) p || upd f d false p then 1 else 0) + W b d * pack b d (fun f => bif Nat.ble (d + 1) p || upd f d true p then 1 else 0)
    by_cases h : d = p
    · subst h
      rw [ih, Nat.beq_refl, ble_true (Nat.le_refl d), ble_false (Nat.lt_succ_self d)]
      simp only [upd_same, Bool.false_or, Bool.true_or, Bool.cond_true, Bool.cond_false, pack_zero, Nat.zero_add]
    · have e : Nat.ble (d + 1) p = Nat.ble d p := by
        rcases Nat.lt_or_ge p d with h3 | h3
        · rw [ble_false h3, ble_false (Nat.lt_succ_of_lt h3)]
        · rw [ble_true h3, ble_true (show d + 1 ≤ p by omega)]
      rw [ih, beq_ne h, e]
      simp only [upd_ne _ _ (Ne.symm h), Bool.cond_false]

/-- sum of natural numbers over a list -/
def nsum {ι : Type} (F : ι → Nat) : List ι → Nat
  | [] => 0
  | a :: L => Nat.add (F a) (nsum F L)
theorem pack_nsum {ι : Type} (b d : Nat) (F : ι → (Nat → Bool) → Nat) : ∀ L : List ι, pack b d (fun f => nsum (fun r => F r f) L) = nsum (fun r => pack b d (F r)) L
  | [] => pack_zero b d
  | r :: L => by
    show pack b d (fun f => F r f + nsum (fun r => F r f) L) = pack b d (F r) + nsum (fun r => pack b d (F r)) L
    rw [pack_add b d (F r) fun f => nsum (fun r => F r f) L, pack_nsum b d F L]
theorem nsum_congr {ι : Type} {F G : ι → Nat} : ∀ {L : List ι}, (∀ a, a ∈ L → F a = G a) → nsum F L = nsum G L
  | [], _ => rfl
  | a :: L, h => by
    show F a + nsum F L = G a + nsum G L
    rw [h a (by simp), nsum_congr fun b hb => h b (by simp [hb])]
theorem nsum_le {ι : Type} {F G : ι → Nat} : ∀ {L : List ι}, (∀ a, a ∈ L → F a ≤ G a) → nsum F L ≤ nsum G L
  | [], _ => Nat.le_refl _
  | a :: L, h => Nat.add_le_add (h a (by simp)) (nsum_le fun b hb => h b (by simp [hb]))
theorem nsum_const {ι : Type} (c : Nat) : ∀ L : List ι, nsum (fun _ => c) L = L.length * c
  | [] => by simp [nsum]
  | a :: L => by
    show c + nsum (fun _ => c) L = _
    rw [nsum_const c L, List.length_cons, Nat.succ_mul, Nat.add_comm]
end BookCrossing.OnePage
