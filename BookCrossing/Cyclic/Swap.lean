import BookCrossing.Cyclic.Digits
import BookCrossing.Check.Slack
/-! Packed numbers over all partitions: bitwise "and" with a mask, differences, and the exchange of two parts in all partitions at once. -/
namespace BookCrossing.Cyclic
open BookCrossing BookCrossing.Check
open BookCrossing.Num (W W_pos upd pack pack_lt pack_add pack_smul pack_const pack_congr ones ones_lt join join_eq Local local_upd split_mod split_div)

/-! ### Bitwise operations -/
theorem land_join {w a b a' b' : Nat} (k : Nat) (hw : w = 2 ^ k) (ha : a < w) (ha' : a' < w) :
    (a + w * b) &&& (a' + w * b') = (a &&& a') + w * (b &&& b') := by
  have m1 : (a + w * b) % w = a := split_mod ha
  have m2 : (a' + w * b') % w = a' := split_mod ha'
  have d1 : (a + w * b) / w = b := split_div ha
  have d2 : (a' + w * b') / w = b' := split_div ha'
  have e1 : ((a + w * b) &&& (a' + w * b')) % w = a &&& a' := by rw [hw, Nat.and_mod_two_pow, ← hw, m1, m2]
  have e2 : ((a + w * b) &&& (a' + w * b')) / w = b &&& b' := by rw [hw, Nat.and_div_two_pow, ← hw, d1, d2]
  have := Nat.mod_add_div ((a + w * b) &&& (a' + w * b')) w
  rw [e1, e2] at this; exact this.symm
theorem pack_and (b : Nat) : ∀ (d : Nat) (F G : (Nat → Nat) → Nat), (∀ f, F f < 2 ^ b) → (∀ f, G f < 2 ^ b) →
    pack b d F &&& pack b d G = pack b d fun f => F f &&& G f
  | 0, _, _, _, _ => rfl
  | d + 1, F, G, hF, hG => by
    simp only [pack]
    rw [land_join (w := W b d) (b * 3 ^ d) rfl (pack_lt b d _ fun f => hF _) (pack_lt b d _ fun f => hG _),
      land_join (w := W b d) (b * 3 ^ d) rfl (pack_lt b d _ fun f => hF _) (pack_lt b d _ fun f => hG _),
      pack_and b d _ _ (fun f => hF _) (fun f => hG _), pack_and b d _ _ (fun f => hF _) (fun f => hG _), pack_and b d _ _ (fun f => hF _) (fun f => hG _)]
theorem pack_sub (b d : Nat) (F G : (Nat → Nat) → Nat) (h : ∀ f, G f ≤ F f) : pack b d F - pack b d G = pack b d fun f => F f - G f := by
  have e : pack b d F = (pack b d fun f => F f - G f) + pack b d G := by
    rw [← pack_add]; apply pack_congr; intro f; have := h f; omega
  rw [e, Nat.add_sub_cancel]
/-- only partitions into the parts 0, 1, 2 matter -/
theorem pack_congr3 {b : Nat} : ∀ {d : Nat} {F G : (Nat → Nat) → Nat}, (∀ f : Nat → Nat, (∀ i, f i < 3) → F f = G f) → pack b d F = pack b d G
  | 0, _, _, h => h _ fun _ => by decide
  | d + 1, F, G, h => by
    have key : ∀ x, x < 3 → pack b d (fun f => F (upd f d x)) = pack b d fun f => G (upd f d x) := fun x hx => pack_congr3 fun f hf => h _ fun i => by
      unfold upd; split
      · exact hx
      · exact hf i
    simp only [pack]; rw [key 0 (by decide), key 1 (by decide), key 2 (by decide)]
theorem and_low {x v : Nat} (h : x < 2 ^ v) : x &&& (2 ^ v - 1) = x := by rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt h]

/-! ### Updates -/
theorem upd_comm (f : Nat → Nat) {i j : Nat} (h : i ≠ j) (x y : Nat) : upd (upd f i x) j y = upd (upd f j y) i x := by
  funext k; unfold upd
  by_cases a : k = i
  · subst a; simp [h]
  · by_cases b : k = j
    · subst b; simp [a]
    · simp [a, b]
theorem upd_upd (f : Nat → Nat) (i x y : Nat) : upd (upd f i x) i y = upd f i y := by
  funext k; unfold upd; split <;> rfl
theorem upd_self (f : Nat → Nat) (i : Nat) : upd f i (f i) = f := by
  funext k; unfold upd; split
  · next h => rw [h]
  · rfl
theorem upd_at (f : Nat → Nat) (i x : Nat) : upd f i x i = x := by simp [upd]
theorem upd_ne (f : Nat → Nat) {i j : Nat} (h : j ≠ i) (x : Nat) : upd f i x j = f j := by simp [upd, h]

/-! ### Masks -/
/-- the digit of `f` is `c` if `f i = q`, and 0 otherwise -/
def sel (i q : Nat) (F : (Nat → Nat) → Nat) (f : Nat → Nat) : Nat := bif Nat.beq (f i) q then F f else 0
noncomputable def msk (b i q c : Nat) (d : Nat) : Nat :=
  Nat.rec (motive := fun _ => Nat) 0 (fun k ih => bif Nat.beq k i then Nat.mul (Nat.pow 2 (Nat.mul q (Nat.mul b (Nat.pow 3 k)))) (Nat.mul c (ones b k)) else join b k ih ih ih) d
theorem sel_le {i q : Nat} {F : (Nat → Nat) → Nat} {B : Nat} (h : ∀ f, F f < B) (hB : 0 < B) (f : Nat → Nat) : sel i q F f < B := by
  unfold sel; cases Nat.beq (f i) q
  · exact hB
  · exact h f
theorem msk_eq (b c : Nat) {i q : Nat} (hq : q < 3) : ∀ d, i < d → msk b i q c d = pack b d (sel i q fun _ => c)
  | 0, h => absurd h (Nat.not_lt_zero _)
  | d + 1, h => by
    show (bif Nat.beq d i then 2 ^ (q * (b * 3 ^ d)) * (c * ones b d) else join b d (msk b i q c d) (msk b i q c d) (msk b i q c d)) = _
    by_cases e : d = i
    · subst e
      rw [Nat.beq_refl d]
      have h0 : ∀ x, pack b d (fun f => sel d q (fun _ => c) (upd f d x)) = bif Nat.beq x q then c * ones b d else 0 := by
        intro x
        have : (fun f => sel d q (fun _ => c) (upd f d x)) = fun _ => bif Nat.beq x q then c else 0 := by funext f; unfold sel; rw [upd_at]
        rw [this, pack_const]; cases Nat.beq x q
        · exact Nat.zero_mul _
        · rfl
      simp only [pack]; rw [h0, h0, h0]
      have hW : W b d = 2 ^ (b * 3 ^ d) := rfl
      match q, hq with
      | 0, _ => simp [Nat.beq]
      | 1, _ => simp [Nat.beq, hW]
      | 2, _ =>
        have : 2 ^ (2 * (b * 3 ^ d)) = 2 ^ (b * 3 ^ d) * 2 ^ (b * 3 ^ d) := by rw [← Nat.pow_add]; congr 1; omega
        simp [Nat.beq, hW, this, Nat.mul_assoc]
    · have hb : Nat.beq d i = false := by rw [← beq_nat]; simp [e]
      rw [hb]
      have h0 : ∀ x, pack b d (fun f => sel i q (fun _ => c) (upd f d x)) = msk b i q c d := by
        intro x
        rw [msk_eq b c hq d (by omega)]
        apply pack_congr; intro f; unfold sel; rw [upd_ne f (by omega)]
      simp only [pack]; rw [h0, h0, h0, ← join_eq]; rfl

/-! ### Moving all digits with `f i = q` to `f i = 0` -/
theorem pack_shift (b : Nat) {i q : Nat} (hq : 0 < q) (hq3 : q < 3) : ∀ (d : Nat), i < d → ∀ G : (Nat → Nat) → Nat,
    pack b d (sel i q fun f => G (upd f i 0)) = 2 ^ (q * (b * 3 ^ i)) * pack b d (sel i 0 fun f => G (upd f i 0))
  | 0, h, _ => absurd h (Nat.not_lt_zero _)
  | d + 1, h, G => by
    by_cases e : i = d
    · subst e
      have h0 : ∀ p x, pack b i (fun f => sel i p (fun f => G (upd f i 0)) (upd f i x)) = bif Nat.beq x p then pack b i (fun f => G (upd f i 0)) else 0 := by
        intro p x
        have : (fun f => sel i p (fun f => G (upd f i 0)) (upd f i x)) = fun f => bif Nat.beq x p then G (upd f i 0) else 0 := by
          funext f; show (bif Nat.beq (upd f i x i) p then G (upd (upd f i x) i 0) else 0) = _; rw [upd_at, upd_upd]
        rw [this]; cases Nat.beq x p
        · show pack b i (fun _ => 0) = 0
          rw [pack_const, Nat.zero_mul]
        · rfl
      simp only [pack]; rw [h0, h0, h0, h0, h0, h0]
      have hW : W b i = 2 ^ (b * 3 ^ i) := rfl
      match q, hq, hq3 with
      | 1, _, _ => simp [Nat.beq, hW]
      | 2, _, _ =>
        have : 2 ^ (2 * (b * 3 ^ i)) = 2 ^ (b * 3 ^ i) * 2 ^ (b * 3 ^ i) := by rw [← Nat.pow_add]; congr 1; omega
        simp [Nat.beq, hW, this, Nat.mul_assoc]
    · have h0 : ∀ p x, pack b d (fun f => sel i p (fun f => G (upd f i 0)) (upd f d x)) = pack b d (sel i p fun f => (fun g => G (upd g d x)) (upd f i 0)) := by
        intro p x
        apply pack_congr; intro f
        show (bif Nat.beq (upd f d x i) p then G (upd (upd f d x) i 0) else 0) = bif Nat.beq (f i) p then G (upd (upd f i 0) d x) else 0
        rw [upd_ne f e, upd_comm f (Ne.symm e)]
      have hd : i < d := by omega
      simp only [pack]; rw [h0, h0, h0, h0, h0, h0, pack_shift b hq hq3 d hd fun g => G (upd g d 0), pack_shift b hq hq3 d hd fun g => G (upd g d 1), pack_shift b hq hq3 d hd fun g => G (upd g d 2)]
      generalize W b d = w
      generalize 2 ^ (q * (b * 3 ^ i)) = s
      grind

/-! ### Exchange of the parts 0 and `q` -/
def tr (q x : Nat) : Nat := bif Nat.beq x 0 then q else bif Nat.beq x q then 0 else x
/-- exchange at the element `i` -/
noncomputable def swpAt (b d q i X : Nat) : Nat :=
  Nat.sub (Nat.add X (Nat.add (Nat.shiftLeft (Nat.land X (msk b i 0 (Nat.sub (Nat.pow 2 b) 1) d)) (Nat.mul q (Nat.mul b (Nat.pow 3 i))))
    (Nat.shiftRight (Nat.land X (msk b i q (Nat.sub (Nat.pow 2 b) 1) d)) (Nat.mul q (Nat.mul b (Nat.pow 3 i))))))
    (Nat.add (Nat.land X (msk b i 0 (Nat.sub (Nat.pow 2 b) 1) d)) (Nat.land X (msk b i q (Nat.sub (Nat.pow 2 b) 1) d)))
theorem land_msk (b : Nat) {d i q : Nat} (hq : q < 3) (hi : i < d) (F : (Nat → Nat) → Nat) (hF : ∀ f, F f < 2 ^ b) :
    pack b d F &&& msk b i q (2 ^ b - 1) d = pack b d (sel i q F) := by
  have hp : 0 < 2 ^ b := Nat.pow_pos (by decide)
  rw [msk_eq b _ hq d hi, pack_and b d _ _ hF (sel_le (fun _ => by omega) hp)]
  apply pack_congr; intro f; unfold sel
  cases Nat.beq (f i) q
  · exact Nat.and_zero _
  · exact and_low (hF f)
theorem swpAt_eq (b : Nat) {d i q : Nat} (hq : 0 < q) (hq3 : q < 3) (hi : i < d) (F : (Nat → Nat) → Nat) (hF : ∀ f, F f < 2 ^ b) :
    swpAt b d q i (pack b d F) = pack b d fun f => F (upd f i (tr q (f i))) := by
  have e0 : pack b d F &&& msk b i 0 (2 ^ b - 1) d = pack b d (sel i 0 F) := land_msk b (by decide) hi F hF
  have e1 : pack b d F &&& msk b i q (2 ^ b - 1) d = pack b d (sel i q F) := land_msk b hq3 hi F hF
  -- the two moved parts
  have m0 : 2 ^ (q * (b * 3 ^ i)) * pack b d (sel i 0 F) = pack b d (sel i q fun f => F (upd f i 0)) := by
    rw [pack_shift b hq hq3 d hi F]; congr 1
    apply pack_congr; intro f; unfold sel
    cases h : Nat.beq (f i) 0
    · rfl
    · have := Nat.eq_of_beq_eq_true h
      show F f = F (upd f i 0)
      rw [← this, upd_self]
  have m1 : pack b d (sel i q F) = 2 ^ (q * (b * 3 ^ i)) * pack b d (sel i 0 fun f => F (upd f i q)) := by
    have h1 := pack_shift b hq hq3 d hi fun g => F (upd g i q)
    simp only [upd_upd] at h1
    rw [← h1]
    apply pack_congr; intro f; unfold sel
    cases h : Nat.beq (f i) q
    · rfl
    · have := Nat.eq_of_beq_eq_true h
      show F f = F (upd f i q)
      rw [← this, upd_self]
  show (pack b d F + ((pack b d F &&& msk b i 0 (2 ^ b - 1) d) <<< (q * (b * 3 ^ i)) + (pack b d F &&& msk b i q (2 ^ b - 1) d) >>> (q * (b * 3 ^ i))))
    - ((pack b d F &&& msk b i 0 (2 ^ b - 1) d) + (pack b d F &&& msk b i q (2 ^ b - 1) d)) = _
  rw [e0, e1, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow, Nat.mul_comm (pack b d (sel i 0 F)), m0]
  have m2 : pack b d (sel i q F) / 2 ^ (q * (b * 3 ^ i)) = pack b d (sel i 0 fun f => F (upd f i q)) := by
    rw [m1]; exact Nat.mul_div_cancel_left _ (Nat.pow_pos (by decide))
  rw [m2, ← pack_add, ← pack_add, ← pack_add]
  have key : ∀ f, F f + (sel i q (fun f => F (upd f i 0)) f + sel i 0 (fun f => F (upd f i q)) f) = F (upd f i (tr q (f i))) + (sel i 0 F f + sel i q F f) := by
    intro f
    unfold sel tr
    cases h : Nat.beq (f i) 0
    · cases h' : Nat.beq (f i) q
      · simp only [Bool.cond_false]; rw [upd_self]
      · simp only [Bool.cond_true, Bool.cond_false]; omega
    · have h0 := Nat.eq_of_beq_eq_true h
      have h' : Nat.beq (f i) q = false := by rw [h0, ← beq_nat]; simp; omega
      rw [h']; simp only [Bool.cond_true, Bool.cond_false]; omega
  rw [pack_congr key, pack_add b d (fun f => F (upd f i (tr q (f i)))), Nat.add_sub_cancel]
/-- exchange at all elements below `d` -/
noncomputable def swp (b d q X : Nat) : Nat := Nat.rec (motive := fun _ => Nat) X (fun i ih => swpAt b d q i ih) d
theorem swp_eq (b : Nat) {d q : Nat} (hq : 0 < q) (hq3 : q < 3) (F : (Nat → Nat) → Nat) (hl : Local d F) (hF : ∀ f, F f < 2 ^ b) :
    swp b d q (pack b d F) = pack b d fun f => F fun i => tr q (f i) := by
  have key : ∀ k, k ≤ d → Nat.rec (motive := fun _ => Nat) (pack b d F) (fun i ih => swpAt b d q i ih) k = pack b d fun f => F fun i => if i < k then tr q (f i) else f i := by
    intro k
    induction k with
    | zero => intro _; apply pack_congr; intro f; congr 1
    | succ k ih =>
      intro hk
      show swpAt b d q k (Nat.rec (motive := fun _ => Nat) (pack b d F) (fun i ih => swpAt b d q i ih) k) = _
      rw [ih (by omega), swpAt_eq b hq hq3 (by omega) _ fun f => hF _]
      apply pack_congr; intro f; congr 1; funext i
      unfold upd
      by_cases h : i = k
      · subst h; simp
      · by_cases h' : i < k
        · simp [h, h', Nat.lt_succ_of_lt h']
        · simp [h, h', show ¬ i < k + 1 by omega]
  show Nat.rec (motive := fun _ => Nat) (pack b d F) (fun i ih => swpAt b d q i ih) d = _
  rw [key d (Nat.le_refl d)]
  apply pack_congr; intro f
  apply hl; intro i hi; rw [ite_eq_left hi]
end BookCrossing.Cyclic
