import BookCrossing.Weighted.Lower
/-! Packed tables over the partitions into three parts: entries and masks. -/
namespace BookCrossing.Weighted
open BookCrossing.Cyclic
open BookCrossing BookCrossing.Check
open BookCrossing.Num (split_mod split_div W Wm W_pos W_succ upd pack ones pack_add pack_smul pack_ones pack_const pack_congr pack_lt pack_sumN three_lt join_eq Local sumN sumN_congr sumN_add sumN_mul)

/-! ### Entries -/
/-- the part of a packed table that belongs to the value `q` of the last element -/
noncomputable def third (b d x q : Nat) : Nat :=
  Nat.rec (motive := fun _ => Nat) (Nat.mod x (W b d)) (fun q' _ => Nat.rec (motive := fun _ => Nat) (Nat.mod (Nat.div x (W b d)) (W b d)) (fun _ _ => Nat.div (Nat.div x (W b d)) (W b d)) q') q
/-- entry of the partition `f` -/
noncomputable def fld3 (b : Nat) : (d : Nat) → Nat → (Nat → Nat) → Nat
  | 0, x, _ => x
  | d + 1, x, f => fld3 b d (third b d x (f d)) f

theorem third_lt {b d x : Nat} (h : x < W b (d + 1)) : ∀ q, third b d x q < W b d
  | 0 => Nat.mod_lt _ (W_pos b d)
  | 1 => Nat.mod_lt _ (W_pos b d)
  | q + 2 => by
    show x / W b d / W b d < W b d
    rw [W_succ] at h
    exact Nat.div_lt_of_lt_mul (Nat.div_lt_of_lt_mul h)
theorem third_two (b d x : Nat) : ∀ q, third b d x q = third b d x (min q 2)
  | 0 => rfl
  | 1 => rfl
  | q + 2 => by rw [Nat.min_eq_right (by omega)]; rfl
theorem third_join {b d x : Nat} : third b d x 0 + W b d * (third b d x 1 + W b d * third b d x 2) = x := by
  show x % W b d + W b d * (x / W b d % W b d + W b d * (x / W b d / W b d)) = x
  rw [Nat.mod_add_div, Nat.mod_add_div]

theorem fld3_lt (b : Nat) : ∀ (d x : Nat) (f : Nat → Nat), x < W b d → fld3 b d x f < 2 ^ b
  | 0, x, _, h => by
    have : W b 0 = 2 ^ b := by show 2 ^ (b * 3 ^ 0) = 2 ^ b; simp
    rw [this] at h; exact h
  | d + 1, x, f, h => fld3_lt b d _ f (third_lt h _)
theorem fld3_congr (b : Nat) : ∀ (d x : Nat) (f f' : Nat → Nat), (∀ i, i < d → f i = f' i) → fld3 b d x f = fld3 b d x f'
  | 0, _, _, _, _ => rfl
  | d + 1, x, f, f', h => by
    show fld3 b d (third b d x (f d)) f = fld3 b d (third b d x (f' d)) f'
    rw [h d (Nat.lt_succ_self d)]
    exact fld3_congr b d _ f f' fun i hi => h i (Nat.lt_succ_of_lt hi)
/-- values above 2 count as 2 -/
theorem fld3_min (b : Nat) : ∀ (d x : Nat) (f : Nat → Nat), fld3 b d x f = fld3 b d x fun i => min (f i) 2
  | 0, _, _ => rfl
  | d + 1, x, f => by
    show fld3 b d (third b d x (f d)) f = fld3 b d (third b d x (min (f d) 2)) fun i => min (f i) 2
    rw [← third_two, fld3_min b d]
theorem pack_fld3 (b : Nat) : ∀ (d x : Nat), x < W b d → pack b d (fld3 b d x) = x
  | 0, _, _ => rfl
  | d + 1, x, h => by
    have key : ∀ q, pack b d (fun f => fld3 b (d + 1) x (upd f d q)) = third b d x q := by
      intro q
      rw [← pack_fld3 b d _ (third_lt h q)]
      apply pack_congr; intro f
      show fld3 b d (third b d x (upd f d q d)) (upd f d q) = _
      have e : upd f d q d = q := by simp [upd]
      rw [e]
      exact fld3_congr b d _ _ _ fun i hi => by simp [upd, Nat.ne_of_lt hi]
    show pack b d (fun f => fld3 b (d + 1) x (upd f d 0)) + W b d * (pack b d (fun f => fld3 b (d + 1) x (upd f d 1)) + W b d * pack b d (fun f => fld3 b (d + 1) x (upd f d 2))) = x
    rw [key, key, key]; exact third_join

/-! ### Masks -/
theorem full_eq (b : Nat) : ∀ d, (2 ^ b - 1) * ones b d = Wm b d
  | 0 => by
    show (2 ^ b - 1) * 1 = 2 ^ (b * 3 ^ 0) - 1
    simp
  | d + 1 => by
    have ih := full_eq b d
    show (2 ^ b - 1) * Num.join b d (ones b d) (ones b d) (ones b d) = W b (d + 1) - 1
    rw [join_eq, W_succ]
    have hw : W b d = Wm b d + 1 := by have := W_pos b d; show W b d = (W b d - 1) + 1; omega
    have e : (2 ^ b - 1) * (ones b d + W b d * (ones b d + W b d * ones b d)) = (2 ^ b - 1) * ones b d + W b d * ((2 ^ b - 1) * ones b d + W b d * ((2 ^ b - 1) * ones b d)) := by
      generalize 2 ^ b - 1 = u; generalize ones b d = o; generalize W b d = w; grind
    rw [e, ih, hw]
    generalize Wm b d = w
    have : (w + 1) * ((w + 1) * (w + 1)) = w + (w + 1) * (w + (w + 1) * w) + 1 := by grind
    omega
/-- packed number of `f ↦ [f j = q]`, with all bits of the digit set -/
def msk (b j q : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => bif Nat.beq j k then Nat.mul (Nat.pow (W b k) q) (Wm b k) else Nat.add (msk b j q k) (Nat.mul (W b k) (Nat.add (msk b j q k) (Nat.mul (W b k) (msk b j q k))))
theorem msk_eq (b j q : Nat) (hq : q < 3) : ∀ k, j < k → msk b j q k = pack b k fun f => bif f j == q then 2 ^ b - 1 else 0
  | 0, h => absurd h (Nat.not_lt_zero _)
  | k + 1, h => by
    show (bif Nat.beq j k then _ else _) = _
    by_cases e : j = k
    · subst e
      rw [Nat.beq_refl j]
      simp only [pack]
      have h0 : ∀ v, ∀ f : Nat → Nat, upd f j v j = v := by intro v f; simp [upd]
      simp only [h0]
      have z : pack b j (fun _ => 0) = 0 := by rw [pack_const]; simp
      have o : pack b j (fun _ => 2 ^ b - 1) = Wm b j := by rw [pack_const, full_eq]
      match q, hq with
      | 0, _ =>
        show W b j ^ 0 * Wm b j = pack b j (fun _ => 2 ^ b - 1) + W b j * (pack b j (fun _ => 0) + W b j * pack b j (fun _ => 0))
        rw [z, o]; simp
      | 1, _ =>
        show W b j ^ 1 * Wm b j = pack b j (fun _ => 0) + W b j * (pack b j (fun _ => 2 ^ b - 1) + W b j * pack b j (fun _ => 0))
        rw [z, o]; simp
      | 2, _ =>
        show W b j ^ 2 * Wm b j = pack b j (fun _ => 0) + W b j * (pack b j (fun _ => 0) + W b j * pack b j (fun _ => 2 ^ b - 1))
        rw [z, o, Nat.pow_two]; simp [Nat.mul_assoc]
    · have hb : Nat.beq j k = false := by rw [Bool.eq_false_iff]; intro h'; exact e (Nat.eq_of_beq_eq_true h')
      rw [hb]
      simp only [pack]
      have h1 : ∀ v, ∀ f : Nat → Nat, upd f k v j = f j := by intro v f; simp [upd, e]
      simp only [h1]
      rw [← msk_eq b j q hq k (by omega)]; rfl

theorem land_join {w a b a' b' : Nat} (k : Nat) (hw : w = 2 ^ k) (ha : a < w) (ha' : a' < w) : (a + w * b) &&& (a' + w * b') = (a &&& a') + w * (b &&& b') := by
  have m1 : (a + w * b) % w = a := split_mod ha
  have m2 : (a' + w * b') % w = a' := split_mod ha'
  have d1 : (a + w * b) / w = b := split_div ha
  have d2 : (a' + w * b') / w = b' := split_div ha'
  have e1 : ((a + w * b) &&& (a' + w * b')) % w = a &&& a' := by rw [hw, Nat.and_mod_two_pow, ← hw, m1, m2]
  have e2 : ((a + w * b) &&& (a' + w * b')) / w = b &&& b' := by rw [hw, Nat.and_div_two_pow, ← hw, d1, d2]
  have := Nat.mod_add_div ((a + w * b) &&& (a' + w * b')) w
  rw [e1, e2] at this; exact this.symm
theorem pack_and (b : Nat) : ∀ (d : Nat) (F G : (Nat → Nat) → Nat), (∀ f, F f < 2 ^ b) → (∀ f, G f < 2 ^ b) → pack b d F &&& pack b d G = pack b d fun f => F f &&& G f
  | 0, _, _, _, _ => rfl
  | d + 1, F, G, hF, hG => by
    simp only [pack]
    rw [land_join (w := W b d) (b * 3 ^ d) rfl (pack_lt b d _ fun f => hF _) (pack_lt b d _ fun f => hG _),
      land_join (w := W b d) (b * 3 ^ d) rfl (pack_lt b d _ fun f => hF _) (pack_lt b d _ fun f => hG _),
      pack_and b d _ _ (fun f => hF _) (fun f => hG _), pack_and b d _ _ (fun f => hF _) (fun f => hG _), pack_and b d _ _ (fun f => hF _) (fun f => hG _)]
/-- masking keeps exactly the digits with `f j = q` -/
theorem land_msk {b d j q : Nat} (hj : j < d) (hq : q < 3) {F : (Nat → Nat) → Nat} (hF : ∀ f, F f < 2 ^ b) :
    Nat.land (pack b d F) (msk b j q d) = pack b d fun f => bif f j == q then F f else 0 := by
  have hp : 0 < 2 ^ b := Nat.pow_pos (by decide)
  rw [msk_eq b j q hq d hj]
  show pack b d F &&& _ = _
  rw [pack_and b d _ _ hF fun f => by cases f j == q <;> simp <;> omega]
  apply pack_congr; intro f
  cases f j == q
  · simp
  · simp only [Bool.cond_true]; rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (hF f)]
end BookCrossing.Weighted
