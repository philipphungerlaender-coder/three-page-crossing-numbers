import BookCrossing.Cyclic.Lower
import BookCrossing.Check.Side
/-! Single digits of the rows, and tests for all partitions that know the index of the partition. -/
namespace BookCrossing.Cyclic
open BookCrossing BookCrossing.Check
open BookCrossing.Num (W W_pos upd pack pack_lt pack_add Local local_upd split_mod split_div okN)

/-! ### Index of a partition -/
/-- `∑ f i * 3 ^ i` -/
def code : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | d + 1, f => code d f + f d * 3 ^ d
/-- the page function with a given index -/
def uncode (c i : Nat) : Nat := Nat.mod (Nat.div c (Nat.pow 3 i)) 3
theorem uncode_lt (c i : Nat) : uncode c i < 3 := Nat.mod_lt _ (by decide)
theorem code_congr : ∀ {d : Nat} {f f' : Nat → Nat}, (∀ i, i < d → f i = f' i) → code d f = code d f'
  | 0, _, _, _ => rfl
  | d + 1, f, f', h => by simp only [code]; rw [code_congr fun i hi => h i (by omega), h d (by omega)]
theorem code_lt : ∀ {d : Nat} {f : Nat → Nat}, (∀ i, i < d → f i < 3) → code d f < 3 ^ d
  | 0, _, _ => by show 0 < 1; decide
  | d + 1, f, h => by
    have h1 := code_lt (d := d) fun i hi => h i (by omega)
    have h2 := h d (by omega)
    have h3 : f d * 3 ^ d ≤ 2 * 3 ^ d := Nat.mul_le_mul_right _ (by omega)
    simp only [code, Nat.pow_succ]; omega
theorem uncode_code : ∀ {d : Nat} {f : Nat → Nat}, (∀ i, i < d → f i < 3) → ∀ i, i < d → uncode (code d f) i = f i
  | 0, _, _, _, hi => absurd hi (Nat.not_lt_zero _)
  | d + 1, f, h, i, hi => by
    have h1 := code_lt (d := d) fun i hi => h i (by omega)
    show (code d f + f d * 3 ^ d) / 3 ^ i % 3 = f i
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with c | c
    · have ih := uncode_code (d := d) (fun i hi => h i (by omega)) i c
      have e : f d * 3 ^ d = 3 ^ i * (3 * (f d * 3 ^ (d - i - 1))) := by
        have : 3 ^ d = 3 ^ i * (3 * 3 ^ (d - i - 1)) := by
          rw [← Nat.pow_succ', ← Nat.pow_add]; congr 1; omega
        rw [this]; grind
      rw [e, Nat.add_mul_div_left _ _ (Nat.pow_pos (by decide)), Nat.add_mul_mod_self_left]; exact ih
    · subst c
      rw [Nat.mul_comm, Nat.add_mul_div_left _ _ (Nat.pow_pos (by decide)), Nat.div_eq_of_lt h1, Nat.zero_add, Nat.mod_eq_of_lt (h i (by omega))]

/-! ### Digits of packed numbers -/
theorem dig_pack (b : Nat) : ∀ (d : Nat) (F : (Nat → Nat) → Nat), Local d F → (∀ f, F f < 2 ^ b) → ∀ f : Nat → Nat, (∀ i, i < d → f i < 3) → dig b d (pack b d F) f = F f
  | 0, F, hl, hF, f, _ => by
    show F (fun _ => 0) % 2 ^ b = F f
    rw [Nat.mod_eq_of_lt (hF _)]; exact hl _ _ fun i hi => absurd hi (Nat.not_lt_zero _)
  | d + 1, F, hl, hF, f, hf => by
    have h0 := pack_lt b d (fun f => F (upd f d 0)) fun f => hF _
    have h1 := pack_lt b d (fun f => F (upd f d 1)) fun f => hF _
    have hf' : ∀ i, i < d → f i < 3 := fun i hi => hf i (by omega)
    have back : ∀ y, f d = y → upd f d y = f := by
      intro y hy; funext i; unfold upd; split
      · next c => rw [c, hy]
      · rfl
    have h3 := hf d (Nat.lt_succ_self d)
    show (match f d with
      | 0 => dig b d (pack b (d + 1) F % W b d) f
      | 1 => dig b d (pack b (d + 1) F / W b d % W b d) f
      | _ => dig b d (pack b (d + 1) F / W b d / W b d) f) = F f
    simp only [pack]
    rw [split_mod h0, split_div h0, split_mod h1, split_div h1]
    match hx : f d, h3 with
    | 0, _ => exact (dig_pack b d (fun f => F (upd f d 0)) (local_upd hl 0) (fun f => hF _) f hf').trans (by rw [back 0 hx])
    | 1, _ => exact (dig_pack b d (fun f => F (upd f d 1)) (local_upd hl 1) (fun f => hF _) f hf').trans (by rw [back 1 hx])
    | 2, _ => exact (dig_pack b d (fun f => F (upd f d 2)) (local_upd hl 2) (fun f => hF _) f hf').trans (by rw [back 2 hx])

/-! ### Tests for all partitions -/
/-- a test for all indices from `c` on -/
noncomputable def allI (p : Nat → Bool) (d : Nat) : Nat → Bool :=
  Nat.rec (motive := fun _ => Nat → Bool) (fun c => p c)
    (fun d ih c => and (ih c) (and (ih (Nat.add c (Nat.pow 3 d))) (ih (Nat.add c (Nat.mul 2 (Nat.pow 3 d)))))) d
theorem allI_sound (p : Nat → Bool) : ∀ (d c : Nat), allI p d c = true → ∀ f : Nat → Nat, (∀ i, i < d → f i < 3) → p (c + code d f) = true
  | 0, _, h, _, _ => h
  | d + 1, c, h, f, hf => by
    have h' : (allI p d c && (allI p d (c + 3 ^ d) && allI p d (c + 2 * 3 ^ d))) = true := h
    rw [Bool.and_eq_true, Bool.and_eq_true] at h'
    have hr : ∀ i, i < d → f i < 3 := fun i hi => hf i (by omega)
    have h3 := hf d (Nat.lt_succ_self d)
    simp only [code]
    match hx : f d, h3 with
    | 0, _ => have := allI_sound p d _ h'.1 f hr; rw [Nat.zero_mul, Nat.add_zero]; exact this
    | 1, _ => have := allI_sound p d _ h'.2.1 f hr; rw [Nat.one_mul, Nat.add_comm (code d f), ← Nat.add_assoc]; exact this
    | 2, _ => have := allI_sound p d _ h'.2.2 f hr; rw [Nat.add_comm (code d f), ← Nat.add_assoc]; exact this

/-- a test for all digits of a number and their indices -/
noncomputable def allC (w : Nat) (p : Nat → Nat → Bool) (d : Nat) : Nat → Nat → Bool :=
  Nat.rec (motive := fun _ => Nat → Nat → Bool) (fun c x => p c (Nat.mod x (Nat.pow 2 w)))
    (fun d ih c x => and (ih c (Nat.mod x (W w d))) (and (ih (Nat.add c (Nat.pow 3 d)) (Nat.mod (Nat.div x (W w d)) (W w d)))
      (ih (Nat.add c (Nat.mul 2 (Nat.pow 3 d))) (Nat.div (Nat.div x (W w d)) (W w d))))) d
theorem allC_sound (w : Nat) (p : Nat → Nat → Bool) : ∀ (d c x : Nat), allC w p d c x = true → ∀ f : Nat → Nat, (∀ i, i < d → f i < 3) → p (c + code d f) (dig w d x f) = true
  | 0, _, _, h, _, _ => h
  | d + 1, c, x, h, f, hf => by
    have h' : (allC w p d c (x % W w d) && (allC w p d (c + 3 ^ d) (x / W w d % W w d) && allC w p d (c + 2 * 3 ^ d) (x / W w d / W w d))) = true := h
    rw [Bool.and_eq_true, Bool.and_eq_true] at h'
    have hr : ∀ i, i < d → f i < 3 := fun i hi => hf i (by omega)
    have h3 := hf d (Nat.lt_succ_self d)
    show p (c + (code d f + f d * 3 ^ d)) (match f d with
      | 0 => dig w d (x % W w d) f
      | 1 => dig w d (x / W w d % W w d) f
      | _ => dig w d (x / W w d / W w d) f) = true
    match hx : f d, h3 with
    | 0, _ => have := allC_sound w p d _ _ h'.1 f hr; rw [Nat.zero_mul, Nat.add_zero]; exact this
    | 1, _ => have := allC_sound w p d _ _ h'.2.1 f hr; rw [Nat.one_mul, Nat.add_comm (code d f), ← Nat.add_assoc]; exact this
    | 2, _ => have := allC_sound w p d _ _ h'.2.2 f hr; rw [Nat.add_comm (code d f), ← Nat.add_assoc]; exact this

/-- `all3` with the index of the partition -/
noncomputable def all3C {α : Type} (p : Nat → α → α → α → Bool) (d : Nat) : Nat → T α d → T α d → T α d → Bool :=
  Nat.rec (motive := fun d => Nat → T α d → T α d → T α d → Bool) (fun c x y z => p c x y z)
    (fun d ih c x y z => and (ih c x.2 y.1 z.1) (and (ih (Nat.add c (Nat.pow 3 d)) x.1 y.2 z.1) (ih (Nat.add c (Nat.mul 2 (Nat.pow 3 d))) x.1 y.1 z.2))) d
theorem all3C_sound {α : Type} (p : Nat → α → α → α → Bool) : ∀ (d c : Nat) (x y z : T α d), all3C p d c x y z = true →
    ∀ f : Nat → Nat, (∀ i, i < d → f i < 3) → p (c + code d f) (look d x (part f 0)) (look d y (part f 1)) (look d z (part f 2)) = true
  | 0, _, _, _, _, h, _, _ => h
  | d + 1, c, x, y, z, h, f, hf => by
    have h' : (all3C p d c x.2 y.1 z.1 && (all3C p d (c + 3 ^ d) x.1 y.2 z.1 && all3C p d (c + 2 * 3 ^ d) x.1 y.1 z.2)) = true := h
    rw [Bool.and_eq_true, Bool.and_eq_true] at h'
    have hr : ∀ i, i < d → f i < 3 := fun i hi => hf i (by omega)
    have h3 := hf d (Nat.lt_succ_self d)
    show p (c + (code d f + f d * 3 ^ d)) (look d (bif f d == 0 then x.2 else x.1) _) (look d (bif f d == 1 then y.2 else y.1) _) (look d (bif f d == 2 then z.2 else z.1) _) = true
    match hx : f d, h3 with
    | 0, _ => have := all3C_sound p d _ _ _ _ h'.1 f hr; rw [Nat.zero_mul, Nat.add_zero]; exact this
    | 1, _ => have := all3C_sound p d _ _ _ _ h'.2.1 f hr; rw [Nat.one_mul, Nat.add_comm (code d f), ← Nat.add_assoc]; exact this
    | 2, _ => have := all3C_sound p d _ _ _ _ h'.2.2 f hr; rw [Nat.add_comm (code d f), ← Nat.add_assoc]; exact this

/-! ### Rows -/
namespace CC
variable (C : CC)
/-- the number whose digits are the slacks (plus `2 ^ c`) of the type `f` with all types at the distance `d` -/
noncomputable def row (d : Nat) (f : Nat → Nat) : Nat :=
  Nat.add (look C.m (C.leaf d 0 1 2) (part f 0)) (Nat.add (look C.m (C.leaf d 1 0 2) (part f 1)) (Nat.add (look C.m (C.leaf d 2 0 1) (part f 2)) (C.stat d)))
variable {C}
theorem row_eq (ho : C.Ok) {d : Nat} (hc : C.cap d = true) (f : Nat → Nat) : C.row d f = pack C.b C.m (C.D d f) := by
  unfold row
  rw [leaf_eq ho hc _ (by decide) (by decide) (by decide), leaf_eq ho hc _ (by decide) (by decide) (by decide), leaf_eq ho hc _ (by decide) (by decide) (by decide), stat_eq ho hc]
  have e : Nat.add (pack C.b C.m fun f' => C.dL d f f' 0 1 2) (Nat.add (pack C.b C.m fun f' => C.dL d f f' 1 0 2) (Nat.add (pack C.b C.m fun f' => C.dL d f f' 2 0 1) (pack C.b C.m (C.dN d)))) = pack C.b C.m (C.D d f) := by
    unfold D; rw [pack_add, pack_add, pack_add]; rfl
  exact e
theorem dig_row (ho : C.Ok) {d : Nat} (hc : C.cap d = true) (f f' : Nat → Nat) (hf : ∀ i, i < C.m → f i < 3) (hf' : ∀ i, i < C.m → f' i < 3) :
    dig C.b C.m (C.row d f) f' = C.D d f f' := by
  rw [row_eq ho hc]; exact dig_pack _ _ _ (D_local d f) (fun f' => D_lt ho hc f f' hf) f' hf'
end CC
end BookCrossing.Cyclic
