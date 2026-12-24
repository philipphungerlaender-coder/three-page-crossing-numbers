import BookCrossing.Check.Types
/-! Checks with side conditions: rows that are skipped and digits that are masked. -/
namespace BookCrossing.Check
open BookCrossing
open BookCrossing.Num (W W_pos Wm upd pack join join_eq ones pack_add pack_smul pack_const pack_congr okN Local cnt)

/-! ### One digit for every partition -/
/-- digit of `x` (base `2 ^ w`) that belongs to the partition `f` -/
def dig (w : Nat) : (d : Nat) → Nat → (Nat → Nat) → Nat
  | 0, x, _ => x % 2 ^ w
  | d + 1, x, f => match f d with
    | 0 => dig w d (x % W w d) f
    | 1 => dig w d (x / W w d % W w d) f
    | _ => dig w d (x / W w d / W w d) f

theorem dig_lt (w : Nat) : ∀ (d x : Nat) (f : Nat → Nat), dig w d x f < 2 ^ w
  | 0, _, _ => Nat.mod_lt _ (Nat.pow_pos (by decide))
  | d + 1, x, f => by
    show (match f d with
      | 0 => dig w d (x % W w d) f
      | 1 => dig w d (x / W w d % W w d) f
      | _ => dig w d (x / W w d / W w d) f) < _
    split <;> exact dig_lt w d _ f

theorem dig_congr (w : Nat) : ∀ (d x : Nat) (f f' : Nat → Nat), (∀ i, i < d → f i = f' i) → dig w d x f = dig w d x f'
  | 0, _, _, _, _ => rfl
  | d + 1, x, f, f', h => by
    show (match f d with
      | 0 => dig w d (x % W w d) f
      | 1 => dig w d (x / W w d % W w d) f
      | _ => dig w d (x / W w d / W w d) f) = (match f' d with
      | 0 => dig w d (x % W w d) f'
      | 1 => dig w d (x / W w d % W w d) f'
      | _ => dig w d (x / W w d / W w d) f')
    have hr : ∀ i, i < d → f i = f' i := fun i hi => h i (Nat.lt_succ_of_lt hi)
    rw [h d (Nat.lt_succ_self d), dig_congr w d _ f f' hr, dig_congr w d _ f f' hr, dig_congr w d _ f f' hr]

/-- the table of all digits -/
noncomputable def untab (w d : Nat) : Nat → T3 Nat d :=
  Nat.rec (motive := fun d => Nat → T3 Nat d) (fun x => Nat.mod x (Nat.pow 2 w))
    (fun d ih x => (ih (Nat.mod x (W w d)), ih (Nat.mod (Nat.div x (W w d)) (W w d)), ih (Nat.div (Nat.div x (W w d)) (W w d)))) d
theorem look3_untab (w : Nat) (f : Nat → Nat) : ∀ (d x : Nat), look3 d (untab w d x) f = dig w d x f
  | 0, _ => rfl
  | d + 1, x => by
    show (match f d with
      | 0 => look3 d (untab w d (x % W w d)) f
      | 1 => look3 d (untab w d (x / W w d % W w d)) f
      | _ => look3 d (untab w d (x / W w d / W w d)) f) = (match f d with
      | 0 => dig w d (x % W w d) f
      | 1 => dig w d (x / W w d % W w d) f
      | _ => dig w d (x / W w d / W w d) f)
    rw [look3_untab w f d, look3_untab w f d, look3_untab w f d]

/-- packed number of the values `F t` over a table -/
noncomputable def packF (b d : Nat) (F : Nat → Nat) : T3 Nat d → Nat :=
  Nat.rec (motive := fun d => T3 Nat d → Nat) (fun t => F t) (fun d ih t => join b d (ih t.1) (ih t.2.1) (ih t.2.2)) d
theorem packF_eq (b w : Nat) (F : Nat → Nat) : ∀ (d x : Nat), packF b d F (untab w d x) = pack b d fun f => F (dig w d x f)
  | 0, _ => rfl
  | d + 1, x => by
    show join b d (packF b d F (untab w d (x % W w d))) (packF b d F (untab w d (x / W w d % W w d))) (packF b d F (untab w d (x / W w d / W w d))) = _
    rw [join_eq, packF_eq b w F d, packF_eq b w F d, packF_eq b w F d]
    have key : ∀ (y : Nat) (f : Nat → Nat) (z : Nat), dig w d z (upd f d y) = dig w d z f := fun y f z => dig_congr w d z _ _ fun i hi => by simp [upd, Nat.ne_of_lt hi]
    have e : ∀ (y : Nat) (f : Nat → Nat), upd f d y d = y := fun y f => by simp [upd]
    show _ = pack b d (fun f => F (dig w (d + 1) x (upd f d 0))) + W b d * (pack b d (fun f => F (dig w (d + 1) x (upd f d 1))) + W b d * pack b d (fun f => F (dig w (d + 1) x (upd f d 2))))
    have e0 : (fun f => F (dig w (d + 1) x (upd f d 0))) = fun f => F (dig w d (x % W w d) f) := by funext f; simp only [dig, e, key]
    have e1 : (fun f => F (dig w (d + 1) x (upd f d 1))) = fun f => F (dig w d (x / W w d % W w d) f) := by funext f; simp only [dig, e, key]
    have e2 : (fun f => F (dig w (d + 1) x (upd f d 2))) = fun f => F (dig w d (x / W w d / W w d) f) := by funext f; simp only [dig, e, key]
    rw [e0, e1, e2]

/-- a test for all partitions, together with the digits of a table -/
noncomputable def allD (d : Nat) : (Nat → (Nat → Nat) → Bool) → T3 Nat d → Bool :=
  Nat.rec (motive := fun d => (Nat → (Nat → Nat) → Bool) → T3 Nat d → Bool) (fun p t => p t fun _ => 0)
    (fun d ih p t => and (ih (fun x f => p x (upd f d 0)) t.1) (and (ih (fun x f => p x (upd f d 1)) t.2.1) (ih (fun x f => p x (upd f d 2)) t.2.2))) d
theorem allD_sound : ∀ (d : Nat) (p : Nat → (Nat → Nat) → Bool) (t : T3 Nat d), (∀ x (f f' : Nat → Nat), (∀ i, i < d → f i = f' i) → p x f = p x f') → allD d p t = true →
    ∀ f : Nat → Nat, (∀ i, i < d → f i < 3) → p (look3 d t f) f = true
  | 0, p, t, hl, h, f, _ => by
    have : p t f = p t fun _ => 0 := hl t f _ fun i hi => absurd hi (Nat.not_lt_zero i)
    show p t f = true
    rw [this]; exact h
  | d + 1, p, t, hl, h, f, hf => by
    have h' : (allD d (fun x f => p x (upd f d 0)) t.1 && (allD d (fun x f => p x (upd f d 1)) t.2.1 && allD d (fun x f => p x (upd f d 2)) t.2.2)) = true := h
    rw [Bool.and_eq_true, Bool.and_eq_true] at h'
    have hr : ∀ i, i < d → f i < 3 := fun i hi => hf i (Nat.lt_succ_of_lt hi)
    have h3 := hf d (Nat.lt_succ_self d)
    have loc : ∀ y x (f f' : Nat → Nat), (∀ i, i < d → f i = f' i) → p x (upd f d y) = p x (upd f' d y) := by
      intro y x f f' e
      apply hl; intro i hi
      by_cases c : i = d
      · simp [upd, c]
      · simp [upd, c]; exact e i (by omega)
    have back : ∀ y, f d = y → ∀ x, p x f = p x (upd f d y) := by
      intro y hy x
      apply hl; intro i _
      by_cases c : i = d
      · simp [upd, c, hy]
      · simp [upd, c]
    show p (match f d with
      | 0 => look3 d t.1 f
      | 1 => look3 d t.2.1 f
      | _ => look3 d t.2.2 f) f = true
    match hx : f d, h3 with
    | 0, _ => rw [back 0 hx]; exact allD_sound d (fun x f => p x (upd f d 0)) t.1 (loc 0) h'.1 f hr
    | 1, _ => rw [back 1 hx]; exact allD_sound d (fun x f => p x (upd f d 1)) t.2.1 (loc 1) h'.2.1 f hr
    | 2, _ => rw [back 2 hx]; exact allD_sound d (fun x f => p x (upd f d 2)) t.2.2 (loc 2) h'.2.2 f hr

namespace Cert
variable (C : Cert)

theorem tT_page (hT : ∀ φ, φ ∈ C.Lt → ∀ q g, φ.lit q g = φ.lit 0 g) (g h q : Nat) : C.tT g h 0 = C.tT g h q := by
  have : (C.Lt.map fun φ => φ.lit 0 g) = C.Lt.map fun φ => φ.lit q g := List.map_congr_left fun φ hφ => (hT φ hφ q g).symm
  simp only [tT, this]

/-! ### Exclusion of a set of types -/
/-- The set is given by the one-bit tables `O g`; rows and digits of the set are left out. Tables of the first kind do not depend on the page. -/
noncomputable def checkO (O : Nat → Nat) (g h : Nat) : Bool :=
  all4 (fun x y z o => bif Nat.beq o 1 then true else
      okN C.top (Nat.lor (Nat.add x.1 (Nat.add y.1 (Nat.add z.1 (C.stat h)))) (packF (Nat.succ C.c) C.m (fun o => Nat.mul (Nat.pow 2 C.c) o) (untab 1 C.m (O h)))))
    C.m (C.leaf g h 0 0) (C.leaf g h 1 0) (C.leaf g h 2 0) (untab 1 C.m (O g))

theorem checkO_sound (O : Nat → Nat) (hc : C.cap 0 = true) (hT : ∀ φ, φ ∈ C.Lt → ∀ q g, φ.lit q g = φ.lit 0 g) {g h : Nat} (hk : C.checkO O g h = true) (f f' : Nat → Nat)
    (hf : ∀ i, i < C.m → f i < 3) (hf' : ∀ i, i < C.m → f' i < 3) (h1 : dig 1 C.m (O g) f ≠ 1) (h2 : dig 1 C.m (O h) f' ≠ 1) :
    (C.lam : Int) + C.P g f h f' ≤ C.M * (cnt C.m g h f f' : Int) := by
  have h0 := all4_sound _ C.m _ _ _ _ hk f hf
  rw [look3_untab, C.leaf_eq g h f 0 0 (by decide) rfl, C.leaf_eq g h f 1 0 (by decide) (C.tT_page hT g h 1), C.leaf_eq g h f 2 0 (by decide) (C.tT_page hT g h 2), packF_eq] at h0
  have e1 : Nat.beq (dig 1 C.m (O g) f) 1 = false := by rw [beq_eq]; exact decide_eq_false h1
  rw [e1] at h0
  have h3 := C.row_sound hc g h f hf (fun _ => 0) (fun f' => 2 ^ C.c * dig 1 C.m (O h) f') (fun _ _ _ => rfl) (fun f1 f2 e => by show _ * _ = _ * _; rw [dig_congr 1 C.m _ f1 f2 e]) (fun _ => Nat.le_refl _)
    (fun f' => by
      have := dig_lt 1 C.m (O h) f'
      have e : 2 ^ (C.c + 1) = 2 ^ C.c * 2 := Nat.pow_succ ..
      show 2 ^ C.c * _ < _
      rw [e]; exact Nat.mul_lt_mul_of_pos_left this (Nat.pow_pos (by decide)))
    (by
      have z : pack (C.c + 1) C.m (fun _ => 0) = 0 := by rw [pack_const]; simp
      rw [z]; exact h0) f' hf'
  rcases h3 with h3 | h3
  · simpa using h3
  · have h4 := dig_lt 1 C.m (O h) f'
    have h5 : dig 1 C.m (O h) f' = 0 := by omega
    rw [h5] at h3
    exact absurd h3 (Nat.not_le_of_lt (by rw [Nat.mul_zero]; exact Nat.pow_pos (by decide)))
end Cert

/-! ### Local optimality with respect to a type -/
/-- Digits for every type: `u` (`w` bits), `v` and `s` (four bits each). -/
structure Side where
  w : Nat
  lit : Nat → Nat
  kap : Nat
  a : Nat
  l : Nat
  u0 : Nat
  ct : Nat

namespace Side
variable (S : Side)
def wd : Nat := Nat.add S.w 8
def dU (x : Nat) : Nat := Nat.mod x (Nat.pow 2 S.w)
def dV (x : Nat) : Nat := Nat.mod (Nat.div x (Nat.pow 2 S.w)) 16
def dS (x : Nat) : Nat := Nat.mod (Nat.div (Nat.div x (Nat.pow 2 S.w)) 16) 16
def um : Nat := Nat.pow 2 S.w
def okT (x : Nat) : Bool := Nat.ble (Nat.mul 2 (S.dV x)) (Nat.add (S.dS x) S.ct)
/-- nonnegative part that depends on one type -/
def one (x : Nat) : Nat := Nat.add (Nat.mul S.l (Nat.sub S.um (S.dU x))) (Nat.mul (Nat.mul S.a S.u0) (Nat.sub 16 (S.dV x)))
/-- additional term, up to the factor `kap` -/
def ex (x y : Nat) : Nat := Nat.add (Nat.mul (Nat.mul S.a (S.dV x)) (S.dU y)) (Nat.add (Nat.mul (S.dU x) (Nat.mul S.a (S.dV y))) (Nat.add (S.one y) (S.one x)))
def exMax : Nat := Nat.mul S.kap (Nat.add (Nat.mul (Nat.mul S.a 16) S.um) (Nat.add (Nat.mul S.um (Nat.mul S.a 16)) (Nat.add (Nat.add (Nat.mul S.l S.um) (Nat.mul (Nat.mul S.a S.u0) 16)) (Nat.add (Nat.mul S.l S.um) (Nat.mul (Nat.mul S.a S.u0) 16)))))
def mk1 (y : Nat) : Nat := bif S.okT y then Nat.sub 20 (S.dS y) else 31

noncomputable def tab (m h : Nat) : T3 Nat m := untab S.wd m (S.lit h)
noncomputable def exRow (b m h x : Nat) : Nat :=
  Nat.mul S.kap (Nat.add (Nat.mul (Nat.mul S.a (S.dV x)) (packF b m S.dU (S.tab m h))) (Nat.add (Nat.mul (S.dU x) (packF b m (fun y => Nat.mul S.a (S.dV y)) (S.tab m h)))
    (Nat.add (packF b m S.one (S.tab m h)) (Nat.mul (S.one x) (ones b m)))))
noncomputable def mkRow (c m h x k : Nat) : Nat :=
  Nat.mul (Nat.pow 2 (Nat.sub c 6)) (Nat.add (Nat.mul 2 k) (Nat.add (packF (Nat.succ c) m S.mk1 (S.tab m h)) (Nat.mul (Nat.sub 43 (S.dS x)) (ones (Nat.succ c) m))))

theorem dV_lt (x : Nat) : S.dV x < 16 := Nat.mod_lt _ (by decide)
theorem dS_lt (x : Nat) : S.dS x < 16 := Nat.mod_lt _ (by decide)
theorem dU_lt (x : Nat) : S.dU x < S.um := Nat.mod_lt _ (Nat.pow_pos (by decide))
theorem one_le (x : Nat) : S.one x ≤ S.l * S.um + S.a * S.u0 * 16 := Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.sub_le _ _)) (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
theorem ex_le (x y : Nat) : S.kap * S.ex x y ≤ S.exMax := by
  apply Nat.mul_le_mul_left
  have h1 := Nat.le_of_lt (S.dV_lt x); have h2 := Nat.le_of_lt (S.dV_lt y); have h3 := Nat.le_of_lt (S.dU_lt x); have h4 := Nat.le_of_lt (S.dU_lt y)
  exact Nat.add_le_add (Nat.mul_le_mul (Nat.mul_le_mul_left _ h1) h4) (Nat.add_le_add (Nat.mul_le_mul h3 (Nat.mul_le_mul_left _ h2)) (Nat.add_le_add (S.one_le y) (S.one_le x)))
theorem exRow_eq (b m h x : Nat) : S.exRow b m h x = pack b m fun f => S.kap * S.ex x (dig S.wd m (S.lit h) f) := by
  have e : ∀ y, S.kap * S.ex x y = S.kap * ((S.a * S.dV x) * S.dU y + (S.dU x * (S.a * S.dV y) + (S.one y + S.one x))) := fun _ => rfl
  simp only [e]
  rw [pack_smul, pack_add, pack_smul, pack_add, pack_smul, pack_add, pack_const, ← packF_eq b S.wd S.dU, ← packF_eq b S.wd (fun y => S.a * S.dV y), ← packF_eq b S.wd S.one]; rfl
theorem mkRow_eq (c m h x : Nat) (k : (Nat → Nat) → Nat) : S.mkRow c m h x (pack (c + 1) m k) = pack (c + 1) m fun f => 2 ^ (c - 6) * (2 * k f + (S.mk1 (dig S.wd m (S.lit h) f) + (43 - S.dS x))) := by
  rw [pack_smul, pack_add, pack_smul, pack_add, pack_const, ← packF_eq (c + 1) S.wd S.mk1]; rfl
end Side

namespace Cert
variable (C : Cert)
noncomputable def checkS (S : Side) (g h : Nat) : Bool :=
  all4 (fun x y z d => bif S.okT d then
      okN C.top (Nat.lor (Nat.add (Nat.add x.1 (Nat.add y.1 (Nat.add z.1 (C.stat h)))) (S.exRow (Nat.succ C.c) C.m h d)) (S.mkRow C.c C.m h d (Nat.add x.2 (Nat.add y.2 z.2)))) else true)
    C.m (C.leaf g h 0 0) (C.leaf g h 1 1) (C.leaf g h 2 2) (S.tab C.m g)

theorem checkS_sound (S : Side) (hc : C.cap S.exMax = true) (h6 : 6 ≤ C.c) (h25 : C.m * C.m ≤ 25) {g h : Nat} (hk : C.checkS S g h = true) (f f' : Nat → Nat)
    (hf : ∀ i, i < C.m → f i < 3) (hf' : ∀ i, i < C.m → f' i < 3) (x y : Nat) (hx : dig S.wd C.m (S.lit g) f = x) (hy : dig S.wd C.m (S.lit h) f' = y)
    (h1 : S.okT x = true) (h2 : S.okT y = true) (h3 : 2 * cnt C.m g h f f' ≤ S.dS x + S.dS y) :
    (C.lam : Int) + C.P g f h f' ≤ C.M * (cnt C.m g h f f' : Int) + ((S.kap * S.ex x y : Nat) : Int) := by
  have h0 := all4_sound _ C.m _ _ _ _ hk f hf
  rw [Side.tab, look3_untab, hx, h1, C.leaf_eq g h f 0 0 (by decide) rfl, C.leaf_eq g h f 1 1 (by decide) rfl, C.leaf_eq g h f 2 2 (by decide) rfl, S.exRow_eq] at h0
  have e : Nat.add (pack (C.c + 1) C.m fun f' => cq C.m g h f f' 0) (Nat.add (pack (C.c + 1) C.m fun f' => cq C.m g h f f' 1) (pack (C.c + 1) C.m fun f' => cq C.m g h f f' 2))
      = pack (C.c + 1) C.m fun f' => cq C.m g h f f' 0 + (cq C.m g h f f' 1 + cq C.m g h f f' 2) := by rw [pack_add, pack_add]; rfl
  simp only [Bool.cond_true] at h0
  rw [e, S.mkRow_eq] at h0
  have loc : ∀ (F : Nat → Nat) (f1 f2 : Nat → Nat), (∀ i, i < C.m → f1 i = f2 i) → F (dig S.wd C.m (S.lit h) f1) = F (dig S.wd C.m (S.lit h) f2) := fun F f1 f2 e => by rw [dig_congr S.wd C.m _ f1 f2 e]
  have p6 : 2 ^ C.c = 2 ^ (C.c - 6) * 64 := by
    have : C.c = (C.c - 6) + 6 := by omega
    calc 2 ^ C.c = 2 ^ ((C.c - 6) + 6) := by rw [← this]
      _ = 2 ^ (C.c - 6) * 64 := by rw [Nat.pow_add]
  have p7 : 2 ^ (C.c + 1) = 2 ^ (C.c - 6) * 128 := by rw [Nat.pow_succ, p6]; omega
  have pp : 0 < 2 ^ (C.c - 6) := Nat.pow_pos (by decide)
  have mk31 : ∀ z, S.mk1 z ≤ 31 := by
    intro z; show (bif S.okT z then 20 - S.dS z else 31) ≤ 31
    cases S.okT z
    · exact Nat.le_refl _
    · show 20 - S.dS z ≤ 31; omega
  have h4 := C.row_sound hc g h f hf (fun f' => S.kap * S.ex x (dig S.wd C.m (S.lit h) f')) (fun f' => 2 ^ (C.c - 6) * (2 * (cq C.m g h f f' 0 + (cq C.m g h f f' 1 + cq C.m g h f f' 2)) + (S.mk1 (dig S.wd C.m (S.lit h) f') + (43 - S.dS x))))
    (loc fun z => S.kap * S.ex x z)
    (fun f1 f2 e => by
      have hq : ∀ q, cq C.m g h f f1 q = cq C.m g h f f2 q := by
        intro q; apply Num.sumN_congr; intro i _
        have : (Num.sumN C.m fun j => bif Num.K g h i j then look C.m (Num.ind C.m j) (part f1 q) else 0) = Num.sumN C.m fun j => bif Num.K g h i j then look C.m (Num.ind C.m j) (part f2 q) else 0 := by
          apply Num.sumN_congr; intro j _
          rw [look_congr C.m (Num.ind C.m j) _ _ fun i hi => show part f1 q i = part f2 q i by simp only [part, e i hi]]
        rw [this]
      show 2 ^ (C.c - 6) * _ = 2 ^ (C.c - 6) * _
      rw [hq, hq, hq, loc S.mk1 f1 f2 e])
    (fun f' => S.ex_le x _)
    (fun f' => by
      have a1 := cq_le C.m g h f f'
      have a2 := mk31 (dig S.wd C.m (S.lit h) f')
      show 2 ^ (C.c - 6) * _ < _
      rw [p7]; exact Nat.mul_lt_mul_of_pos_left (by omega) pp)
    h0 f' hf'
  rw [hy] at h4
  rcases h4 with h4 | h4
  · exact h4
  · exfalso
    rw [cq_sum C.m g h f f' hf, p6] at h4
    have h5 := Nat.le_of_mul_le_mul_left h4 pp
    have h6 : S.mk1 y = 20 - S.dS y := by show (bif S.okT y then 20 - S.dS y else 31) = _; rw [h2]; rfl
    have h7 := S.dS_lt x; have h8 := S.dS_lt y
    omega
end Cert
end BookCrossing.Check
