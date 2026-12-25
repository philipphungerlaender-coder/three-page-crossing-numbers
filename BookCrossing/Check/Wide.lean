import BookCrossing.Check.Side
/-! Local optimality with respect to a type for `m ≤ 7`: the same check as in `Side`, with digits of five bits for the numbers of crossings. -/
namespace BookCrossing.Check
open BookCrossing
open BookCrossing.Num (W W_pos Wm upd pack join join_eq ones pack_add pack_smul pack_const pack_congr okN Local cnt)

/-! ### Local optimality with respect to a type -/
/-- Digits for every type: `u` (`w` bits), `v` and `s` (five bits each). -/
structure Wide where
  w : Nat
  lit : Nat → Nat
  kap : Nat
  a : Nat
  l : Nat
  u0 : Nat
  ct : Nat

namespace Wide
variable (S : Wide)
def wd : Nat := Nat.add S.w 10
def dU (x : Nat) : Nat := Nat.mod x (Nat.pow 2 S.w)
def dV (x : Nat) : Nat := Nat.mod (Nat.div x (Nat.pow 2 S.w)) 32
def dS (x : Nat) : Nat := Nat.mod (Nat.div (Nat.div x (Nat.pow 2 S.w)) 32) 32
def um : Nat := Nat.pow 2 S.w
def okT (x : Nat) : Bool := Nat.ble (Nat.mul 2 (S.dV x)) (Nat.add (S.dS x) S.ct)
/-- nonnegative part that depends on one type -/
def one (x : Nat) : Nat := Nat.add (Nat.mul S.l (Nat.sub S.um (S.dU x))) (Nat.mul (Nat.mul S.a S.u0) (Nat.sub 32 (S.dV x)))
/-- additional term, up to the factor `kap` -/
def ex (x y : Nat) : Nat := Nat.add (Nat.mul (Nat.mul S.a (S.dV x)) (S.dU y)) (Nat.add (Nat.mul (S.dU x) (Nat.mul S.a (S.dV y))) (Nat.add (S.one y) (S.one x)))
def exMax : Nat := Nat.mul S.kap (Nat.add (Nat.mul (Nat.mul S.a 32) S.um) (Nat.add (Nat.mul S.um (Nat.mul S.a 32)) (Nat.add (Nat.add (Nat.mul S.l S.um) (Nat.mul (Nat.mul S.a S.u0) 32)) (Nat.add (Nat.mul S.l S.um) (Nat.mul (Nat.mul S.a S.u0) 32)))))
def mk1 (y : Nat) : Nat := bif S.okT y then Nat.sub 31 (S.dS y) else 63

noncomputable def tab (m h : Nat) : T3 Nat m := untab S.wd m (S.lit h)
noncomputable def exRow (b m h x : Nat) : Nat :=
  Nat.mul S.kap (Nat.add (Nat.mul (Nat.mul S.a (S.dV x)) (packF b m S.dU (S.tab m h))) (Nat.add (Nat.mul (S.dU x) (packF b m (fun y => Nat.mul S.a (S.dV y)) (S.tab m h)))
    (Nat.add (packF b m S.one (S.tab m h)) (Nat.mul (S.one x) (ones b m)))))
noncomputable def mkRow (c m h x k : Nat) : Nat :=
  Nat.mul (Nat.pow 2 (Nat.sub c 8)) (Nat.add (Nat.mul 2 k) (Nat.add (packF (Nat.succ c) m S.mk1 (S.tab m h)) (Nat.mul (Nat.sub 224 (S.dS x)) (ones (Nat.succ c) m))))

theorem dV_lt (x : Nat) : S.dV x < 32 := Nat.mod_lt _ (by decide)
theorem dS_lt (x : Nat) : S.dS x < 32 := Nat.mod_lt _ (by decide)
theorem dU_lt (x : Nat) : S.dU x < S.um := Nat.mod_lt _ (Nat.pow_pos (by decide))
theorem one_le (x : Nat) : S.one x ≤ S.l * S.um + S.a * S.u0 * 32 := Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.sub_le _ _)) (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
theorem ex_le (x y : Nat) : S.kap * S.ex x y ≤ S.exMax := by
  apply Nat.mul_le_mul_left
  have h1 := Nat.le_of_lt (S.dV_lt x); have h2 := Nat.le_of_lt (S.dV_lt y); have h3 := Nat.le_of_lt (S.dU_lt x); have h4 := Nat.le_of_lt (S.dU_lt y)
  exact Nat.add_le_add (Nat.mul_le_mul (Nat.mul_le_mul_left _ h1) h4) (Nat.add_le_add (Nat.mul_le_mul h3 (Nat.mul_le_mul_left _ h2)) (Nat.add_le_add (S.one_le y) (S.one_le x)))
theorem exRow_eq (b m h x : Nat) : S.exRow b m h x = pack b m fun f => S.kap * S.ex x (dig S.wd m (S.lit h) f) := by
  have e : ∀ y, S.kap * S.ex x y = S.kap * ((S.a * S.dV x) * S.dU y + (S.dU x * (S.a * S.dV y) + (S.one y + S.one x))) := fun _ => rfl
  simp only [e]
  rw [pack_smul, pack_add, pack_smul, pack_add, pack_smul, pack_add, pack_const, ← packF_eq b S.wd S.dU, ← packF_eq b S.wd (fun y => S.a * S.dV y), ← packF_eq b S.wd S.one]; rfl
theorem mkRow_eq (c m h x : Nat) (k : (Nat → Nat) → Nat) : S.mkRow c m h x (pack (c + 1) m k) = pack (c + 1) m fun f => 2 ^ (c - 8) * (2 * k f + (S.mk1 (dig S.wd m (S.lit h) f) + (224 - S.dS x))) := by
  rw [pack_smul, pack_add, pack_smul, pack_add, pack_const, ← packF_eq (c + 1) S.wd S.mk1]; rfl
end Wide

namespace Cert
variable (C : Cert)
noncomputable def checkW (S : Wide) (g h : Nat) : Bool :=
  all4 (fun x y z d => bif S.okT d then
      okN C.top (Nat.lor (Nat.add (Nat.add x.1 (Nat.add y.1 (Nat.add z.1 (C.stat h)))) (S.exRow (Nat.succ C.c) C.m h d)) (S.mkRow C.c C.m h d (Nat.add x.2 (Nat.add y.2 z.2)))) else true)
    C.m (C.leaf g h 0 0) (C.leaf g h 1 1) (C.leaf g h 2 2) (S.tab C.m g)

theorem checkW_sound (S : Wide) (hc : C.cap S.exMax = true) (h8 : 8 ≤ C.c) (h49 : C.m * C.m ≤ 49) {g h : Nat} (hk : C.checkW S g h = true) (f f' : Nat → Nat)
    (hf : ∀ i, i < C.m → f i < 3) (hf' : ∀ i, i < C.m → f' i < 3) (x y : Nat) (hx : dig S.wd C.m (S.lit g) f = x) (hy : dig S.wd C.m (S.lit h) f' = y)
    (h1 : S.okT x = true) (h2 : S.okT y = true) (h3 : 2 * cnt C.m g h f f' ≤ S.dS x + S.dS y) :
    (C.lam : Int) + C.P g f h f' ≤ C.M * (cnt C.m g h f f' : Int) + ((S.kap * S.ex x y : Nat) : Int) := by
  have h0 := all4_sound _ C.m _ _ _ _ hk f hf
  rw [Wide.tab, look3_untab, hx, h1, C.leaf_eq g h f 0 0 (by decide) rfl, C.leaf_eq g h f 1 1 (by decide) rfl, C.leaf_eq g h f 2 2 (by decide) rfl, S.exRow_eq] at h0
  have e : Nat.add (pack (C.c + 1) C.m fun f' => cq C.m g h f f' 0) (Nat.add (pack (C.c + 1) C.m fun f' => cq C.m g h f f' 1) (pack (C.c + 1) C.m fun f' => cq C.m g h f f' 2))
      = pack (C.c + 1) C.m fun f' => cq C.m g h f f' 0 + (cq C.m g h f f' 1 + cq C.m g h f f' 2) := by rw [pack_add, pack_add]; rfl
  simp only [Bool.cond_true] at h0
  rw [e, S.mkRow_eq] at h0
  have loc : ∀ (F : Nat → Nat) (f1 f2 : Nat → Nat), (∀ i, i < C.m → f1 i = f2 i) → F (dig S.wd C.m (S.lit h) f1) = F (dig S.wd C.m (S.lit h) f2) := fun F f1 f2 e => by rw [dig_congr S.wd C.m _ f1 f2 e]
  have p8 : 2 ^ C.c = 2 ^ (C.c - 8) * 256 := by
    have : C.c = (C.c - 8) + 8 := by omega
    calc 2 ^ C.c = 2 ^ ((C.c - 8) + 8) := by rw [← this]
      _ = 2 ^ (C.c - 8) * 256 := by rw [Nat.pow_add]
  have p9 : 2 ^ (C.c + 1) = 2 ^ (C.c - 8) * 512 := by rw [Nat.pow_succ, p8]; omega
  have pp : 0 < 2 ^ (C.c - 8) := Nat.pow_pos (by decide)
  have mk63 : ∀ z, S.mk1 z ≤ 63 := by
    intro z; show (bif S.okT z then 31 - S.dS z else 63) ≤ 63
    cases S.okT z
    · exact Nat.le_refl _
    · show 31 - S.dS z ≤ 63; omega
  have h4 := C.row_sound hc g h f hf (fun f' => S.kap * S.ex x (dig S.wd C.m (S.lit h) f')) (fun f' => 2 ^ (C.c - 8) * (2 * (cq C.m g h f f' 0 + (cq C.m g h f f' 1 + cq C.m g h f f' 2)) + (S.mk1 (dig S.wd C.m (S.lit h) f') + (224 - S.dS x))))
    (loc fun z => S.kap * S.ex x z)
    (fun f1 f2 e => by
      have hq : ∀ q, cq C.m g h f f1 q = cq C.m g h f f2 q := by
        intro q; apply Num.sumN_congr; intro i _
        have : (Num.sumN C.m fun j => bif Num.K g h i j then look C.m (Num.ind C.m j) (part f1 q) else 0) = Num.sumN C.m fun j => bif Num.K g h i j then look C.m (Num.ind C.m j) (part f2 q) else 0 := by
          apply Num.sumN_congr; intro j _
          rw [look_congr C.m (Num.ind C.m j) _ _ fun i hi => show part f1 q i = part f2 q i by simp only [part, e i hi]]
        rw [this]
      show 2 ^ (C.c - 8) * _ = 2 ^ (C.c - 8) * _
      rw [hq, hq, hq, loc S.mk1 f1 f2 e])
    (fun f' => S.ex_le x _)
    (fun f' => by
      have a1 := cq_le C.m g h f f'
      have a2 := mk63 (dig S.wd C.m (S.lit h) f')
      show 2 ^ (C.c - 8) * _ < _
      rw [p9]; exact Nat.mul_lt_mul_of_pos_left (by omega) pp)
    h0 f' hf'
  rw [hy] at h4
  rcases h4 with h4 | h4
  · exact h4
  · exfalso
    rw [cq_sum C.m g h f f' hf, p8] at h4
    have h5 := Nat.le_of_mul_le_mul_left h4 pp
    have h6 : S.mk1 y = 31 - S.dS y := by show (bif S.okT y then 31 - S.dS y else 63) = _; rw [h2]; rfl
    have h7 := S.dS_lt x; have h8 := S.dS_lt y
    omega
end Cert
end BookCrossing.Check
