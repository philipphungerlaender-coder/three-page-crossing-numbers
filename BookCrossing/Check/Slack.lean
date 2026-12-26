import BookCrossing.Cyclic.AllTypes
import BookCrossing.Check.Stable2
/-! Checks for equality in the inequalities of a certificate: the slack of every type with itself, and the slacks of a fixed type with all types.
The kernel reads single digits of the packed rows. -/
namespace BookCrossing.Check
open BookCrossing
open BookCrossing.Num (W upd pack pack_add pack_const pack_congr pack_expand pack_sumN expand K ind look_ind Local sumN sumN_congr sumN_comm cnt)
open BookCrossing.Cyclic (code uncode uncode_lt uncode_code code_lt code_congr dig_pack)

/-! ### A digit with a given index -/
theorem mod_div_mod (x b k n : Nat) (h : b * k + b ≤ n) : x % 2 ^ n / 2 ^ (b * k) % 2 ^ b = x / 2 ^ (b * k) % 2 ^ b := by
  have e : 2 ^ n = 2 ^ (b * k) * 2 ^ (n - b * k) := by rw [← Nat.pow_add]; congr 1; omega
  rw [e, Nat.mod_mul_right_div_self, Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (by omega))]

theorem dig_eq (b : Nat) : ∀ (d x : Nat) (f : Nat → Nat), (∀ i, i < d → f i < 3) → dig b d x f = x / 2 ^ (b * code d f) % 2 ^ b
  | 0, x, _, _ => by show x % 2 ^ b = x / 2 ^ (b * 0) % 2 ^ b; rw [Nat.mul_zero, Nat.pow_zero, Nat.div_one]
  | d + 1, x, f, hf => by
    have hr : ∀ i, i < d → f i < 3 := fun i hi => hf i (by omega)
    have h3 := hf d (Nat.lt_succ_self d)
    have hc := code_lt hr
    have hW : W b d = 2 ^ (b * 3 ^ d) := rfl
    have le : b * code d f + b ≤ b * 3 ^ d := by
      have := Nat.mul_le_mul_left b (Nat.succ_le_of_lt hc); rw [Nat.mul_succ] at this; exact this
    have e : ∀ k, 2 ^ (b * (code d f + k * 3 ^ d)) = 2 ^ (k * (b * 3 ^ d)) * 2 ^ (b * code d f) := by
      intro k; rw [← Nat.pow_add]; congr 1; grind
    show (match f d with
      | 0 => dig b d (x % W b d) f
      | 1 => dig b d (x / W b d % W b d) f
      | _ => dig b d (x / W b d / W b d) f) = x / 2 ^ (b * (code d f + f d * 3 ^ d)) % 2 ^ b
    rw [e, ← Nat.div_div_eq_div_mul]
    match hx : f d, h3 with
    | 0, _ => show dig b d (x % W b d) f = _; rw [dig_eq b d _ f hr, hW, mod_div_mod _ _ _ _ le, Nat.zero_mul, Nat.pow_zero, Nat.div_one]
    | 1, _ => show dig b d (x / W b d % W b d) f = _; rw [dig_eq b d _ f hr, hW, mod_div_mod _ _ _ _ le, Nat.one_mul]
    | 2, _ =>
      show dig b d (x / W b d / W b d) f = _
      have e2 : 2 ^ (2 * (b * 3 ^ d)) = 2 ^ (b * 3 ^ d) * 2 ^ (b * 3 ^ d) := by rw [← Nat.pow_add]; congr 1; omega
      rw [dig_eq b d _ f hr, hW, e2, ← Nat.div_div_eq_div_mul]

/-- the table of all digits, each with its index -/
noncomputable def untabC (w d : Nat) : Nat → Nat → T3 (Nat × Nat) d :=
  Nat.rec (motive := fun d => Nat → Nat → T3 (Nat × Nat) d) (fun c x => (c, Nat.mod x (Nat.pow 2 w)))
    (fun d ih c x => (ih c (Nat.mod x (W w d)), ih (Nat.add c (Nat.pow 3 d)) (Nat.mod (Nat.div x (W w d)) (W w d)), ih (Nat.add c (Nat.mul 2 (Nat.pow 3 d))) (Nat.div (Nat.div x (W w d)) (W w d)))) d
theorem look3_untabC (w : Nat) : ∀ (d c x : Nat) (f : Nat → Nat), (∀ i, i < d → f i < 3) → look3 d (untabC w d c x) f = (c + code d f, dig w d x f)
  | 0, _, _, _, _ => rfl
  | d + 1, c, x, f, hf => by
    have hr : ∀ i, i < d → f i < 3 := fun i hi => hf i (by omega)
    have h3 := hf d (Nat.lt_succ_self d)
    show (match f d with
      | 0 => look3 d (untabC w d c (x % W w d)) f
      | 1 => look3 d (untabC w d (c + 3 ^ d) (x / W w d % W w d)) f
      | _ => look3 d (untabC w d (c + 2 * 3 ^ d) (x / W w d / W w d)) f) = (c + (code d f + f d * 3 ^ d), match f d with
      | 0 => dig w d (x % W w d) f
      | 1 => dig w d (x / W w d % W w d) f
      | _ => dig w d (x / W w d / W w d) f)
    match hx : f d, h3 with
    | 0, _ => show look3 d (untabC w d c (x % W w d)) f = (_, dig w d (x % W w d) f); rw [look3_untabC w d _ _ f hr, Nat.zero_mul, Nat.add_zero]
    | 1, _ => show look3 d (untabC w d (c + 3 ^ d) (x / W w d % W w d)) f = (_, dig w d (x / W w d % W w d) f); rw [look3_untabC w d _ _ f hr, Nat.one_mul, Nat.add_comm (code d f), ← Nat.add_assoc]
    | 2, _ => show look3 d (untabC w d (c + 2 * 3 ^ d) (x / W w d / W w d)) f = (_, dig w d (x / W w d / W w d) f); rw [look3_untabC w d _ _ f hr, Nat.add_comm (code d f), ← Nat.add_assoc]

/-- a test for the digits of three packed numbers and their index -/
noncomputable def allDig (u v w : Nat) (p : Nat → Nat → Nat → Nat → Bool) (d : Nat) : Nat → Nat → Nat → Nat → Bool :=
  Nat.rec (motive := fun _ => Nat → Nat → Nat → Nat → Bool) (fun c x y z => p c (Nat.mod x (Nat.pow 2 u)) (Nat.mod y (Nat.pow 2 v)) (Nat.mod z (Nat.pow 2 w)))
    (fun d ih c x y z => and (ih c (Nat.mod x (W u d)) (Nat.mod y (W v d)) (Nat.mod z (W w d)))
      (and (ih (Nat.add c (Nat.pow 3 d)) (Nat.mod (Nat.div x (W u d)) (W u d)) (Nat.mod (Nat.div y (W v d)) (W v d)) (Nat.mod (Nat.div z (W w d)) (W w d)))
        (ih (Nat.add c (Nat.mul 2 (Nat.pow 3 d))) (Nat.div (Nat.div x (W u d)) (W u d)) (Nat.div (Nat.div y (W v d)) (W v d)) (Nat.div (Nat.div z (W w d)) (W w d))))) d
theorem allDig_sound (u v w : Nat) (p : Nat → Nat → Nat → Nat → Bool) : ∀ (d c x y z : Nat), allDig u v w p d c x y z = true → ∀ f : Nat → Nat, (∀ i, i < d → f i < 3) →
    p (c + code d f) (dig u d x f) (dig v d y f) (dig w d z f) = true
  | 0, _, _, _, _, h, _, _ => h
  | d + 1, c, x, y, z, h, f, hf => by
    have h' : (allDig u v w p d c (x % W u d) (y % W v d) (z % W w d) && (allDig u v w p d (c + 3 ^ d) (x / W u d % W u d) (y / W v d % W v d) (z / W w d % W w d) &&
      allDig u v w p d (c + 2 * 3 ^ d) (x / W u d / W u d) (y / W v d / W v d) (z / W w d / W w d))) = true := h
    rw [Bool.and_eq_true, Bool.and_eq_true] at h'
    have hr : ∀ i, i < d → f i < 3 := fun i hi => hf i (by omega)
    have h3 := hf d (Nat.lt_succ_self d)
    show p (c + (code d f + f d * 3 ^ d)) (match f d with
      | 0 => dig u d (x % W u d) f
      | 1 => dig u d (x / W u d % W u d) f
      | _ => dig u d (x / W u d / W u d) f) (match f d with
      | 0 => dig v d (y % W v d) f
      | 1 => dig v d (y / W v d % W v d) f
      | _ => dig v d (y / W v d / W v d) f) (match f d with
      | 0 => dig w d (z % W w d) f
      | 1 => dig w d (z / W w d % W w d) f
      | _ => dig w d (z / W w d / W w d) f) = true
    match hx : f d, h3 with
    | 0, _ => have := allDig_sound u v w p d _ _ _ _ h'.1 f hr; rw [Nat.zero_mul, Nat.add_zero]; exact this
    | 1, _ => have := allDig_sound u v w p d _ _ _ _ h'.2.1 f hr; rw [Nat.one_mul, Nat.add_comm (code d f), ← Nat.add_assoc]; exact this
    | 2, _ => have := allDig_sound u v w p d _ _ _ _ h'.2.2 f hr; rw [Nat.add_comm (code d f), ← Nat.add_assoc]; exact this

/-! ### Crossings with a fixed page function -/
/-- number of crossings for a crossing predicate `κ` -/
def cntK (κ : Nat → Nat → Bool) (m : Nat) (f f' : Nat → Nat) : Nat := sumN m fun i => sumN m fun j => bif (f i == f' j) && κ i j then 1 else 0
theorem cnt_right_order (m g h : Nat) (f f' : Nat → Nat) : cnt m g h f f' = cntK (K g h) m f f' := rfl
theorem cnt_left_order (m g h : Nat) (f f' : Nat → Nat) : cnt m h g f' f = cntK (fun i j => K h g j i) m f f' := by
  unfold cnt cntK
  rw [sumN_comm]
  apply sumN_congr; intro i _
  apply sumN_congr; intro j _
  rw [show (f' j == f i) = (f i == f' j) from BEq.comm]
theorem cntK_le (κ : Nat → Nat → Bool) (m : Nat) (f f' : Nat → Nat) : cntK κ m f f' ≤ m * m := by
  apply sumN_le_const; intro i _
  have := sumN_le_const (n := m) (c := 1) (F := fun j => bif (f i == f' j) && κ i j then 1 else 0) fun j _ => by
    cases (f i == f' j) && κ i j <;> decide
  omega
theorem cntK_local (κ : Nat → Nat → Bool) (m : Nat) (f : Nat → Nat) : Local m (cntK κ m f) := by
  intro f1 f2 e
  apply sumN_congr; intro i _
  apply sumN_congr; intro j hj
  rw [e j hj]

/-- packed row of the edge to `a i` on page `q` -/
def rowI (κ : Nat → Nat → Bool) (m b q i : Nat) : Nat → Nat
  | 0 => 0
  | j + 1 => Nat.add (rowI κ m b q i j) (bif κ i j then expand b q m (ind m j) else 0)
/-- packed numbers `cntK κ m f` -/
def rowC (κ : Nat → Nat → Bool) (m b : Nat) (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | i + 1 => Nat.add (rowC κ m b f i) (rowI κ m b (f i) i m)
theorem rowI_eq (κ : Nat → Nat → Bool) (m b q i : Nat) (hq : q < 3) : ∀ n, n ≤ m → rowI κ m b q i n = pack b m fun f' => sumN n fun j => bif (q == f' j) && κ i j then 1 else 0
  | 0, _ => by simp only [sumN]; rw [pack_const]; simp [rowI]
  | n + 1, hn => by
    simp only [sumN]
    rw [pack_add, ← rowI_eq κ m b q i hq n (by omega)]
    show rowI κ m b q i n + _ = _
    congr 1
    cases κ i n
    · simp only [Bool.and_false, Bool.cond_false]; rw [pack_const]; simp
    · simp only [Bool.and_true, Bool.cond_true]
      rw [← pack_expand b q hq m (ind m n)]
      apply pack_congr; intro f'
      rw [look_ind m n (by omega), show (f' n == q) = (q == f' n) from BEq.comm]
theorem rowC_eq (κ : Nat → Nat → Bool) (m b : Nat) (f : Nat → Nat) (hf : ∀ i, i < m → f i < 3) : ∀ n, n ≤ m →
    rowC κ m b f n = pack b m fun f' => sumN n fun i => sumN m fun j => bif (f i == f' j) && κ i j then 1 else 0
  | 0, _ => by simp only [sumN]; rw [pack_const]; simp [rowC]
  | n + 1, hn => by
    simp only [sumN]
    rw [pack_add, ← rowC_eq κ m b f hf n (by omega), ← rowI_eq κ m b (f n) n (hf n (by omega)) m (Nat.le_refl m)]; rfl

namespace Cert
variable (C : Cert)
/-! ### The slack of a type with itself -/
theorem row_eq (g h : Nat) (f : Nat → Nat) :
    Nat.add (look C.m (C.leaf g h 0 0) (part f 0)).1 (Nat.add (look C.m (C.leaf g h 1 1) (part f 1)).1 (Nat.add (look C.m (C.leaf g h 2 2) (part f 2)).1 (C.stat h))) = pack (C.c + 1) C.m (C.D g h f) := by
  rw [C.leaf_eq g h f 0 0 (by decide) rfl, C.leaf_eq g h f 1 1 (by decide) rfl, C.leaf_eq g h f 2 2 (by decide) rfl, stat_eq]
  have e : pack (C.c + 1) C.m (C.D g h f) = pack (C.c + 1) C.m fun f' => C.dL g h f f' 0 + (C.dL g h f f' 1 + (C.dL g h f f' 2 + (sumG (fun φ => 3 * φ.o * φ.e * φ.A C.m h f') C.Lt + C.shift))) := rfl
  rw [e]; simp only [pack_add]; rfl

/-- For every type in the gap `g` the slack with itself plus `E z` is positive, or `X` holds; `z` is the digit of the table `y`. -/
noncomputable def diag (w y : Nat) (E : Nat → Nat) (X : Nat → Nat → Bool) (g : Nat) : Bool :=
  all4 (fun a b c p => bif Nat.blt (Nat.pow 2 C.c) (Nat.add (Nat.mod (Nat.div (Nat.add a.1 (Nat.add b.1 (Nat.add c.1 (C.stat g)))) (Nat.pow 2 (Nat.mul (Nat.succ C.c) p.1))) (Nat.pow 2 (Nat.succ C.c))) (E p.2)) then true else X p.1 p.2)
    C.m (C.leaf g g 0 0) (C.leaf g g 1 1) (C.leaf g g 2 2) (untabC w C.m 0 y)
theorem diag_sound {E0 : Nat} (hc : C.cap E0 = true) {w y g : Nat} {E : Nat → Nat} {X : Nat → Nat → Bool} (hk : C.diag w y E X g = true) (f : Nat → Nat) (hf : ∀ i, i < C.m → f i < 3) :
    (C.lam : Int) + C.P g f g f + 1 ≤ C.M * (cnt C.m g g f f : Int) + (E (dig w C.m y f) : Int) ∨ X (code C.m f) (dig w C.m y f) = true := by
  have h0 := all4_sound _ C.m _ _ _ _ hk f hf
  rw [look3_untabC w C.m 0 y f hf, C.row_eq] at h0
  have h1 := dig_pack (C.c + 1) C.m (C.D g g f) (C.D_local g g f) (fun f' => by have := C.D_lt hc g g f f'; omega) f hf
  rw [dig_eq _ _ _ _ hf] at h1
  have h2 : (bif Nat.blt (2 ^ C.c) (pack (C.c + 1) C.m (C.D g g f) / 2 ^ ((C.c + 1) * (0 + code C.m f)) % 2 ^ (C.c + 1) + E (dig w C.m y f)) then true else X (0 + code C.m f) (dig w C.m y f)) = true := h0
  rw [Nat.zero_add, h1, blt_eq] at h2
  by_cases c : 2 ^ C.c < C.D g g f f + E (dig w C.m y f)
  · left
    have h3 := C.D_int hc g g f f
    rw [cq_sum C.m g g f f hf] at h3
    have h4 : ((2 ^ C.c : Nat) : Int) = 2 ^ C.c := by simp
    rw [← h4] at h3
    omega
  · right
    rw [decide_eq_false c] at h2; exact h2

/-! ### The slacks of a fixed type -/
/-- digits of a row without the crossings -/
def DE (g h : Nat) (f f' : Nat → Nat) : Nat :=
  (C.dS g h f f' 0 + C.dT g h f f' 0) + ((C.dS g h f f' 1 + C.dT g h f f' 1) + ((C.dS g h f f' 2 + C.dT g h f f' 2) + (sumG (fun φ => 3 * φ.o * φ.e * φ.A C.m h f') C.Lt + C.shift)))
theorem D_DE (g h : Nat) (f f' : Nat → Nat) : C.D g h f f' = C.M * (cq C.m g h f f' 0 + (cq C.m g h f f' 1 + cq C.m g h f f' 2)) + C.DE g h f f' := by
  simp only [D, dL, DE, Nat.mul_add]; omega
theorem DE_int {E : Nat} (hc : C.cap E = true) (g h : Nat) (f f' : Nat → Nat) : (C.DE g h f f' : Int) = 2 ^ C.c - C.lam - C.P g f h f' := by
  have h1 := C.D_int hc g h f f'
  rw [D_DE, Int.natCast_add, Int.natCast_mul] at h1; omega
theorem DE_lt {E : Nat} (hc : C.cap E = true) (g h : Nat) (f f' : Nat → Nat) : C.DE g h f f' < 2 ^ (C.c + 1) := by
  have h1 := C.D_lt hc g h f f'
  rw [D_DE] at h1; omega
theorem DE_local (g h : Nat) (f : Nat → Nat) : Local C.m (C.DE g h f) := by
  intro f1 f2 e
  have hA : ∀ φ : Fn, φ.A C.m h f1 = φ.A C.m h f2 := fun φ => φ.A_congr C.m h e
  have ha : ∀ (φ : Fn) q, φ.a C.m h f1 q = φ.a C.m h f2 q := fun φ q => φ.a_congr C.m h e q
  simp only [DE, dS, dT, hA, ha]
/-- the row of `f` without the crossings -/
noncomputable def rowE (g h : Nat) (f : Nat → Nat) : Nat :=
  Nat.add (Nat.add (look C.m (C.tS g h 0) (part f 0)) (look C.m (C.tT g h 0) (part f 0))) (Nat.add (Nat.add (look C.m (C.tS g h 1) (part f 1)) (look C.m (C.tT g h 1) (part f 1)))
    (Nat.add (Nat.add (look C.m (C.tS g h 2) (part f 2)) (look C.m (C.tT g h 2) (part f 2))) (C.stat h)))
theorem rowE_eq (g h : Nat) (f : Nat → Nat) : C.rowE g h f = pack (C.c + 1) C.m (C.DE g h f) := by
  unfold rowE
  rw [look_tS C g h f 0 (by decide), look_tS C g h f 1 (by decide), look_tS C g h f 2 (by decide), look_tT C g h f 0, look_tT C g h f 1, look_tT C g h f 2, stat_eq]
  have e : pack (C.c + 1) C.m (C.DE g h f) = pack (C.c + 1) C.m fun f' => (C.dS g h f f' 0 + C.dT g h f f' 0) + ((C.dS g h f f' 1 + C.dT g h f f' 1) + ((C.dS g h f f' 2 + C.dT g h f f' 2) +
    (sumG (fun φ => 3 * φ.o * φ.e * φ.A C.m h f') C.Lt + C.shift))) := rfl
  rw [e]; simp only [pack_add]; rfl

/-- For the page function `f` in the gap `g` and every type in the gap `h` one of these holds: the slack plus `E z` is positive, the type is not `ok`, the two types are not compatible, or `X`.
`κ` is the crossing predicate, `z` the digit of the table `y`, `s z` and `t` are the numbers of self-crossings. -/
noncomputable def nearK (κ : Nat → Nat → Bool) (w y : Nat) (ok : Nat → Bool) (s E : Nat → Nat) (t : Nat) (X : Nat → Bool) (g h : Nat) (f : Nat → Nat) : Bool :=
  allDig 8 (Nat.succ C.c) w (fun c k e z => bif ok z then (bif Nat.ble (Nat.mul 2 k) (Nat.add t (s z)) then (bif Nat.blt (Nat.pow 2 C.c) (Nat.add (Nat.add (Nat.mul C.M k) e) (E z)) then true else X c) else true) else true)
    C.m 0 (rowC κ C.m 8 f C.m) (C.rowE g h f) y
theorem nearK_sound {E0 : Nat} (hc : C.cap E0 = true) (hm : C.m * C.m < 256) {κ : Nat → Nat → Bool} {w y : Nat} {ok : Nat → Bool} {s E : Nat → Nat} {t : Nat} {X : Nat → Bool} {g h : Nat} {f : Nat → Nat}
    (hk : C.nearK κ w y ok s E t X g h f = true) (hf : ∀ i, i < C.m → f i < 3) (f' : Nat → Nat) (hf' : ∀ i, i < C.m → f' i < 3)
    (h1 : ok (dig w C.m y f') = true) (h2 : 2 * cntK κ C.m f f' ≤ t + s (dig w C.m y f')) :
    (C.lam : Int) + C.P g f h f' + 1 ≤ C.M * (cntK κ C.m f f' : Int) + (E (dig w C.m y f') : Int) ∨ X (code C.m f') = true := by
  have h0 := allDig_sound _ _ _ _ C.m 0 _ _ _ hk f' hf'
  have d1 : dig 8 C.m (rowC κ C.m 8 f C.m) f' = cntK κ C.m f f' := by
    rw [rowC_eq κ C.m 8 f hf C.m (Nat.le_refl _)]
    exact dig_pack 8 C.m (cntK κ C.m f) (cntK_local κ C.m f) (fun f' => by have := cntK_le κ C.m f f'; show _ < 256; omega) f' hf'
  have d2 : dig (Nat.succ C.c) C.m (C.rowE g h f) f' = C.DE g h f f' := by
    rw [rowE_eq]; exact dig_pack (C.c + 1) C.m _ (C.DE_local g h f) (fun f' => C.DE_lt hc g h f f') f' hf'
  rw [d1, d2, Nat.zero_add] at h0
  have h3 : (bif ok (dig w C.m y f') then (bif Nat.ble (2 * cntK κ C.m f f') (t + s (dig w C.m y f')) then
      (bif Nat.blt (2 ^ C.c) (C.M * cntK κ C.m f f' + C.DE g h f f' + E (dig w C.m y f')) then true else X (code C.m f')) else true) else true) = true := h0
  rw [h1, ble_eq, decide_eq_true h2, blt_eq] at h3
  simp only [Bool.cond_true] at h3
  by_cases c : 2 ^ C.c < C.M * cntK κ C.m f f' + C.DE g h f f' + E (dig w C.m y f')
  · left
    have h4 := C.DE_int hc g h f f'
    have h5 : ((2 ^ C.c : Nat) : Int) = 2 ^ C.c := by simp
    rw [← h5] at h4
    have h6 : ((C.M * cntK κ C.m f f' : Nat) : Int) = C.M * (cntK κ C.m f f' : Int) := Int.natCast_mul _ _
    omega
  · right
    rw [decide_eq_false c] at h3; exact h3

/-- the same for a type and all types in the gap `h` -/
noncomputable def near (w : Nat) (lit : Nat → Nat) (ok : Nat → Bool) (s E : Nat → Nat) (t : Nat) (X : Nat → Nat → Bool) (x : Ty C.m) (h : Nat) : Bool :=
  and (bif Nat.ble x.g.val h then C.nearK (K x.g.val h) w (lit h) ok s E t (X h) x.g.val h x.fn else true)
    (bif Nat.ble h x.g.val then C.nearK (fun i j => K h x.g.val j i) w (lit h) ok s E t (X h) x.g.val h x.fn else true)
theorem near_sound {E0 : Nat} (hc : C.cap E0 = true) (hm : C.m * C.m < 256) {w : Nat} {lit : Nat → Nat} {ok : Nat → Bool} {s E : Nat → Nat} {t : Nat} {X : Nat → Nat → Bool} {x : Ty C.m} (y : Ty C.m)
    (hk : C.near w lit ok s E t X x y.g.val = true) (h1 : ok (dig w C.m (lit y.g.val) y.fn) = true) (h2 : 2 * Ty.co x y ≤ t + s (dig w C.m (lit y.g.val) y.fn)) :
    (C.lam : Int) + C.Q x y + 1 ≤ C.M * (Ty.co x y : Int) + (E (dig w C.m (lit y.g.val) y.fn) : Int) ∨ X y.g.val (code C.m y.fn) = true := by
  have hk' : ((bif Nat.ble x.g.val y.g.val then C.nearK (K x.g.val y.g.val) w (lit y.g.val) ok s E t (X y.g.val) x.g.val y.g.val x.fn else true) &&
    (bif Nat.ble y.g.val x.g.val then C.nearK (fun i j => K y.g.val x.g.val j i) w (lit y.g.val) ok s E t (X y.g.val) x.g.val y.g.val x.fn else true)) = true := hk
  rw [Bool.and_eq_true, ble_eq, ble_eq] at hk'
  have a : x.g.val ≤ y.g.val → Ty.co x y = cnt C.m x.g y.g x.fn y.fn →
      (C.lam : Int) + C.Q x y + 1 ≤ C.M * (Ty.co x y : Int) + (E (dig w C.m (lit y.g.val) y.fn) : Int) ∨ X y.g.val (code C.m y.fn) = true := by
    intro hl e
    have h3 := hk'.1
    rw [decide_eq_true hl, Bool.cond_true] at h3
    rw [e] at h2 ⊢
    exact C.nearK_sound hc hm h3 x.fn_lt y.fn y.fn_lt h1 h2
  have b : y.g.val ≤ x.g.val → Ty.co x y = cnt C.m y.g x.g y.fn x.fn →
      (C.lam : Int) + C.Q x y + 1 ≤ C.M * (Ty.co x y : Int) + (E (dig w C.m (lit y.g.val) y.fn) : Int) ∨ X y.g.val (code C.m y.fn) = true := by
    intro hl e
    have h3 := hk'.2
    rw [decide_eq_true hl, Bool.cond_true] at h3
    rw [cnt_left_order] at e
    rw [e] at h2 ⊢
    exact C.nearK_sound hc hm h3 x.fn_lt y.fn y.fn_lt h1 h2
  rcases Nat.lt_trichotomy x.g.val y.g.val with h | h | h
  · exact a (Nat.le_of_lt h) (by unfold Ty.co; rw [ite_eq_left h])
  · have n1 : ¬ x.g.val < y.g.val := by omega
    have n2 : ¬ y.g.val < x.g.val := by omega
    have e : Ty.co x y = min (cnt C.m x.g x.g x.fn y.fn) (cnt C.m x.g x.g y.fn x.fn) := by unfold Ty.co; rw [ite_eq_right n1, ite_eq_right n2]
    rcases Nat.le_total (cnt C.m x.g x.g x.fn y.fn) (cnt C.m x.g x.g y.fn x.fn) with h3 | h3
    · rw [Nat.min_eq_left h3] at e
      exact a (Nat.le_of_eq h) (by rw [e, h])
    · rw [Nat.min_eq_right h3] at e
      exact b (Nat.le_of_eq h.symm) (by rw [e, h])
  · exact b (Nat.le_of_lt h) (by unfold Ty.co; rw [ite_eq_right (Nat.not_lt_of_lt h), ite_eq_left h])
end Cert

/-! ### Lists of types -/
section
variable {m : Nat}
theorem ty_code (x : Ty m) : x = ⟨x.g, fun i => ⟨uncode (code m x.fn) i.val, uncode_lt _ i.val⟩⟩ := by
  obtain ⟨g, f⟩ := x
  show (⟨g, f⟩ : Ty m) = ⟨g, _⟩
  congr 1
  funext i
  apply Fin.ext
  show (f i).val = uncode (code m (Ty.fn ⟨g, f⟩)) i.val
  rw [uncode_code (Ty.fn_lt ⟨g, f⟩) i.val i.isLt]
  show _ = (if h : i.val < m then (f ⟨i.val, h⟩).val else 0)
  rw [dite_eq_left i.isLt]
theorem ty_ext {x y : Ty m} (h1 : x.g.val = y.g.val) (h2 : code m x.fn = code m y.fn) : x = y := by
  rw [ty_code x, ty_code y, Fin.ext h1, h2]
/-- the type with the gap `g` and the index `c` belongs to the list -/
def memT (L : List (Ty m)) (g c : Nat) : Bool := L.any fun t => and (Nat.beq t.g.val g) (Nat.beq (code m t.fn) c)
theorem memT_sound {L : List (Ty m)} {y : Ty m} (h : memT L y.g.val (code m y.fn) = true) : y ∈ L := by
  unfold memT at h
  rw [List.any_eq_true] at h
  obtain ⟨t, h1, h2⟩ := h
  have h3 : (Nat.beq t.g.val y.g.val && Nat.beq (code m t.fn) (code m y.fn)) = true := h2
  rw [Bool.and_eq_true] at h3
  rw [← ty_ext (Nat.eq_of_beq_eq_true h3.1) (Nat.eq_of_beq_eq_true h3.2)]; exact h1

/-- `R` consists of pairs `(y, z)`, where `z` belongs to `S` and replaces `y`. No number of crossings increases. -/
def okR (S : List (Ty m)) (R : List (Ty m × Ty m)) : Bool := R.all fun r => and (memT S r.2.g.val (code m r.2.fn)) (R.all fun r' => Nat.ble (Ty.co r.2 r'.2) (Ty.co r.1 r'.1))
theorem okR_sound {S : List (Ty m)} {R : List (Ty m × Ty m)} (h : okR S R = true) :
    ∃ ρ : Ty m → Ty m, ∀ y, y ∈ R.map Prod.fst → ρ y ∈ S ∧ ∀ z, z ∈ R.map Prod.fst → Ty.co (ρ y) (ρ z) ≤ Ty.co y z := by
  classical
  unfold okR at h
  rw [List.all_eq_true] at h
  refine ⟨fun y => if h : ∃ r, r ∈ R ∧ r.1 = y then (Classical.choose h).2 else y, ?_⟩
  have key : ∀ y, y ∈ R.map Prod.fst → ∃ r, r ∈ R ∧ r.1 = y ∧ (if h : ∃ r, r ∈ R ∧ r.1 = y then (Classical.choose h).2 else y) = r.2 := by
    intro y hy
    obtain ⟨r, h1, h2⟩ := List.mem_map.mp hy
    have hy' : ∃ r, r ∈ R ∧ r.1 = y := ⟨r, h1, h2⟩
    refine ⟨Classical.choose hy', (Classical.choose_spec hy').1, (Classical.choose_spec hy').2, ?_⟩
    rw [dite_eq_left hy']
  intro y hy
  obtain ⟨r, h1, h2, h3⟩ := key y hy
  have h4 := h r h1
  have h5 : (memT S r.2.g.val (code m r.2.fn) && R.all fun r' => Nat.ble (Ty.co r.2 r'.2) (Ty.co r.1 r'.1)) = true := h4
  rw [Bool.and_eq_true, List.all_eq_true] at h5
  refine ⟨?_, fun z hz => ?_⟩
  · show (if h : ∃ r, r ∈ R ∧ r.1 = y then (Classical.choose h).2 else y) ∈ S
    rw [h3]; exact memT_sound h5.1
  · obtain ⟨r', h1', h2', h3'⟩ := key z hz
    show Ty.co (if h : ∃ r, r ∈ R ∧ r.1 = y then (Classical.choose h).2 else y) (if h : ∃ r, r ∈ R ∧ r.1 = z then (Classical.choose h).2 else z) ≤ _
    rw [h3, h3', ← h2, ← h2']
    exact Nat.le_of_ble_eq_true (h5.2 r' h1')

/-- A quadratic form on the types of the list `L`, each given with a vector: if the numbers of crossings are at least `(μ + ∑ d u v) / c0`, then `c0` times the sum over all pairs of a list is at least `μ` times
the square of the number of elements in `L`. -/
def okF (L : List (Ty m × List Int)) (c0 μ : Nat) (ds : List Nat) : Bool := L.all fun p => L.all fun q => decide ((μ : Int) + form ds p.2 q.2 ≤ c0 * (Ty.co p.1 q.1 : Int))
theorem okF_sound {L : List (Ty m × List Int)} {c0 μ : Nat} {ds : List Nat} (h : okF L c0 μ ds = true) (T : List (Ty m)) :
    (μ : Int) * (PC.Ok.num (fun x => x ∈ L.map Prod.fst) T * PC.Ok.num (fun x => x ∈ L.map Prod.fst) T) ≤ c0 * dsum (fun x y : Ty m => (Ty.co x y : Int)) T := by
  classical
  unfold okF at h
  rw [List.all_eq_true] at h
  have key : ∀ x, x ∈ L.map Prod.fst → ∃ p, p ∈ L ∧ p.1 = x ∧ (if h : ∃ p, p ∈ L ∧ p.1 = x then (Classical.choose h).2 else []) = p.2 := by
    intro x hx
    obtain ⟨p, h1, h2⟩ := List.mem_map.mp hx
    have hx' : ∃ p, p ∈ L ∧ p.1 = x := ⟨p, h1, h2⟩
    exact ⟨Classical.choose hx', (Classical.choose_spec hx').1, (Classical.choose_spec hx').2, by rw [dite_eq_left hx']⟩
  refine num_form (fun x y => Int.natCast_nonneg _) c0 (Int.natCast_nonneg _) μ ds (fun x => if h : ∃ p, p ∈ L ∧ p.1 = x then (Classical.choose h).2 else []) (fun x => x ∈ L.map Prod.fst) (fun x hx => ?_) (fun x y hx hy => ?_) T
  · show (if h : ∃ p, p ∈ L ∧ p.1 = x then (Classical.choose h).2 else []) = []
    rw [dite_eq_right]
    rintro ⟨p, h1, h2⟩
    exact hx (List.mem_map.mpr ⟨p, h1, h2⟩)
  · obtain ⟨p, h1, h2, h3⟩ := key x hx
    obtain ⟨q, h1', h2', h3'⟩ := key y hy
    show (μ : Int) + form ds (if h : ∃ p, p ∈ L ∧ p.1 = x then (Classical.choose h).2 else []) (if h : ∃ p, p ∈ L ∧ p.1 = y then (Classical.choose h).2 else []) ≤ _
    rw [h3, h3', ← h2, ← h2']
    have h4 := h p h1
    rw [List.all_eq_true] at h4
    exact of_decide_eq_true (h4 q h1')
end
end BookCrossing.Check
