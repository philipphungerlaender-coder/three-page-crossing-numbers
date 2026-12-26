import BookCrossing.K6.Exact.Cost
import BookCrossing.K6.Exact.Pack
/-! The costs of one type with all 4374 types as one number. The definitions are written for evaluation by the kernel. -/
namespace BookCrossing.K6.Exact
set_option exponentiation.threshold 40000
open BookCrossing BookCrossing.Check BookCrossing.Cyclic
open BookCrossing.Num (K sumN sumN_congr)

/-! ### Definitions -/
def ONES : Nat := Nat.div (Nat.sub (Nat.pow 2 39366) 1) 511
def HI : Nat := Nat.mul 256 ONES
def FULL : Nat := Nat.sub (Nat.pow 2 39366) 1
def one1 : Nat := Nat.div (Nat.sub (Nat.pow 2 6561) 1) 511
def hi1 : Nat := Nat.mul 256 one1
def lo1 : Nat := Nat.sub (Nat.pow 2 6561) 1
/-- the crossing predicate for `m = 6` -/
def Xb (d i j : Nat) : Bool := K 0 d i (Nat.mod (Nat.add d j) 6)
/-- 1 at all indices of page functions with the value `q` at `j` -/
def ind (j q : Nat) : Nat :=
  Nat.mul (Nat.pow 2 (Nat.mul 9 (Nat.mul q (Nat.pow 3 j)))) (Nat.mul (Nat.div (Nat.sub (Nat.pow 2 (Nat.mul 9 (Nat.pow 3 j))) 1) 511) (Nat.div lo1 (Nat.sub (Nat.pow 2 (Nat.mul 9 (Nat.pow 3 (Nat.succ j)))) 1)))
noncomputable def sumTo (F : Nat → Nat) (n : Nat) : Nat := Nat.rec (motive := fun _ => Nat) 0 (fun i ih => Nat.add ih (F i)) n
/-- crossings of the edge to `i` on page `q`, for the distances 0, ..., 6 of the gaps -/
noncomputable def edge (i q : Nat) : Nat := sumTo (fun d => Nat.mul (Nat.pow 2 (Nat.mul 6561 d)) (sumTo (fun j => bif Xb d i j then ind j q else 0) 6)) 7
/-- evaluates `n` before `f` is applied -/
noncomputable def force {α : Type} (n : Nat) (f : Nat → α) : α := Nat.rec (motive := fun _ => α) (f 0) (fun m _ => f (Nat.succ m)) n
/-- crossings of the edges to `i`, `i + 1`, `i + 2`, whose pages are the ternary digits of `c` -/
noncomputable def edge3 (i c : Nat) : Nat :=
  Nat.add (Nat.add (force (Nat.mod c 3) (edge i)) (force (Nat.mod (Nat.div c 3) 3) (edge (Nat.add i 1)))) (force (Nat.div c 9) (edge (Nat.add i 2)))
noncomputable def base (c : Nat) : Nat := Nat.add (force (Nat.mod c 27) (edge3 0)) (force (Nat.div c 27) (edge3 3))
/-- minimum in every digit -/
noncomputable def minB (A Z : Nat) : Nat := Nat.xor Z (Nat.land (Nat.xor A Z) (Nat.mul 511 (Nat.shiftRight (Nat.land (Nat.sub (Nat.add Z hi1) A) hi1) 8)))
noncomputable def base1 (B : Nat) : Nat := Nat.add (Nat.sub (Nat.land B FULL) (Nat.land B lo1)) (minB (Nat.land B lo1) (Nat.shiftRight B 39366))
/-- rotation by `g` gaps -/
noncomputable def rot (R g : Nat) : Nat := Nat.add (Nat.land (Nat.shiftLeft R (Nat.mul 6561 g)) FULL) (Nat.shiftRight R (Nat.sub 39366 (Nat.mul 6561 g)))
noncomputable def row0 (c : Nat) : Nat := base1 (base c)
/-- the costs of `t` with all types -/
noncomputable def row (t : Nat) : Nat := force (Nat.mod t 729) fun c => force (Nat.div t 729) fun g => bif Nat.beq g 0 then row0 c else rot (row0 c) g

/-! ### Correctness -/
theorem force_eq {α : Type} (n : Nat) (f : Nat → α) : force n f = f n := by cases n <;> rfl
theorem sumTo_eq (F : Nat → Nat) : ∀ n, sumTo F n = sumN n F
  | 0 => rfl
  | n + 1 => by show sumTo F n + F n = sumN n F + F n; rw [sumTo_eq F n]
theorem ones_eq (n : Nat) : Nat.div (Nat.sub (Nat.pow 2 (9 * n)) 1) 511 = pk n fun _ => 1 := by
  have h := pk_ones n
  rw [n_div, n_sub, n_pow, show 2 ^ (9 * n) - 1 = 511 * pk n fun _ => 1 by omega]; exact Nat.mul_div_cancel_left _ (by decide)
theorem lit1 : 39366 = 9 * 4374 := rfl
theorem lit2 : 6561 = 9 * 729 := rfl
theorem ONES_eq : ONES = pk 4374 fun _ => 1 := by unfold ONES; rw [lit1]; exact ones_eq 4374
theorem HI_eq : HI = pk 4374 fun _ => 256 := by unfold HI; rw [n_mul, ONES_eq, ← pk_smul]
theorem one1_eq : one1 = pk 729 fun _ => 1 := by unfold one1; rw [lit2]; exact ones_eq 729
theorem hi1_eq : hi1 = pk 729 fun _ => 256 := by unfold hi1; rw [n_mul, one1_eq, ← pk_smul]
theorem and_mask (x n : Nat) : Nat.land x (Nat.sub (Nat.pow 2 n) 1) = x % 2 ^ n := Nat.and_two_pow_sub_one_eq_mod x n
theorem and_FULL (x : Nat) : Nat.land x FULL = x % 2 ^ (9 * 4374) := by unfold FULL; rw [lit1]; exact and_mask x _
theorem and_lo1 (x : Nat) : Nat.land x lo1 = x % 2 ^ (9 * 729) := by unfold lo1; rw [lit2]; exact and_mask x _
attribute [irreducible] ONES HI FULL one1 hi1 lo1

/-- evaluation of `pk` from the last digit to the first one -/
noncomputable def hor (F : Nat → Nat) (n : Nat) : Nat → Nat := Nat.rec (motive := fun _ => Nat → Nat) (fun a => a) (fun i ih a => force (Nat.add (Nat.mul a 512) (F i)) ih) n
theorem hor_eq (F : Nat → Nat) : ∀ n a, hor F n a = 2 ^ (9 * n) * a + pk n F
  | 0, a => by rw [pk_nil]; show a = 1 * a + 0; omega
  | n + 1, a => by
    show force (a * 512 + F n) (hor F n) = _
    rw [force_eq, hor_eq F n, Nat.mul_add 9, Nat.pow_add, pk_succ]; grind
/-- 1 if the page function `s` has the value `q` at `j` -/
def one (j q s : Nat) : Nat := bif Nat.beq (uncode s j) q then 1 else 0
theorem ind_check : ∀ j, j < 6 → ∀ q, q < 3 → Nat.beq (hor (one j q) 729 0) (ind j q) = true := by decide +kernel
theorem ind_eq {j q : Nat} (hj : j < 6) (hq : q < 3) : ind j q = pk 729 (one j q) := by
  have h := Nat.eq_of_beq_eq_true (ind_check j hj q hq)
  rw [hor_eq] at h; omega

theorem sum_pk (P : Nat → Bool) (F : Nat → Nat → Nat) (n : Nat) : ∀ m, sumN m (fun j => bif P j then pk n (F j) else 0) = pk n fun s => sumN m fun j => bif P j then F j s else 0
  | 0 => (pk_zero n).symm
  | m + 1 => by
    show sumN m (fun j => bif P j then pk n (F j) else 0) + (bif P m then pk n (F m) else 0) = pk n fun s => sumN m (fun j => bif P j then F j s else 0) + (bif P m then F m s else 0)
    rw [sum_pk P F n m, pk_add]
    cases P m
    · simp only [Bool.cond_false]; rw [pk_zero]
    · simp only [Bool.cond_true]
theorem blocks_pk (w v : Nat) (hv : v = 9 * w) (hw : 0 < w) (G : Nat → Nat → Nat) : ∀ n, sumN n (fun d => 2 ^ (v * d) * pk w (G d)) = pk (w * n) fun k => G (k / w) (k % w)
  | 0 => (pk_nil _).symm
  | n + 1 => by
    show sumN n (fun d => 2 ^ (v * d) * pk w (G d)) + 2 ^ (v * n) * pk w (G n) = _
    rw [blocks_pk w v hv hw G n, Nat.mul_add w, Nat.mul_one, pk_append]
    have e1 : 9 * (w * n) = v * n := by rw [hv, Nat.mul_assoc]
    have e2 : pk w (fun i => G ((w * n + i) / w) ((w * n + i) % w)) = pk w (G n) := by
      apply pk_congr; intro i hi
      rw [Nat.mul_add_div hw, Nat.div_eq_of_lt hi, Nat.add_zero, Nat.mul_add_mod, Nat.mod_eq_of_lt hi]
    rw [e1, e2]

/-- crossings of the edge to `i` -/
def E (i c k : Nat) : Nat := sumN 6 fun j => bif (uncode c i == uncode (k % 729) j) && X 6 (k / 729) i j then 1 else 0
theorem edge_eq (i c : Nat) : edge i (uncode c i) = pk 5103 (E i c) := by
  have hq : uncode c i < 3 := uncode_lt c i
  have h1 : edge i (uncode c i) = sumN 7 fun d => 2 ^ (6561 * d) * pk 729 fun s => sumN 6 fun j => bif Xb d i j then one j (uncode c i) s else 0 := by
    unfold edge
    rw [sumTo_eq]
    apply sumN_congr; intro d _
    rw [n_mul, n_pow, n_mul, sumTo_eq, ← sum_pk, sumN_congr fun j hj => by rw [ind_eq hj hq]]
  rw [h1, blocks_pk 729 6561 rfl (by decide) fun d s => sumN 6 fun j => bif Xb d i j then one j (uncode c i) s else 0]
  apply pk_congr; intro k _
  apply sumN_congr; intro j _
  show (bif X 6 (k / 729) i j then (bif Nat.beq (uncode (k % 729) j) (uncode c i) then 1 else 0) else 0) = _
  rw [show Nat.beq (uncode (k % 729) j) (uncode c i) = (uncode c i == uncode (k % 729) j) from by
    rw [beq_eq, Bool.eq_iff_iff, decide_eq_true_iff, beq_iff_eq]; exact eq_comm]
  cases X 6 (k / 729) i j <;> cases uncode c i == uncode (k % 729) j <;> rfl

theorem base_eq (c : Nat) (hc : c < 729) : base c = pk 5103 fun k => crel 6 (k / 729) (uncode c) (uncode (k % 729)) := by
  have d0 : c % 27 % 3 = uncode c 0 := by show _ = c / 1 % 3; omega
  have d1 : c % 27 / 3 % 3 = uncode c 1 := by show _ = c / 3 % 3; omega
  have d2 : c % 27 / 9 = uncode c 2 := by show _ = c / 9 % 3; omega
  have d3 : c / 27 % 3 = uncode c 3 := rfl
  have d4 : c / 27 / 3 % 3 = uncode c 4 := by show _ = c / 81 % 3; omega
  have d5 : c / 27 / 9 = uncode c 5 := by show _ = c / 243 % 3; omega
  have h1 : base c = ((edge 0 (uncode c 0) + edge 1 (uncode c 1)) + edge 2 (uncode c 2)) + ((edge 3 (uncode c 3) + edge 4 (uncode c 4)) + edge 5 (uncode c 5)) := by
    show force (c % 27) (edge3 0) + force (c / 27) (edge3 3) = _
    rw [force_eq, force_eq]
    show ((force (c % 27 % 3) (edge 0) + force (c % 27 / 3 % 3) (edge 1)) + force (c % 27 / 9) (edge 2)) + ((force (c / 27 % 3) (edge 3) + force (c / 27 / 3 % 3) (edge 4)) + force (c / 27 / 9) (edge 5)) = _
    simp only [force_eq, d0, d1, d2, d3, d4, d5]
  rw [h1, edge_eq 0 c, edge_eq 1 c, edge_eq 2 c, edge_eq 3 c, edge_eq 4 c, edge_eq 5 c,
    ← pk_add, ← pk_add, ← pk_add, ← pk_add, ← pk_add]
  apply pk_congr; intro k _
  show _ = 0 + E 0 c k + E 1 c k + E 2 c k + E 3 c k + E 4 c k + E 5 c k
  omega

theorem pk_sub {n : Nat} {F G : Nat → Nat} (h : ∀ i, i < n → G i ≤ F i) : pk n F - pk n G = pk n fun i => F i - G i := by
  have e : pk n F = pk n (fun i => F i - G i) + pk n G := by
    rw [← pk_add]; apply pk_congr; intro i hi; have := h i hi; omega
  rw [e, Nat.add_sub_cancel]
theorem and256 : ∀ x, x < 512 → x &&& 256 = 256 * (if 256 ≤ x then 1 else 0) := by decide +kernel
theorem minB_eq {a z : Nat → Nat} (ha : ∀ i, i < 729 → a i < 256) (hz : ∀ i, i < 729 → z i < 256) : minB (pk 729 a) (pk 729 z) = pk 729 fun i => min (a i) (z i) := by
  have l : ∀ i, i < 729 → a i < 512 := fun i hi => Nat.lt_trans (ha i hi) (by decide)
  have l' : ∀ i, i < 729 → z i < 512 := fun i hi => Nat.lt_trans (hz i hi) (by decide)
  have h1 : Nat.land (Nat.sub (Nat.add (pk 729 z) hi1) (pk 729 a)) hi1 = 256 * pk 729 fun i => if a i ≤ z i then 1 else 0 := by
    rw [n_land, n_sub, n_add, hi1_eq, ← pk_add, pk_sub fun i hi => by have := ha i hi; omega, pk_and (fun i hi => by have := ha i hi; have := hz i hi; omega) (fun _ _ => by decide), ← pk_smul]
    apply pk_congr; intro i hi
    have h2 := ha i hi; have h3 := hz i hi
    show (z i + 256 - a i) &&& 256 = 256 * (if a i ≤ z i then 1 else 0)
    rw [and256 _ (by omega)]
    by_cases c : a i ≤ z i
    · rw [ite_eq_left c, ite_eq_left (by omega)]
    · rw [ite_eq_right c, ite_eq_right (by omega)]
  have h2 : Nat.shiftRight (256 * pk 729 fun i => if a i ≤ z i then 1 else 0) 8 = pk 729 fun i => if a i ≤ z i then 1 else 0 := by
    rw [n_shr]; exact Nat.mul_div_cancel_left _ (by decide)
  unfold minB
  rw [h1, h2, n_xor, n_land, n_xor, n_mul]
  have b1 : ∀ i, i < 729 → a i ^^^ z i < 512 := fun i hi => Nat.xor_lt_two_pow (n := 9) (l i hi) (l' i hi)
  have b2 : ∀ i, i < 729 → 511 * (if a i ≤ z i then 1 else 0) < 512 := fun i _ => by split <;> decide
  rw [← pk_smul, pk_xor l l', pk_and b1 b2, pk_xor l' (fun i hi => Nat.and_lt_two_pow (n := 9) _ (b2 i hi))]
  apply pk_congr; intro i hi
  by_cases c : a i ≤ z i
  · rw [ite_eq_left c, Nat.min_eq_left c, Nat.mul_one, show (a i ^^^ z i) &&& 511 = a i ^^^ z i from by
      rw [show (511 : Nat) = 2 ^ 9 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]; exact Nat.mod_eq_of_lt (b1 i hi)]
    rw [Nat.xor_comm (a i), ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]
  · rw [ite_eq_right c, Nat.min_eq_right (by omega), Nat.mul_zero, Nat.and_zero, Nat.xor_zero]

theorem crel6_le (d : Nat) (hd : d < 7) (f f' : Nat → Nat) : crel 6 d f f' ≤ 15 := by
  rcases Nat.lt_or_ge d 6 with h | h
  · exact crel_le15 h f f'
  · rw [show d = 6 by omega, crel_rev]; exact crel_le15 (by decide) _ _
theorem row0_eq (c : Nat) (hc : c < 729) : row0 c = pk 4374 fun k => cst (k / 729) c (k % 729) := by
  let G : Nat → Nat := fun k => crel 6 (k / 729) (uncode c) (uncode (k % 729))
  have hG : ∀ k, k < 5103 → G k < 256 := fun k hk => Nat.lt_of_le_of_lt (crel6_le (k / 729) (by omega) _ _) (by decide)
  have hB : base c = pk (4374 + 729) G := base_eq c hc
  have h1 : Nat.land (base c) FULL = pk 4374 G := by
    rw [and_FULL, hB]; exact pk_mod fun i hi => Nat.lt_trans (hG i (by omega)) (by decide)
  have h2 : Nat.land (base c) lo1 = pk 729 G := by
    rw [and_lo1, hB]
    exact pk_mod (a := 729) (b := 4374) fun i hi => Nat.lt_trans (hG i (by omega)) (by decide)
  have h3 : Nat.shiftRight (base c) 39366 = pk 729 fun i => G (4374 + i) := by
    rw [n_shr, lit1, hB]; exact pk_div fun i hi => Nat.lt_trans (hG i (by omega)) (by decide)
  have h4 : row0 c = pk 4374 G - pk 729 G + pk 729 fun i => min (G i) (G (4374 + i)) := by
    unfold row0 base1
    rw [h1, h2, h3, n_add, n_sub, minB_eq (fun i hi => hG i (by omega)) (fun i hi => hG _ (by omega))]
  have h5 : pk 4374 G = pk 729 G + 2 ^ (9 * 729) * pk 3645 fun i => G (729 + i) := pk_append G 729 3645
  have h6 : (pk 4374 fun k => cst (k / 729) c (k % 729)) = (pk 729 fun k => cst (k / 729) c (k % 729)) + 2 ^ (9 * 729) * pk 3645 fun i => cst ((729 + i) / 729) c ((729 + i) % 729) :=
    pk_append (fun k => cst (k / 729) c (k % 729)) 729 3645
  have h7 : (pk 3645 fun i => cst ((729 + i) / 729) c ((729 + i) % 729)) = pk 3645 fun i => G (729 + i) := by
    apply pk_congr; intro i _
    unfold cst; rw [ite_eq_right (by omega)]
  have h8 : (pk 729 fun k => cst (k / 729) c (k % 729)) = pk 729 fun i => min (G i) (G (4374 + i)) := by
    apply pk_congr; intro i hi
    have e1 : i / 729 = 0 := by omega
    have e2 : (4374 + i) / 729 = 6 := by omega
    have e3 : (4374 + i) % 729 = i % 729 := by omega
    show cst (i / 729) c (i % 729) = min (crel 6 (i / 729) (uncode c) (uncode (i % 729))) (crel 6 ((4374 + i) / 729) (uncode c) (uncode ((4374 + i) % 729)))
    unfold cst ordc; rw [e1, e2, e3, ite_eq_left rfl, crel_rev]
  rw [h4, h5, h6, h7, h8]; omega

theorem rot_eq {F : Nat → Nat} (hF : ∀ i, i < 4374 → F i < 512) {g : Nat} (hg : g < 6) :
    rot (pk 4374 F) g = pk 4374 fun k => if k < 729 * g then F (4374 - 729 * g + k) else F (k - 729 * g) := by
  obtain ⟨a, b, ha, hab⟩ : ∃ a b, a = 729 * g ∧ a + b = 4374 := ⟨729 * g, 4374 - 729 * g, rfl, by omega⟩
  have h1 : Nat.land (Nat.shiftLeft (pk 4374 F) (Nat.mul 6561 g)) FULL = 2 ^ (9 * a) * pk b F := by
    rw [and_FULL, n_shl, n_mul, show 6561 * g = 9 * a by omega, ← hab, Nat.mul_add 9, Nat.pow_add, Nat.mul_comm (pk (a + b) F), Nat.mul_mod_mul_left, Nat.add_comm a b,
      pk_mod fun i hi => hF i (by omega)]
  have h2 : Nat.shiftRight (pk 4374 F) (Nat.sub 39366 (Nat.mul 6561 g)) = pk a fun i => F (b + i) := by
    rw [n_shr, n_sub, n_mul, show 39366 - 6561 * g = 9 * b by omega, ← hab, Nat.add_comm a b, pk_div fun i hi => hF i (by omega)]
  unfold rot
  have h3 : (pk 4374 fun k => if k < 729 * g then F (4374 - 729 * g + k) else F (k - 729 * g)) = pk (a + b) fun k => if k < 729 * g then F (4374 - 729 * g + k) else F (k - 729 * g) := by rw [hab]
  rw [n_add, h1, h2, h3, pk_append, Nat.add_comm]
  congr 1
  · apply pk_congr; intro i hi
    show _ = if i < 729 * g then _ else _
    rw [ite_eq_left (by omega)]; congr 1; omega
  · congr 1
    apply pk_congr; intro i hi
    show _ = if a + i < 729 * g then _ else _
    rw [ite_eq_right (by omega)]; congr 1; omega

theorem row_eq (t : Nat) (ht : t < 4374) : row t = pk 4374 (D t) := by
  have hc : t % 729 < 729 := Nat.mod_lt _ (by decide)
  show force (t % 729) (fun c => force (t / 729) fun g => bif Nat.beq g 0 then row0 c else rot (row0 c) g) = _
  rw [force_eq, force_eq, row0_eq _ hc]
  have hg : t / 729 < 6 := by omega
  have gt : gap t = t / 729 := by unfold gap; omega
  by_cases h : t / 729 = 0
  · rw [h]
    show (pk 4374 fun k => cst (k / 729) (t % 729) (k % 729)) = _
    apply pk_congr; intro s hs
    have gs : gap s = s / 729 := by unfold gap; omega
    unfold D; rw [gt, gs, h]
    show cst (s / 729) (t % 729) (s % 729) = cst ((s / 729 + 6 - 0) % 6) (t % 729) (s % 729)
    congr 1; omega
  · rw [show Nat.beq (t / 729) 0 = false from by rw [beq_eq]; exact decide_eq_false h, Bool.cond_false,
      rot_eq (fun i hi => Nat.lt_of_le_of_lt (cst_le (by omega) _ _) (by decide)) hg]
    apply pk_congr; intro s hs
    have gs : gap s = s / 729 := by unfold gap; omega
    unfold D; rw [gt, gs]
    show _ = cst ((s / 729 + 6 - t / 729) % 6) (t % 729) (s % 729)
    by_cases c : s < 729 * (t / 729)
    · rw [ite_eq_left c]; congr 1 <;> omega
    · rw [ite_eq_right c]; congr 1 <;> omega
end BookCrossing.K6.Exact
