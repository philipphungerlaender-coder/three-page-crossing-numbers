import BookCrossing.Stable.Strict
import BookCrossing.Stable.Step
import BookCrossing.Stable.Data
/-!
# The patterns with equality

One evaluation in the kernel shows for `3 ^ 8` choices of the pages that the inequality of the certificate is strict, except for the pages in a list.
-/
namespace BookCrossing.Stable
open BookCrossing BookCrossing.Num BookCrossing.Flag

/-! ## Numbers with single digits -/
/-- 1 if the pages of the edges below `d` are the digits of `r` in base 3, otherwise 0 -/
def dlt : Nat → Nat → (Nat → Nat) → Nat
  | 0, _, _ => 1
  | d + 1, r, f => if f d = r / 3 ^ d then dlt d (r % 3 ^ d) f else 0
theorem dlt_upd (d' x : Nat) : ∀ (d r : Nat) (f : Nat → Nat), d ≤ d' → dlt d r (upd f d' x) = dlt d r f
  | 0, _, _, _ => rfl
  | d + 1, r, f, h => by
    have e : upd f d' x d = f d := by unfold upd; exact ite_eq_right (by omega)
    simp only [dlt, e, dlt_upd d' x d _ f (by omega)]
theorem dlt_le : ∀ (d r : Nat) (f : Nat → Nat), dlt d r f ≤ 1
  | 0, _, _ => Nat.le_refl _
  | d + 1, r, f => by
    simp only [dlt]
    split
    · exact dlt_le d _ f
    · exact Nat.zero_le _
theorem dlt_local (d r : Nat) {f f' : Nat → Nat} (h : ∀ i, i < d → f i = f' i) : dlt d r f = dlt d r f' := by
  induction d generalizing r with
  | zero => rfl
  | succ d ih => simp only [dlt, h d (by omega), ih (r % 3 ^ d) fun i hi => h i (by omega)]
/-- the number whose digits are the pages below `d` -/
def ix3 : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | d + 1, f => ix3 d f + f d * 3 ^ d
theorem ix3_lt : ∀ (d : Nat) (f : Nat → Nat), (∀ i, i < d → f i < 3) → ix3 d f < 3 ^ d
  | 0, _, _ => Nat.zero_lt_one
  | d + 1, f, h => by
    have h1 := ix3_lt d f fun i hi => h i (by omega)
    have h2 := h d (by omega)
    simp only [ix3, Nat.pow_succ]
    have : f d * 3 ^ d ≤ 2 * 3 ^ d := Nat.mul_le_mul_right _ (by omega)
    omega
theorem dlt_zero : ∀ (d r : Nat) (f : Nat → Nat), (∀ i, i < d → f i < 3) → r < 3 ^ d → ix3 d f ≠ r → dlt d r f = 0
  | 0, r, f, _, hr, h => by exact absurd (by simp only [ix3]; omega) h
  | d + 1, r, f, hf, hr, h => by
    simp only [dlt]
    split
    · rename_i e
      refine dlt_zero d (r % 3 ^ d) f (fun i hi => hf i (by omega)) (Nat.mod_lt _ (Nat.pow_pos (by decide))) fun k => h ?_
      simp only [ix3]
      rw [k, e, Nat.mul_comm]; exact Nat.mod_add_div r (3 ^ d)
    · rfl
theorem pack_zero (d : Nat) : pack 48 d (fun _ => 0) = 0 := by rw [pack_const, Nat.zero_mul]
theorem pack_dlt : ∀ (d r : Nat), r < 3 ^ d → pack 48 d (dlt d r) = 2 ^ (48 * r)
  | 0, r, h => by
    have : r = 0 := by omega
    subst this; rfl
  | d + 1, r, h => by
    have hd : 0 < 3 ^ d := Nat.pow_pos (by decide)
    have h1 := pack_dlt d (r % 3 ^ d) (Nat.mod_lt _ hd)
    have h2 : r / 3 ^ d < 3 := Nat.div_lt_of_lt_mul (by rw [Nat.pow_succ] at h; exact h)
    have key : ∀ x, pack 48 d (fun f => dlt (d + 1) r (upd f d x)) = if x = r / 3 ^ d then 2 ^ (48 * (r % 3 ^ d)) else 0 := by
      intro x
      by_cases e : x = r / 3 ^ d
      · rw [ite_eq_left e, ← h1]
        refine pack_congr fun f => ?_
        simp only [dlt, upd_self]
        rw [ite_eq_left e, dlt_upd d x d _ f (Nat.le_refl d)]
      · rw [ite_eq_right e, ← pack_zero d]
        refine pack_congr fun f => ?_
        simp only [dlt, upd_self]
        exact ite_eq_right e
    have e : r = r % 3 ^ d + 3 ^ d * (r / 3 ^ d) := (Nat.mod_add_div r (3 ^ d)).symm
    simp only [pack, key]
    generalize r / 3 ^ d = q at *
    generalize r % 3 ^ d = s at *
    have hW : W 48 d = 2 ^ (48 * 3 ^ d) := rfl
    have hq : q = 0 ∨ q = 1 ∨ q = 2 := by omega
    rcases hq with rfl | rfl | rfl
    · have : 48 * r = 48 * s := by omega
      rw [this]; simp
    · have : 48 * r = 48 * 3 ^ d + 48 * s := by omega
      rw [this, Nat.pow_add, hW]; simp
    · have : 48 * r = 48 * 3 ^ d + (48 * 3 ^ d + 48 * s) := by omega
      rw [this, Nat.pow_add, Nat.pow_add, hW]; simp

/-- number with digit 1 at every place in the list -/
def msk : List Nat → Nat
  | [] => 0
  | r :: L => Nat.add (Nat.pow 2 (Nat.mul 48 r)) (msk L)
def ms : List Nat → (Nat → Nat) → Nat
  | [], _ => 0
  | r :: L, f => dlt 8 r f + ms L f
theorem pack_ms : ∀ L : List Nat, (∀ r, r ∈ L → r < 6561) → pack 48 8 (ms L) = msk L
  | [], _ => pack_zero 8
  | r :: L, h => by
    show pack 48 8 (fun f => dlt 8 r f + ms L f) = 2 ^ (48 * r) + msk L
    rw [pack_add, pack_dlt 8 r (h r (List.mem_cons_self)), pack_ms L fun s hs => h s (List.mem_cons_of_mem _ hs)]
theorem ms_le : ∀ (L : List Nat) (f : Nat → Nat), ms L f ≤ L.length
  | [], _ => Nat.le_refl _
  | r :: L, f => by
    have h1 := dlt_le 8 r f
    have h2 := ms_le L f
    simp only [ms, List.length_cons]; omega
theorem ms_local (L : List Nat) {f f' : Nat → Nat} (h : ∀ i, i < 8 → f i = f' i) : ms L f = ms L f' := by
  induction L with
  | nil => rfl
  | cons r L ih => simp only [ms, dlt_local 8 r h, ih]
theorem ms_zero (f : Nat → Nat) (hf : ∀ i, i < 8 → f i < 3) : ∀ L : List Nat, (∀ r, r ∈ L → r < 6561) → ix3 8 f ∉ L → ms L f = 0
  | [], _, _ => rfl
  | r :: L, h, hn => by
    have h1 := dlt_zero 8 r f hf (h r (List.mem_cons_self)) fun e => hn (by rw [e]; exact List.mem_cons_self)
    have h2 := ms_zero f hf L (fun s hs => h s (List.mem_cons_of_mem _ hs)) fun hm => hn (List.mem_cons_of_mem _ hm)
    simp only [ms, h1, h2]

/-! ## The check -/
theorem H_bound2 {ι κ : Type} (x : ι → Nat) (y : κ → Nat) (c : ι → κ → Nat) (i0 i1 i2 : ι) (j0 j1 j2 j3 : κ) : -139680000000000 ≤ H x y c i0 i1 i2 j0 j1 j2 j3 ∧ H x y c i0 i1 i2 j0 j1 j2 j3 ≤ 139680000000000 := by
  have h := sym3_bound (fun i0 i1 i2 => sym4_bound (G_bound x y c i0 i1 i2) j0 j1 j2 j3) i0 i1 i2
  unfold H; omega
/-- all values of `H` are positive, except for the pages in the list `L` -/
noncomputable def okP (x y v : Nat → Nat) (L : List Nat) : Bool :=
  okN (Nat.mul (Nat.pow 2 47) (ones 48 8)) (Nat.sub (Nat.add (Nat.add (ZP x y v) (Nat.mul (Nat.pow 2 47) (ones 48 8))) (msk L)) (Nat.add (ZN x y v) (ones 48 8)))
theorem word_pos (x y : Nat → Nat) (hr : rOK x y = true) (a b c d : Nat) (ha : a < 3) (hb : b < 3) (hc : c < 3) (hd : d < 3) (L : List Nat) (hL : ∀ r, r ∈ L → r < 6561) (hl : L.length ≤ 100000)
    (h : okP x y (env a b c d) L = true) (f : Nat → Nat) (hf : ∀ i, i < 8 → f i < 3) (hn : ix3 8 f ∉ L) : 1 ≤ H x y (cf (mrg (env a b c d) f)) 0 1 2 0 1 2 3 := by
  have hv : ∀ i, env a b c d i < 3 := ent_lt (by intro i hi; simp only [List.mem_cons, List.not_mem_nil, or_false] at hi; omega)
  have hv0 : mrg (env a b c d) (fun _ => 0) = env a b c d := by
    funext i
    unfold mrg
    split
    · rename_i hi
      match i, hi with
      | 0, _ => rfl
      | 1, _ => rfl
      | 2, _ => rfl
      | 3, _ => rfl
      | 4, _ => rfl
      | 5, _ => rfl
      | 6, _ => rfl
      | 7, _ => rfl
    · rfl
  generalize env a b c d = v at *
  let D : (Nat → Nat) → Nat := fun f => Int.toNat (H x y (cf (mrg v f)) 0 1 2 0 1 2 3 + 140737488355327)
  have hD : ∀ f, ((D f : Nat) : Int) = H x y (cf (mrg v f)) 0 1 2 0 1 2 3 + 140737488355327 := fun f => Int.toNat_of_nonneg (by have := H_bound2 x y (cf (mrg v f)) 0 1 2 0 1 2 3; omega)
  have h2 : (2 : Nat) ^ 47 = 140737488355328 := by decide
  have h48 : (2 : Nat) ^ 48 = 281474976710656 := by decide
  have lt : ∀ f, D f + ms L f < 2 ^ 48 := by
    intro f
    have := H_bound2 x y (cf (mrg v f)) 0 1 2 0 1 2 3
    have e := hD f
    have e' := ms_le L f
    rw [h48]; omega
  have mrg_eq : ∀ f f' : Nat → Nat, (∀ i, i < 8 → f i = f' i) → mrg v f = mrg v f' := by
    intro f f' hff
    funext i
    unfold mrg
    split
    · rename_i hi; exact hff i hi
    · rfl
  have loc : Local 8 (fun f => D f + ms L f) := by
    intro f f' hff
    show Int.toNat _ + _ = Int.toNat _ + _
    rw [mrg_eq f f' hff, ms_local L hff]
  have e : ((pack 48 8 D : Nat) : Int) = (ZP x y v : Int) - (ZN x y v : Int) + ((Nat.mul (Nat.pow 2 47) (ones 48 8) : Nat) : Int) - (ones 48 8 : Int) := by
    rw [pack_eq_PS 8 D (Nat.le_refl 8)]
    have h1 := S_add v (fun f => H x y (cf f) 0 1 2 0 1 2 3) fun _ => 140737488355327
    rw [S_H x y v hv hr, S_const, S_eq] at h1
    have h3 : (fun f => ((D f : Nat) : Int)) = fun f => H x y (cf (mrg v f)) 0 1 2 0 1 2 3 + 140737488355327 := funext hD
    rw [h3]
    have h4 : ∀ o : Nat, (140737488355327 : Int) * Int.ofNat o = ((Nat.mul (Nat.pow 2 47) o : Nat) : Int) - (o : Int) := by
      intro o
      show (140737488355327 : Int) * (o : Int) = ((2 ^ 47 * o : Nat) : Int) - (o : Int)
      rw [h2, Int.natCast_mul]
      show (140737488355327 : Int) * (o : Int) = 140737488355328 * (o : Int) - (o : Int)
      omega
    have h6 : ∀ p : Int, p - (ZN x y v : Int) + ((Nat.mul (Nat.pow 2 47) (ones 48 8) : Nat) : Int) - (ones 48 8 : Int) = p - (ZN x y v : Int) + 140737488355327 * Int.ofNat (ones 48 8) := fun p => by rw [h4]; omega
    rw [h6, ← h1]
    have h5 := PS_arg (mrg v) (down 8) (fun f => H x y (cf f) 0 1 2 0 1 2 3 + 140737488355327) (fun _ => 0)
      (fun f e x he => by
        have := mem_down he
        funext i
        simp only [mrg, upd]
        by_cases e1 : i = e
        · subst e1; simp [this]
        · simp [e1])
      (fun f e he => by have := mem_down he; simp [mrg, this])
    rw [hv0] at h5
    exact h5
  have e1 : pack 48 8 (fun f => D f + ms L f) = pack 48 8 D + msk L := by rw [pack_add, pack_ms L hL]
  have e' : pack 48 8 (fun f => D f + ms L f) = Nat.sub (Nat.add (Nat.add (ZP x y v) (Nat.mul (Nat.pow 2 47) (ones 48 8))) (msk L)) (Nat.add (ZN x y v) (ones 48 8)) := by
    rw [e1]
    show _ = ZP x y v + Nat.mul (Nat.pow 2 47) (ones 48 8) + msk L - (ZN x y v + ones 48 8)
    generalize Nat.mul (Nat.pow 2 47) (ones 48 8) = o at *
    generalize ones 48 8 = o1 at *
    generalize ZP x y v = zp at *
    generalize ZN x y v = zn at *
    generalize msk L = mm at *
    generalize pack 48 8 D = pd at *
    omega
  unfold okP at h
  rw [← e'] at h
  have h7 := okN_48 loc lt h f hf
  have e2 := hD f
  have e3 := ms_zero f hf L hL hn
  have h8 : 2 ^ 47 ≤ D f + ms L f := h7
  rw [e3, h2] at h8
  omega

/-! ## Known patterns -/
noncomputable def row (D : List (List (List Nat))) (k pr : Nat) : List Nat := ix [] (ix [] D k) pr
def hit (l : List Nat) (r : Nat) : Bool := l.any fun z => Nat.beq (Nat.mod z 6561) r
/-- the pages of the edges `8, …, 11` are named in the order of their first occurrence -/
def nrmI (I : Nat) : Bool := Nat.blt I 531441 && (Nat.beq (up I 8) 0 && nrm [up I 9, up I 10, up I 11])
noncomputable def known2 (k I : Nat) : Bool := nrmI I && (!hit (row D3 k (Nat.div I 6561)) (Nat.mod I 6561) && !hit (row D4 k (Nat.div I 6561)) (Nat.mod I 6561))
noncomputable def known1 (k I : Nat) : Bool := known2 k I && !hit (row D2 k (Nat.div I 6561)) (Nat.mod I 6561)
noncomputable def known0 (k I : Nat) : Bool := known1 k I && !hit (row D1 k (Nat.div I 6561)) (Nat.mod I 6561)
/-- all patterns with equality for the cyclic order `k` and the pages `pr` -/
noncomputable def all4 (k pr : Nat) : List Nat := ((row D1 k pr ++ row D2 k pr) ++ (row D3 k pr ++ row D4 k pr)).map fun z => Nat.mod z 6561
end BookCrossing.Stable
