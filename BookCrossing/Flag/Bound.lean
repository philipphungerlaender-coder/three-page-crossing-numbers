import BookCrossing.Flag.Word
/-! Bounds for the digits, and the inequality for all pages of the free edges. -/
namespace BookCrossing.Flag
open BookCrossing BookCrossing.Num

theorem tb6_len (w : Bool) (a b c d e : Nat) : (tb6 (tab1 w) a b c d e).length ≤ 16 := tab1_len' w _ _
theorem sel_len {z : Bool} {T : List (List Nat)} {m : Nat} (h : T.length ≤ m) : (sel z T).length ≤ m := by
  cases z
  · exact Nat.zero_le _
  · exact h
theorem t0_bound (x y u v c d : Nat) : 0 ≤ t0 x y u v c d ∧ t0 x y u v c d ≤ 1 := by
  unfold t0
  cases ((cyc x u y != cyc x v y) && Nat.beq c d) <;> simp
theorem bs_bound {f : Bool → Int} {M : Int} (h : ∀ b, -M ≤ f b ∧ f b ≤ M) : -(2 * M) ≤ bs f ∧ bs f ≤ 2 * M := by
  have h1 := h false
  have h2 := h true
  simp only [bs]; omega
theorem sym3_bound {α : Type} {f : α → α → α → Int} {M : Int} (h : ∀ u v w, -M ≤ f u v w ∧ f u v w ≤ M) (a b c : α) : -(6 * M) ≤ sym3 f a b c ∧ sym3 f a b c ≤ 6 * M := by
  have h1 := h a b c
  have h2 := h a c b
  have h3 := h b a c
  have h4 := h b c a
  have h5 := h c a b
  have h6 := h c b a
  simp only [sym3]; omega
theorem sym4_bound {α : Type} {f : α → α → α → α → Int} {M : Int} (h : ∀ u v w z, -M ≤ f u v w z ∧ f u v w z ≤ M) (a b c d : α) : -(24 * M) ≤ sym4 f a b c d ∧ sym4 f a b c d ≤ 24 * M := by
  have h1 := sym3_bound (h a) b c d
  have h2 := sym3_bound (h b) a c d
  have h3 := sym3_bound (h c) a b d
  have h4 := sym3_bound (h d) a b c
  simp only [sym4]; omega
section
variable {ι κ : Type} (x : ι → Nat) (y : κ → Nat) (c : ι → κ → Nat)
theorem T1_bound (w o : Bool) (i0 i1 i2 : ι) (j0 j1 j2 j3 : κ) : -34359738368 ≤ T1 x y c w o i0 i1 i2 j0 j1 j2 j3 ∧ T1 x y c w o i0 i1 i2 j0 j1 j2 j3 ≤ 34359738368 := by
  unfold T1 t1
  generalize (bif w then y j0 else x i2) = r2
  generalize (bif w then x i2 else y j0) = r3
  cases srt o (x i0) (x i1) r2 r3 (y j1)
  · simp
  · simp only [Bool.cond_true]
    refine ⟨?_, ?_⟩
    · exact Int.add_le_add (sq3_bound (tb6_len w _ _ _ _ _) _ _ _ _ _ _ _ _ _).1 (sq3_bound (sel_len (tb6_len w _ _ _ _ _)) _ _ _ _ _ _ _ _ _).1
    · exact Int.add_le_add (sq3_bound (tb6_len w _ _ _ _ _) _ _ _ _ _ _ _ _ _).2 (sq3_bound (sel_len (tb6_len w _ _ _ _ _)) _ _ _ _ _ _ _ _ _).2
theorem T2_bound (o : Bool) (i0 i1 i2 : ι) (j0 j1 j2 j3 : κ) : -85899345920 ≤ T2 x y c o i0 i1 i2 j0 j1 j2 j3 ∧ T2 x y c o i0 i1 i2 j0 j1 j2 j3 ≤ 85899345920 := by
  unfold T2 t2
  cases srt o (x i0) (y j0) (y j1) (y j2) (y j3)
  · simp
  · simp only [Bool.cond_true]
    refine ⟨?_, ?_⟩
    · exact Int.add_le_add (sq4_bound (gl_len tab2_len _) _ _ _ _ _ _ _ _ _ _ _).1 (sq4_bound (sel_len (gl_len tab2_len _)) _ _ _ _ _ _ _ _ _ _ _).1
    · exact Int.add_le_add (sq4_bound (gl_len tab2_len _) _ _ _ _ _ _ _ _ _ _ _).2 (sq4_bound (sel_len (gl_len tab2_len _)) _ _ _ _ _ _ _ _ _ _ _).2
theorem T3_bound (o : Bool) (i0 i1 i2 : ι) (j0 j1 j2 j3 : κ) : -214748364800 ≤ T3 x y c o i0 i1 i2 j0 j1 j2 j3 ∧ T3 x y c o i0 i1 i2 j0 j1 j2 j3 ≤ 214748364800 := by
  unfold T3 t3
  cases cy o (x i0) (y j0) (y j1)
  · simp
  · simp only [Bool.cond_true]
    refine ⟨?_, ?_⟩
    · exact Int.add_le_add (sq4_bound (gl_len tab3_len _) _ _ _ _ _ _ _ _ _ _ _).1 (sq4_bound (sel_len (gl_len tab3_len _)) _ _ _ _ _ _ _ _ _ _ _).1
    · exact Int.add_le_add (sq4_bound (gl_len tab3_len _) _ _ _ _ _ _ _ _ _ _ _).2 (sq4_bound (sel_len (gl_len tab3_len _)) _ _ _ _ _ _ _ _ _ _ _).2
theorem cAB : cA ≤ 100000000000 ∧ cB ≤ 100000000000 := by decide
theorem cPQ : cP ≤ 10000000000 ∧ cQ ≤ 10000000000 := by decide
/-- a number between 0 and 1 times a natural number -/
theorem mul01 (r : Nat) {t : Int} (h : 0 ≤ t ∧ t ≤ 1) : 0 ≤ (r : Int) * t ∧ (r : Int) * t ≤ r := by
  rcases (by omega : t = 0 ∨ t = 1) with e | e <;> rw [e] <;> omega
theorem E0_bound (i0 i1 : ι) (j0 j1 : κ) : -20000000000 ≤ E0 x y c i0 i1 j0 j1 ∧ E0 x y c i0 i1 j0 j1 ≤ cA := by
  have h0 := mul01 cA (t := T0 x y c i0 i1 j0 j1) (t0_bound (x i0) (y j0) (x i1) (y j1) (c i0 j0) (c i1 j1))
  have h1 := mul01 cP (t := Pa c i0 j0 j1) (t0_bound 0 2 1 3 (c i0 j0) (c i0 j1))
  have h2 := mul01 cQ (t := Pb c i0 i1 j0) (t0_bound 0 2 1 3 (c i0 j0) (c i1 j0))
  have e := cPQ
  unfold E0
  omega
/-- crude bounds; they only have to be smaller than `2 ^ 47 / 144` -/
theorem G_bound (i0 i1 i2 : ι) (j0 j1 j2 j3 : κ) : -900000000000 ≤ G x y c i0 i1 i2 j0 j1 j2 j3 ∧ G x y c i0 i1 i2 j0 j1 j2 j3 ≤ 900000000000 := by
  have h0 := E0_bound x y c i0 i1 j0 j1
  have h1 := bs_bound fun w => bs_bound fun o => T1_bound x y c w o i0 i1 i2 j0 j1 j2 j3
  have h2 := bs_bound fun o => T2_bound x y c o i0 i1 i2 j0 j1 j2 j3
  have h3 := bs_bound fun o => T3_bound x y c o i0 i1 i2 j0 j1 j2 j3
  have eA := cAB.1
  have eB := cAB.2
  unfold G
  omega
theorem H_bound (i0 i1 i2 : ι) (j0 j1 j2 j3 : κ) : -140737488355328 ≤ H x y c i0 i1 i2 j0 j1 j2 j3 ∧ H x y c i0 i1 i2 j0 j1 j2 j3 < 140737488355328 := by
  have h := sym3_bound (fun i0 i1 i2 => sym4_bound (G_bound x y c i0 i1 i2) j0 j1 j2 j3) i0 i1 i2
  unfold H; omega
/-- `H` only depends on the pages of the twelve edges -/
theorem H_pages (c' : ι → κ → Nat) (i0 i1 i2 : ι) (j0 j1 j2 j3 : κ) (h : ∀ i j, (i = i0 ∨ i = i1 ∨ i = i2) → (j = j0 ∨ j = j1 ∨ j = j2 ∨ j = j3) → c i j = c' i j) :
    H x y c i0 i1 i2 j0 j1 j2 j3 = H x y c' i0 i1 i2 j0 j1 j2 j3 := by
  unfold H
  refine sym3_congr (P := fun i => i = i0 ∨ i = i1 ∨ i = i2) ?_ (by simp) (by simp) (by simp)
  intro k0 k1 k2 h0 h1 h2
  refine sym4_congr (P := fun j => j = j0 ∨ j = j1 ∨ j = j2 ∨ j = j3) ?_ (by simp) (by simp) (by simp) (by simp)
  intro l0 l1 l2 l3 g0 g1 g2 g3
  unfold G E0 T0 Pa Pb T1 T2 T3
  simp only [h _ _ h0 g0, h _ _ h0 g1, h _ _ h0 g2, h _ _ h0 g3, h _ _ h1 g0, h _ _ h1 g1, h _ _ h1 g2, h _ _ h1 g3, h _ _ h2 g0, h _ _ h2 g1, h _ _ h2 g2, h _ _ h2 g3]
end

theorem okN_48 {d : Nat} {F : (Nat → Nat) → Nat} (lF : Local d F) (hF : ∀ f, F f < 2 ^ 48)
    (h : okN (Nat.mul (Nat.pow 2 47) (ones 48 d)) (pack 48 d F) = true) (f : Nat → Nat) (hf : ∀ i, i < d → f i < 3) : 2 ^ 47 ≤ F f :=
  okN_one (c := 47) lF hF h f hf

/-- the pages `f` with the values `v` for the edges `8, …, 11` -/
def mrg (v f : Nat → Nat) : Nat → Nat := fun i => if i < 8 then f i else v i
theorem ent_lt {L : List Nat} (h : ∀ a, a ∈ L → a < 3) : ∀ e, ent L e < 3 := by
  induction L with
  | nil => intro e; show 0 < 3; decide
  | cons a L ih =>
    intro e
    cases e with
    | zero => exact h a (List.mem_cons_self)
    | succ e => exact ih (fun b hb => h b (List.mem_cons_of_mem _ hb)) e
theorem word_nonneg' (x y : Nat → Nat) (hr : rOK x y = true) (a b c d : Nat) (ha : a < 3) (hb : b < 3) (hc : c < 3) (hd : d < 3) (h : okS x y (env a b c d) = true)
    (f : Nat → Nat) (hf : ∀ i, i < 8 → f i < 3) : 0 ≤ H x y (cf (mrg (env a b c d) f)) 0 1 2 0 1 2 3 := by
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
  let D : (Nat → Nat) → Nat := fun f => Int.toNat (H x y (cf (mrg v f)) 0 1 2 0 1 2 3 + 140737488355328)
  have hD : ∀ f, ((D f : Nat) : Int) = H x y (cf (mrg v f)) 0 1 2 0 1 2 3 + 140737488355328 := fun f => Int.toNat_of_nonneg (by have := H_bound x y (cf (mrg v f)) 0 1 2 0 1 2 3; omega)
  have h2 : (2 : Nat) ^ 47 = 140737488355328 := by decide
  have lt : ∀ f, D f < 2 ^ (47 + 1) := by
    intro f
    have := H_bound x y (cf (mrg v f)) 0 1 2 0 1 2 3
    have e := hD f
    rw [Nat.pow_succ, h2]; omega
  have loc : Local 8 D := by
    intro f f' hff
    have : mrg v f = mrg v f' := by
      funext i
      unfold mrg
      split
      · rename_i hi; exact hff i hi
      · rfl
    show Int.toNat _ = Int.toNat _
    rw [this]
  have e : ((pack 48 8 D : Nat) : Int) = (ZP x y v : Int) - (ZN x y v : Int) + ((Nat.mul (Nat.pow 2 47) (ones 48 8) : Nat) : Int) := by
    rw [pack_eq_PS 8 D (Nat.le_refl 8)]
    have h1 := S_add v (fun f => H x y (cf f) 0 1 2 0 1 2 3) fun _ => 140737488355328
    rw [S_H x y v hv hr, S_const, S_eq] at h1
    have h3 : (fun f => ((D f : Nat) : Int)) = fun f => H x y (cf (mrg v f)) 0 1 2 0 1 2 3 + 140737488355328 := funext hD
    rw [h3]
    have h4 : ∀ o : Nat, (140737488355328 : Int) * Int.ofNat o = ((Nat.mul (Nat.pow 2 47) o : Nat) : Int) := by
      intro o
      show (140737488355328 : Int) * (o : Int) = ((2 ^ 47 * o : Nat) : Int)
      rw [h2, Int.natCast_mul]; rfl
    rw [← h4, ← h1]
    have h5 := PS_arg (mrg v) (down 8) (fun f => H x y (cf f) 0 1 2 0 1 2 3 + 140737488355328) (fun _ => 0)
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
  have e' : pack 48 8 D = Nat.sub (Nat.add (ZP x y v) (Nat.mul (Nat.pow 2 47) (ones 48 8))) (ZN x y v) := by
    show _ = ZP x y v + Nat.mul (Nat.pow 2 47) (ones 48 8) - ZN x y v
    generalize Nat.mul (Nat.pow 2 47) (ones 48 8) = o at *
    generalize ZP x y v = zp at *
    generalize ZN x y v = zn at *
    generalize pack 48 8 D = pd at *
    omega
  unfold okS at h
  rw [← e'] at h
  have := okN_48 loc lt h f hf
  have e1 := hD f
  omega
/-- The checks prove the inequality for the positions `x, y` and all pages for which the pages of the edges `8, …, 11` are named in the order of their first occurrence. -/
theorem word_nonneg (x y : Nat → Nat) (hr : rOK x y = true) (h : ∀ b c d, b < 3 → c < 3 → d < 3 → okV x y b c d = true) (f : Nat → Nat) (hf : ∀ i, f i < 3) (h8 : f 8 = 0) (hn : nrm [f 9, f 10, f 11] = true) :
    0 ≤ H x y (cf f) 0 1 2 0 1 2 3 := by
  have h1 := h (f 9) (f 10) (f 11) (hf 9) (hf 10) (hf 11)
  unfold okV at h1
  rw [hn, Bool.not_true, Bool.false_or, ← h8] at h1
  have h5 := word_nonneg' x y hr (f 8) (f 9) (f 10) (f 11) (hf 8) (hf 9) (hf 10) (hf 11) h1 f fun i _ => hf i
  have h7 : H x y (cf (mrg (env (f 8) (f 9) (f 10) (f 11)) f)) 0 1 2 0 1 2 3 = H x y (cf f) 0 1 2 0 1 2 3 := by
    apply H_pages
    intro i j hi hj
    rcases hi with rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl | rfl <;> rfl
  rw [h7] at h5; exact h5
end BookCrossing.Flag
