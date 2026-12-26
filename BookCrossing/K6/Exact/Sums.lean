import BookCrossing.K6.Exact.Search
/-! The numbers in the searches: digits of sums of rows, marks, and the loop over all marks. -/
namespace BookCrossing.K6.Exact
set_option exponentiation.threshold 40000
open BookCrossing

theorem an_eq (a b : Bool) : an a b = (a && b) := by cases a <;> rfl
theorem oo_eq (a b : Bool) : oo a b = (a || b) := by cases a <;> rfl
theorem app_eq (A B : List Nat) : app A B = A ++ B := by
  induction A with
  | nil => rfl
  | cons a A ih => show a :: app A B = _; rw [ih]; rfl
theorem beq_true {a b : Nat} (h : Nat.beq a b = true) : a = b := Nat.eq_of_beq_eq_true h
theorem ble_true {a b : Nat} (h : Nat.ble a b = true) : a ≤ b := Nat.le_of_ble_eq_true h
theorem ble_false {a b : Nat} (h : Nat.ble a b = false) : b < a := by
  rw [Check.ble_eq] at h; have := of_decide_eq_false h; omega

/-- total cost of `s` with the elements of `S` -/
def cs : List Nat → Nat → Nat
  | [], _ => 0
  | t :: S, s => cs S s + D t s
theorem cs_le (s : Nat) : ∀ S : List Nat, cs S s ≤ 15 * S.length
  | [] => Nat.le_refl _
  | t :: S => by have h1 := cs_le s S; have h2 := D_le t s; simp only [cs, List.length_cons]; omega
theorem cs_Fd (s : Nat) : ∀ S : List Nat, lsum (Fd s) S = cs S s - S.length
  | [] => rfl
  | t :: S => by simp only [lsum, cs, List.length_cons, cs_Fd s S]; unfold Fd; rw [D_symm s t]; omega
theorem en_cs (s : Nat) (S : List Nat) : en (s :: S) = en S + 1 + cs S s - S.length := by rw [en_cons, cs_Fd]; omega
theorem dg_cs (S : List Nat) (t : Nat) : dg S t = cs S t - S.length - D t t + 1 := by unfold dg; rw [cs_Fd]; unfold Fd; omega
theorem cs_perm {S S' : List Nat} (h : S.Perm S') (s : Nat) : cs S s = cs S' s := by
  have h1 := cs_Fd s S; have h2 := cs_Fd s S'
  rw [lsum_perm _ h, h.length_eq] at h1; omega

/-! ### Digits and marks -/
theorem dig_def (x i : Nat) : dig x i = x / 2 ^ (9 * i) % 512 := by
  unfold dig; rw [n_shr, n_mul]; exact and_mask _ 9
/-- the mark at the index `s` -/
def mark (M s : Nat) : Bool := M.testBit (9 * s + 8)
theorem mk_xor (a b s : Nat) : mark (Nat.xor a b) s = (mark a s ^^ mark b s) := Nat.testBit_xor _ _ _
theorem mk_land (a b s : Nat) : mark (Nat.land a b) s = (mark a s && mark b s) := Nat.testBit_and _ _ _
theorem mk_lor (a b s : Nat) : mark (Nat.lor a b) s = (mark a s || mark b s) := Nat.testBit_or _ _ _
theorem mk_zero (s : Nat) : mark 0 s = false := Nat.zero_testBit _
theorem mk_HI {s : Nat} (hs : s < 4374) : mark HI s = true := by
  unfold mark; rw [HI_eq, pk_mark (fun _ _ => by decide) hs]; rfl
theorem mk_bit (s t : Nat) : mark (bit s) t = decide (s = t) := by
  unfold mark bit
  rw [n_pow, n_add, n_mul, Nat.testBit_two_pow]
  by_cases c : s = t
  · rw [c, decide_eq_true rfl, decide_eq_true rfl]
  · rw [decide_eq_false (by omega), decide_eq_false c]
theorem mk_below (W n s : Nat) : mark (below W n) s = (decide (s < n) && mark W s) := by
  unfold mark below
  rw [and_mask, Nat.testBit_mod_two_pow, n_mul]
  congr 1
  by_cases c : s < n
  · rw [decide_eq_true c, decide_eq_true (by omega)]
  · rw [decide_eq_false c, decide_eq_false (by omega)]
theorem HI_lt : HI < 2 ^ (9 * 4374) := by rw [HI_eq]; exact pk_lt fun _ _ => by decide

/-- `g` is the sum of the rows of `S`, and no digit is too large -/
structure IsSum (S : List Nat) (g : Nat) : Prop where
  eq : g = pk 4374 (cs S)
  le : ∀ s, s < 4374 → cs S s ≤ 255
theorem thr_eq (b : Nat) : thr b = pk 4374 fun _ => 255 - b := by
  unfold thr; rw [n_mul, n_sub, ONES_eq, ← pk_smul]; apply pk_congr; intro i _; omega
theorem IsSum.dig {S : List Nat} {g : Nat} (h : IsSum S g) {s : Nat} (hs : s < 4374) : Exact.dig g s = cs S s := by
  rw [dig_def, h.eq]; exact pk_dig (fun i hi => by have := h.le i hi; omega) hs
theorem IsSum.big {S : List Nat} {g : Nat} (h : IsSum S g) {s : Nat} (hs : s < 4374) (b : Nat) : mark (Exact.big g b) s = decide (b < cs S s) := by
  unfold Exact.big
  rw [mk_land, mk_HI hs, Bool.and_true, n_add, thr_eq, h.eq, ← pk_add]
  unfold mark
  rw [pk_mark (fun i hi => by have := h.le i hi; omega) hs]
  have := h.le s hs
  by_cases c : b < cs S s
  · rw [decide_eq_true c, decide_eq_true (by omega)]
  · rw [decide_eq_false c, decide_eq_false (by omega)]
theorem sum_row {S : List Nat} {g : Nat} (h : g = pk 4374 (cs S)) {t : Nat} (ht : t < 4374) : Nat.add g (row t) = pk 4374 (cs (t :: S)) := by
  rw [n_add, row_eq t ht, h, ← pk_add]; rfl
theorem IsSum.cons {S : List Nat} {g : Nat} (h : IsSum S g) {t : Nat} (ht : t < 4374) (hl : ∀ s, s < 4374 → cs (t :: S) s ≤ 255) : IsSum (t :: S) (Nat.add g (row t)) :=
  ⟨sum_row h.eq ht, hl⟩
theorem small {S : List Nat} (h : S.length ≤ 17) (s : Nat) : cs S s ≤ 255 := by have := cs_le s S; omega
theorem sum_one {x : Nat} (hx : x < 4374) : IsSum [x] (row x) := by
  refine ⟨?_, fun s _ => small (by simp) s⟩
  rw [row_eq x hx]; apply pk_congr; intro i _; simp [cs]
theorem sum_perm {S S' : List Nat} (p : S.Perm S') {g : Nat} (h : IsSum S g) : IsSum S' g :=
  ⟨h.eq.trans (pk_congr fun i _ => cs_perm p i), fun s hs => by rw [← cs_perm p]; exact h.le s hs⟩
theorem sum_drop {S : List Nat} {t g : Nat} (ht : t < 4374) (h : IsSum (t :: S) g) : IsSum S (Nat.sub g (row t)) := by
  refine ⟨?_, fun s hs => Nat.le_trans ?_ (h.le s hs)⟩
  · have h1 := sum_row (S := S) rfl ht
    rw [n_add] at h1
    rw [n_sub, h.eq, ← h1, Nat.add_sub_cancel]
  · show cs S s ≤ cs S s + D t s; omega
theorem dig_row {t s : Nat} (ht : t < 4374) (hs : s < 4374) : dig (row t) s = D t s := by rw [(sum_one ht).dig hs]; simp [cs]
theorem big_row {t s : Nat} (ht : t < 4374) (hs : s < 4374) (b : Nat) : mark (big (row t) b) s = decide (b < D t s) := by
  rw [(sum_one ht).big hs]; simp [cs]

/-! ### The loop -/
theorem loop_zero (proc : Nat → Nat → Bool) (W acc : Nat) : loop proc 0 W acc = Nat.beq W 0 := rfl
theorem loop_succ (proc : Nat → Nat → Bool) (n W acc : Nat) : loop proc (n + 1) W acc = (Nat.beq W 0 || (Nat.beq (Nat.xor W (Nat.land W (Nat.sub W 1))) (bit (pos (Nat.xor W (Nat.land W (Nat.sub W 1))))) &&
    (proc (pos (Nat.xor W (Nat.land W (Nat.sub W 1)))) acc && loop proc n (Nat.land W (Nat.sub W 1)) (Nat.xor acc (Nat.xor W (Nat.land W (Nat.sub W 1))))))) := by
  show oo (Nat.beq W 0) (force _ _) = _
  rw [force_eq, oo_eq, an_eq, an_eq]; rfl
theorem pos_lt {L s : Nat} (h : L < 2 ^ (9 * 4374)) (e : L = bit s) : s < 4374 := by
  rw [e] at h; unfold bit at h
  rw [n_pow, n_add, n_mul] at h
  have := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp h; omega
/-- If the loop is successful, `Q` holds for all marks of `W`. The property `Inv` of the second number is preserved. -/
theorem loop_sound {proc : Nat → Nat → Bool} {R Q Inv : Nat → Prop} (h1 : ∀ s acc, s < 4374 → R s → Inv acc → proc s acc = true → Q s)
    (h2 : ∀ s acc, s < 4374 → Inv acc → Q s → Inv (Nat.xor acc (bit s))) : ∀ (n W acc : Nat), W < 2 ^ (9 * 4374) → (∀ s, s < 4374 → mark W s = true → R s) → Inv acc →
    loop proc n W acc = true → ∀ s, s < 4374 → mark W s = true → Q s
  | 0, W, acc, _, _, _, h, s, _, hm => by
    rw [loop_zero] at h; rw [beq_true h, mk_zero] at hm; exact absurd hm (by decide)
  | n + 1, W, acc, hW, hR, hI, h, s, hs, hm => by
    rw [loop_succ, Bool.or_eq_true, Bool.and_eq_true, Bool.and_eq_true] at h
    rcases h with h | ⟨h3, h4, h5⟩
    · rw [beq_true h, mk_zero] at hm; exact absurd hm (by decide)
    · generalize hW1 : Nat.land W (Nat.sub W 1) = W1 at h3 h4 h5
      generalize hr : pos (Nat.xor W W1) = r at h3 h4 h5
      have e := beq_true h3
      have b1 : W1 < 2 ^ (9 * 4374) := by rw [← hW1]; exact Nat.lt_of_le_of_lt Nat.and_le_left hW
      have b2 : r < 4374 := pos_lt (Nat.xor_lt_two_pow hW b1) e
      have key : ∀ t, mark W1 t = (mark W t ^^ decide (r = t)) := by
        intro t
        have := mk_xor W W1 t
        rw [e, mk_bit] at this
        cases h6 : mark W t <;> cases h7 : mark W1 t <;> rw [h6, h7] at this <;> rw [this] <;> rfl
      have hr1 : mark W r = true := by
        have h8 := key r
        rw [decide_eq_true rfl] at h8
        have h9 : mark W1 r = (mark W r && mark (Nat.sub W 1) r) := by rw [← hW1, mk_land]
        cases h10 : mark W r
        · rw [h10] at h8 h9; rw [h8] at h9; simp at h9
        · rfl
      have q := h1 r acc b2 (hR r b2 hr1) hI h4
      rw [e] at h5
      by_cases c : r = s
      · rw [← c]; exact q
      · refine loop_sound h1 h2 n W1 _ b1 (fun t ht hm' => hR t ht ?_) (h2 r acc b2 hI q) h5 s hs ?_
        · rw [← hW1, mk_land, Bool.and_eq_true] at hm'; exact hm'.1
        · rw [key, hm, decide_eq_false c]; rfl
end BookCrossing.K6.Exact
