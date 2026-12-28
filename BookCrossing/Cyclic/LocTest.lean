import BookCrossing.Cyclic.LocCheck
import BookCrossing.Cyclic.DenseStage
/-!
A test for the certificates of `LocC`, for the kernel. For every type of the short list, the inequalities with all other types of the list are digits of a few large numbers.
The numbers of crossings with all types of the list are a sum of eight table entries, one for every edge.
-/
namespace BookCrossing.Cyclic
open BookCrossing BookCrossing.Check
open BookCrossing.Num (sumN sumN_congr sumN_comm sumN_mul)

/-! ### Packed values on a list -/
/-- the number whose digits are the values of `F` on the elements of a list -/
noncomputable def pkl (t : Nat) (F : Nat → Nat) (L : List Nat) : Nat := List.rec (motive := fun _ => Nat) 0 (fun c _ ih => Nat.add (F c) (Nat.shiftLeft ih t)) L
theorem pkl_cons (t : Nat) (F : Nat → Nat) (c : Nat) (L : List Nat) : pkl t F (c :: L) = F c + pkl t F L * 2 ^ t := by
  show F c + pkl t F L <<< t = _; rw [Nat.shiftLeft_eq]
theorem pkl_lt {t : Nat} {F : Nat → Nat} (h : ∀ c, F c < 2 ^ t) : ∀ L : List Nat, pkl t F L < 2 ^ (t * L.length)
  | [] => by simp [pkl]
  | c :: L => by
    have h2 := Nat.mul_le_mul_right (2 ^ t) (Nat.succ_le_of_lt (pkl_lt h L))
    rw [Nat.succ_mul] at h2
    rw [pkl_cons, List.length_cons, Nat.mul_succ, Nat.pow_add]
    have := h c; omega
theorem dgt_low {t a X l k : Nat} (hk : k < l) : dgt t (a + X * 2 ^ (t * l)) k = dgt t a k := by
  rw [← dgt_mod hk, Nat.add_mul_mod_self_right, dgt_mod hk]
theorem dgt_high {t a X l k : Nat} (ha : a < 2 ^ (t * l)) : dgt t (a + X * 2 ^ (t * l)) (l + k) = dgt t X k := by
  rw [dgt_eq, dgt_eq, Nat.mul_add, Nat.pow_add, ← Nat.div_div_eq_div_mul, Nat.add_mul_div_right _ _ (Nat.pow_pos (by decide)), Nat.div_eq_of_lt ha, Nat.zero_add]
theorem dgt_pkl {t : Nat} {F : Nat → Nat} (h : ∀ c, F c < 2 ^ t) : ∀ {L : List Nat} {k c : Nat}, L[k]? = some c → dgt t (pkl t F L) k = F c
  | [], k, c, hk => by simp at hk
  | a :: L, 0, c, hk => by
    have hk : a = c := by simpa using hk
    have := dgt_low (t := t) (X := pkl t F L) (l := 1) (k := 0) (a := F a) (by decide)
    rw [Nat.mul_one] at this
    rw [pkl_cons, this, dgt_eq, Nat.mul_zero, Nat.pow_zero, Nat.div_one, Nat.mod_eq_of_lt (h a), hk]
  | a :: L, k + 1, c, hk => by
    have := dgt_high (t := t) (X := pkl t F L) (l := 1) (k := k) (by rw [Nat.mul_one]; exact h a)
    rw [Nat.mul_one, Nat.add_comm 1 k] at this
    rw [pkl_cons, this]; exact dgt_pkl h (by simpa using hk)
theorem pkl_dot {ι : Type} (t : Nat) (y : ι → Nat) (F : ι → Nat → Nat) (A : List ι) : ∀ L : List Nat, sumG (fun r => y r * pkl t (F r) L) A = pkl t (fun c => sumG (fun r => y r * F r c) A) L
  | [] => by
    show sumG (fun r => y r * 0) A = 0
    induction A with
    | nil => rfl
    | cons a A ih => simp only [sumG]; rw [ih, Nat.mul_zero]
  | c :: L => by
    rw [pkl_cons, ← pkl_dot t y F A L]
    induction A with
    | nil => simp [sumG]
    | cons a A ih => simp only [sumG]; rw [ih, pkl_cons, Nat.mul_add, Nat.add_mul, Nat.mul_assoc]; omega

/-- the blocks for the distances `s, …, s + n - 1`, one after the other; `l d` is the number of digits of the block `d` -/
noncomputable def catN (t : Nat) (l B : Nat → Nat) (n : Nat) : Nat → Nat := Nat.rec (motive := fun _ => Nat → Nat) (fun _ => 0) (fun _ ih s => Nat.add (B s) (Nat.shiftLeft (ih (Nat.succ s)) (Nat.mul t (l s)))) n
theorem dgt_catN {t : Nat} {l B O : Nat → Nat} (hO : ∀ d, O (d + 1) = O d + l d) : ∀ (n s d k : Nat), (∀ d, d < s + n → B d < 2 ^ (t * l d)) → s ≤ d → d < s + n → k < l d → dgt t (catN t l B n s) (O d - O s + k) = dgt t (B d) k
  | 0, s, d, k, _, h1, h2, _ => absurd h2 (by omega)
  | n + 1, s, d, k, hB, h1, h2, hk => by
    have e : catN t l B (n + 1) s = B s + catN t l B n (s + 1) * 2 ^ (t * l s) := by
      show B s + catN t l B n (s + 1) <<< (t * l s) = _; rw [Nat.shiftLeft_eq]
    have hs := hB s (by omega)
    rw [e]
    rcases Nat.eq_or_lt_of_le h1 with h3 | h3
    · subst h3; rw [Nat.sub_self, Nat.zero_add]; exact dgt_low hk
    · have mono : ∀ m, O (s + 1) ≤ O (s + 1 + m) := fun m => by
        induction m with
        | zero => exact Nat.le_refl _
        | succ m ih => have := hO (s + 1 + m); rw [show s + 1 + (m + 1) = s + 1 + m + 1 by omega]; omega
      have h4 := mono (d - (s + 1))
      rw [show s + 1 + (d - (s + 1)) = d by omega] at h4
      have h5 := hO s
      rw [show O d - O s + k = l s + (O d - O (s + 1) + k) by omega, dgt_high hs]
      exact dgt_catN hO n (s + 1) d k (fun d hd => hB d (by omega)) h3 (by omega) hk

theorem dgt_pkl_le {t A : Nat} {F : Nat → Nat} (h : ∀ c, F c < 2 ^ t) (hA : ∀ c, F c ≤ A) : ∀ (L : List Nat) (k : Nat), dgt t (pkl t F L) k ≤ A
  | [], k => by show dgt t 0 k ≤ A; rw [DC.dgt_zero]; exact Nat.zero_le _
  | a :: L, 0 => by rw [dgt_pkl h (L := a :: L) (k := 0) (c := a) (by simp)]; exact hA a
  | a :: L, k + 1 => by
    have := dgt_high (t := t) (X := pkl t F L) (l := 1) (k := k) (by rw [Nat.mul_one]; exact h a)
    rw [Nat.mul_one, Nat.add_comm 1 k] at this
    rw [pkl_cons, this]; exact dgt_pkl_le h hA L k
theorem dgt_catN_le {t A : Nat} {l B : Nat → Nat} : ∀ (n s j : Nat), (∀ d, d < s + n → B d < 2 ^ (t * l d) ∧ ∀ k, dgt t (B d) k ≤ A) → dgt t (catN t l B n s) j ≤ A
  | 0, s, j, _ => by show dgt t 0 j ≤ A; rw [DC.dgt_zero]; exact Nat.zero_le _
  | n + 1, s, j, h => by
    have e : catN t l B (n + 1) s = B s + catN t l B n (s + 1) * 2 ^ (t * l s) := by
      show B s + catN t l B n (s + 1) <<< (t * l s) = _; rw [Nat.shiftLeft_eq]
    obtain ⟨h1, h2⟩ := h s (by omega)
    rw [e]
    rcases Nat.lt_or_ge j (l s) with h3 | h3
    · rw [dgt_low h3]; exact h2 j
    · obtain ⟨i, rfl⟩ : ∃ i, j = l s + i := ⟨j - l s, by omega⟩
      rw [dgt_high h1]; exact dgt_catN_le n (s + 1) i fun d hd => h d (by omega)
/-- comparison of all digits of two numbers -/
theorem ok_cmp {t N Z W : Nat} (ht : 0 < t) (hN : 0 < N) (h : DC.okB (2 ^ (t - 1) * oneN t N) (Z + 2 ^ (t - 1) * oneN t N - W) = true) (bz : ∀ j, j < N → dgt t Z j < 2 ^ (t - 1)) (bw : ∀ j, j < N → dgt t W j ≤ 2 ^ (t - 1))
    {j : Nat} (hj : j < N) : dgt t W j ≤ dgt t Z j := by
  have e2 : 2 ^ t = 2 * 2 ^ (t - 1) := by obtain ⟨s, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩; rw [Nat.pow_succ, Nat.add_sub_cancel]; omega
  have p0 : 0 < 2 ^ (t - 1) := Nat.pow_pos (by decide)
  have h1 : (Z + 2 ^ (t - 1) * oneN t N - W) &&& (2 ^ (t - 1) * oneN t N) = 2 ^ (t - 1) * oneN t N := Nat.eq_of_beq_eq_true h
  have d1 : ∀ j, j < N → dgt t (2 ^ (t - 1) * oneN t N) j = 2 ^ (t - 1) := fun j hj => by
    have h3 := dgt_sum t N (fun _ : Unit => 2 ^ (t - 1)) (fun _ => oneN t N) [()] (fun j hj => by simp only [sumG]; rw [oneN_eq ht, onesN_dgt t ht N j hj]; omega) j hj
    simp only [sumG, Nat.add_zero] at h3
    rw [h3, oneN_eq ht, onesN_dgt t ht N j hj, Nat.mul_one]
  generalize hT : 2 ^ (t - 1) * oneN t N = T at *
  have h2 : W ≤ Z + T := by
    rcases Nat.lt_or_ge (Z + T) W with h2 | h2
    · rw [Nat.sub_eq_zero_of_le (Nat.le_of_lt h2), Nat.zero_and] at h1
      have := d1 0 hN; rw [← h1, DC.dgt_zero] at this; omega
    · exact h2
  have d2 : ∀ j, j < N → dgt t (Z + T) j = dgt t Z j + 2 ^ (t - 1) := fun j hj => by
    rw [dgt_two (fun j hj => by rw [d1 j hj]; have := bz j hj; omega) hj, d1 j hj]
  have h3 := dgt_sub (t := t) (N := N) (Nat.sub_add_cancel h2) (fun j hj => by rw [d2 j hj]; have := bw j hj; omega) j hj
  rw [d2 j hj] at h3
  have h4 : Nat.testBit (dgt t (Z + T - W) j) (t - 1) = true := by
    rw [← testBit_dgt t _ j (t - 1) (by omega)]
    have h5 : Nat.testBit T (t * j + (t - 1)) = true := by rw [testBit_dgt t _ j (t - 1) (by omega), d1 j hj]; exact Nat.testBit_two_pow_self
    have h6 := congrArg (fun Y => Nat.testBit Y (t * j + (t - 1))) h1
    simp only [Nat.testBit_and] at h6
    rw [h5, Bool.and_true] at h6; exact h6
  have h5 := Nat.ge_two_pow_of_testBit h4
  omega

/-! ### Numbers of crossings -/
/-- the pairs of edges that cross: bit `64 e + 8 a + b` belongs to the distance `e` and to the edges `a` and `b` -/
def xt : Nat := 25827593253636042737490148462594417611052290190982279331523290036828272582881339871647676621281041094198296777712157382576945719612973279695957978053886
noncomputable def xb (e a b : Nat) : Nat := Nat.mod (Nat.shiftRight xt (Nat.add (Nat.mul 64 e) (Nat.add (Nat.mul 8 a) b))) 2
theorem xb_test : allB (fun e => allB (fun a => allB (fun b => Nat.beq (xb e a b) (bif X 8 e a b then 1 else 0)) 8) 8) 8 = true := by decide +kernel
theorem xb_eq {a b e : Nat} (ha : a < 8) (hb : b < 8) (he : e < 8) : xb e a b = bif X 8 e a b then 1 else 0 :=
  Nat.eq_of_beq_eq_true (allB_sound (allB_sound (allB_sound xb_test e he) a ha) b hb)
/-- 1 if the edge `b` is on the page `q` -/
def onP (b q c : Nat) : Nat := bif Nat.beq (uncode c b) q then 1 else 0
theorem crel_xb (c c' : Nat) {e : Nat} (he : e < 8) : (sumN 8 fun a => sumN 8 fun b => xb e a b * onP b (uncode c a) c') = crel 8 e (uncode c) (uncode c') := by
  unfold crel
  apply sumN_congr; intro a ha
  apply sumN_congr; intro b hb
  rw [xb_eq ha hb he]
  have h : (uncode c a == uncode c' b) = Nat.beq (uncode c' b) (uncode c a) := by
    have h1 : (uncode c a == uncode c' b) = (uncode c' b == uncode c a) := Bool.beq_comm
    rw [h1]; rfl
  rw [h]
  unfold onP
  cases Nat.beq (uncode c' b) (uncode c a) <;> cases X 8 e a b <;> rfl
theorem pkl_mul (t y : Nat) (F : Nat → Nat) (L : List Nat) : y * pkl t F L = pkl t (fun c => y * F c) L := by
  have := pkl_dot t (fun _ : Unit => y) (fun _ => F) [()] L
  simpa only [sumG, Nat.add_zero] using this
theorem pkl_sumN (t : Nat) (F : Nat → Nat → Nat) (L : List Nat) : ∀ n, (sumN n fun i => pkl t (F i) L) = pkl t (fun c => sumN n fun i => F i c) L
  | 0 => by
    show 0 = pkl t (fun _ => 0) L
    induction L with
    | nil => rfl
    | cons a L ih => rw [pkl_cons, ← ih]; simp
  | n + 1 => by
    have h := pkl_dot t (fun _ : Bool => 1) (fun b c => bif b then sumN n (fun i => F i c) else F n c) [true, false] L
    simp only [sumG, Nat.one_mul, Nat.add_zero, Bool.cond_true, Bool.cond_false] at h
    show (sumN n fun i => pkl t (F i) L) + pkl t (F n) L = _
    rw [pkl_sumN t F L n, h]; rfl
theorem catN_congr {t : Nat} {l B B' : Nat → Nat} : ∀ (n s : Nat), (∀ d, d < s + n → B d = B' d) → catN t l B n s = catN t l B' n s
  | 0, _, _ => rfl
  | n + 1, s, h => by
    show B s + catN t l B n (s + 1) <<< (t * l s) = B' s + catN t l B' n (s + 1) <<< (t * l s)
    rw [h s (by omega), catN_congr n (s + 1) fun d hd => h d (by omega)]
theorem catN_len {t : Nat} {l l' B : Nat → Nat} : ∀ (n s : Nat), (∀ d, d < s + n → l d = l' d) → catN t l B n s = catN t l' B n s
  | 0, _, _ => rfl
  | n + 1, s, h => by
    show B s + catN t l B n (s + 1) <<< (t * l s) = B s + catN t l' B n (s + 1) <<< (t * l' s)
    rw [h s (by omega), catN_len n (s + 1) fun d hd => h d (by omega)]
theorem catN_add (t : Nat) (l B B' : Nat → Nat) : ∀ (n s : Nat), catN t l B n s + catN t l B' n s = catN t l (fun d => B d + B' d) n s
  | 0, _ => rfl
  | n + 1, s => by
    show B s + catN t l B n (s + 1) <<< (t * l s) + (B' s + catN t l B' n (s + 1) <<< (t * l s)) = B s + B' s + catN t l (fun d => B d + B' d) n (s + 1) <<< (t * l s)
    rw [← catN_add t l B B' n (s + 1), Nat.shiftLeft_eq, Nat.shiftLeft_eq, Nat.shiftLeft_eq, Nat.add_mul]; omega
theorem catN_zero (t : Nat) (l : Nat → Nat) : ∀ (n s : Nat), catN t l (fun _ => 0) n s = 0
  | 0, _ => rfl
  | n + 1, s => by
    show 0 + catN t l (fun _ => 0) n (s + 1) <<< (t * l s) = 0
    rw [catN_zero t l n (s + 1), Nat.zero_shiftLeft]
theorem catN_sumN (t : Nat) (l : Nat → Nat) (B : Nat → Nat → Nat) (n s : Nat) : ∀ k, (sumN k fun i => catN t l (B i) n s) = catN t l (fun d => sumN k fun i => B i d) n s
  | 0 => (catN_zero t l n s).symm
  | k + 1 => by
    show (sumN k fun i => catN t l (B i) n s) + catN t l (B k) n s = _
    rw [catN_sumN t l B n s k, catN_add]; rfl
/-- The tables for the short list: for every distance and every edge the types whose edge is on the page 0, 1, 2 -/
noncomputable def tbl (t : Nat) (E : List (List Nat)) : List (List Nat) := (List.range 64).map fun x => (List.range 3).map fun q => pkl t (onP (Nat.mod x 8) q) (E.getD (Nat.div x 8) [])
/-- for types with the distance `d`: for every edge `a` and every page the numbers of edges that cross `a`, for all types of the list -/
noncomputable def vt (t : Nat) (l : Nat → Nat) (J : List (List Nat)) (d : Nat) : List (List Nat) := (List.range 8).map fun a => (List.range 3).map fun q =>
  catN t l (fun d' => sumK 8 fun b => Nat.mul (xb (Nat.mod (Nat.sub (Nat.add d' 8) d) 8) a b) ((J.getD (Nat.add (Nat.mul 8 d') b) []).getD q 0)) 8 0
/-- the numbers of crossings with all types of the list -/
noncomputable def crP (t : Nat) (l : Nat → Nat) (E : List (List Nat)) (d c : Nat) : Nat := catN t l (fun d' => pkl t (fun c' => crel 8 ((d' + 8 - d) % 8) (uncode c) (uncode c')) (E.getD d' [])) 8 0
theorem crN_vt (t : Nat) (l : Nat → Nat) (E : List (List Nat)) (d c : Nat) : DC.crN c (vt t l (tbl t E) d) 0 = crP t l E d c := by
  have h1 : DC.crN c (vt t l (tbl t E) d) 0 = sumG (fun a => catN t l (fun d' => sumK 8 fun b => Nat.mul (xb (Nat.mod (Nat.sub (Nat.add d' 8) d) 8) a b) (((tbl t E).getD (Nat.add (Nat.mul 8 d') b) []).getD (uncode c a) 0)) 8 0) (List.range' 0 8) := by
    unfold vt
    rw [List.range_eq_range']
    exact DC.crN_eq c (fun a q => catN t l (fun d' => sumK 8 fun b => Nat.mul (xb (Nat.mod (Nat.sub (Nat.add d' 8) d) 8) a b) (((tbl t E).getD (Nat.add (Nat.mul 8 d') b) []).getD q 0)) 8 0) 8 0
  rw [h1, ← List.range_eq_range', sumG_range, catN_sumN]
  apply catN_congr; intro d' hd'
  have hd' : d' < 8 := by omega
  have h2 : ∀ a, a < 8 → (sumK 8 fun b => Nat.mul (xb (Nat.mod (Nat.sub (Nat.add d' 8) d) 8) a b) (((tbl t E).getD (Nat.add (Nat.mul 8 d') b) []).getD (uncode c a) 0)) = pkl t (fun c' => sumN 8 fun b => xb ((d' + 8 - d) % 8) a b * onP b (uncode c a) c') (E.getD d' []) := fun a _ => by
    rw [sumK_eq, ← pkl_sumN]
    apply sumN_congr; intro b hb
    rw [← pkl_mul]
    show _ * ((tbl t E).getD (8 * d' + b) []).getD (uncode c a) 0 = _
    unfold tbl
    rw [List.getD_eq_getElem?_getD (l := List.map _ (List.range 64)), List.getElem?_map, List.getElem?_range (by omega)]
    show _ * ((List.range 3).map fun q => pkl t (onP ((8 * d' + b) % 8) q) (E.getD ((8 * d' + b) / 8) [])).getD (uncode c a) 0 = _
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range (uncode_lt c a), show (8 * d' + b) % 8 = b by omega, show (8 * d' + b) / 8 = d' by omega]; rfl
  rw [sumN_congr h2, pkl_sumN]
  exact congrArg (fun F => pkl t F (E.getD d' [])) (funext fun c' => crel_xb c c' (Nat.mod_lt _ (by decide)))

/-! ### The test -/
/-- a digit; `i` is the position of its first bit and `w = 2 ^ t` -/
noncomputable def dg (w i A : Nat) : Nat := Nat.mod (Nat.shiftRight A i) w
/-- all digits are smaller than `2 ^ v` -/
noncomputable def digT (w one v A : Nat) : Bool := Nat.beq (Nat.land A (Nat.mul one (Nat.sub w (Nat.pow 2 v)))) 0
theorem digT_sound {t N v A : Nat} (ht : 0 < t) (h : digT (2 ^ t) (oneN t N) v A = true) (j : Nat) (hj : j < N) : dgt t A j < 2 ^ v := by
  have h1 : A &&& (oneN t N * (2 ^ t - 2 ^ v)) = 0 := Nat.eq_of_beq_eq_true h
  have p0 : 0 < 2 ^ t := Nat.pow_pos (by decide)
  have p1 : 0 < 2 ^ v := Nat.pow_pos (by decide)
  have h2 : dgt t (oneN t N * (2 ^ t - 2 ^ v)) j = 2 ^ t - 2 ^ v := by
    have := dgt_sum t N (fun _ : Unit => 2 ^ t - 2 ^ v) (fun _ => oneN t N) [()] (fun j hj => by simp only [sumG]; rw [oneN_eq ht, onesN_dgt t ht N j hj]; omega) j hj
    simp only [sumG, Nat.add_zero] at this
    rw [Nat.mul_comm, this, oneN_eq ht, onesN_dgt t ht N j hj, Nat.mul_one]
  have h3 := DC.dgt_and t A (oneN t N * (2 ^ t - 2 ^ v)) j
  rw [h1, DC.dgt_zero, h2] at h3
  rcases Nat.lt_or_ge (dgt t A j) (2 ^ v) with h4 | h4
  · exact h4
  · exfalso
    obtain ⟨i, h5, h6⟩ := Nat.exists_ge_and_testBit_of_ge_two_pow h4
    have h7 : i < t := by
      rcases Nat.lt_or_ge i t with h | h
      · exact h
      · have := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (dgt_lt t A j) (Nat.pow_le_pow_right (by decide) h)); rw [this] at h6; exact absurd h6 (by decide)
    have h8 : Nat.testBit (2 ^ t - 2 ^ v) i = true := by
      have e : 2 ^ t - 2 ^ v = 2 ^ v * (2 ^ (t - v) - 1) := by rw [Nat.mul_sub, ← Nat.pow_add, Nat.mul_one, show v + (t - v) = t by omega]
      rw [e, Nat.testBit_two_pow_mul, Nat.testBit_two_pow_sub_one]
      simp only [Bool.and_eq_true, decide_eq_true_iff]; omega
    have h9 := congrArg (fun x => Nat.testBit x i) h3
    simp only [Nat.testBit_and, Nat.zero_testBit] at h9
    rw [h6, h8] at h9; exact absurd h9 (by decide)
/-- the kernel evaluates the numbers of a certificate first -/
noncomputable def evC {α : Type} (G : List LC) : (List LC → α) → α :=
  List.rec (motive := fun _ => (List LC → α) → α) (fun F => F []) (fun r _ ih F => force r.g fun g => force r.o fun o => force r.v fun v => force r.A fun A => ih fun L => F (⟨g, o, v, A, r.a, r.b⟩ :: L)) G
theorem evC_eq {α : Type} : ∀ (G : List LC) (F : List LC → α), evC G F = F G
  | [], _ => rfl
  | r :: G, F => by
    show force r.g (fun g => force r.o fun o => force r.v fun v => force r.A fun A => evC G fun L => F (⟨g, o, v, A, r.a, r.b⟩ :: L)) = _
    rw [force_eq, force_eq, force_eq, force_eq, evC_eq G]
noncomputable def evP {α : Type} (P : List LPr) : (List LPr → α) → α :=
  List.rec (motive := fun _ => (List LPr → α) → α) (fun F => F []) (fun r _ ih F => force r.A fun A => force r.Q fun Q => force r.k fun k => ih fun L => F (⟨A, Q, k⟩ :: L)) P
theorem evP_eq {α : Type} : ∀ (P : List LPr) (F : List LPr → α), evP P F = F P
  | [], _ => rfl
  | r :: P, F => by
    show force r.A (fun A => force r.Q fun Q => force r.k fun k => evP P fun L => F (⟨A, Q, k⟩ :: L)) = _
    rw [force_eq, force_eq, force_eq, evP_eq P]
namespace LocC
noncomputable def ev {α : Type} (L : LocC) (F : LocC → α) : α :=
  force L.n fun n => force L.N fun N => force L.t fun t => force L.K fun K => force L.k fun k => force L.T fun T => force L.H fun H => force L.oh fun oh => force L.S fun S => evC L.G fun G => evP L.P fun P => force L.u fun u =>
    F ⟨n, N, t, K, k, L.B, L.E, L.O, T, H, oh, S, G, P, u⟩
theorem ev_eq {α : Type} (L : LocC) (F : LocC → α) : L.ev F = F L := by
  unfold ev
  rw [force_eq, force_eq, force_eq, force_eq, force_eq, force_eq, force_eq, force_eq, force_eq, evC_eq, evP_eq, force_eq]
variable (L : LocC)
/-- pairs of numbers -/
noncomputable def evN {α : Type} (P : List (Nat × Nat)) : (List (Nat × Nat) → α) → α :=
  List.rec (motive := fun _ => (List (Nat × Nat) → α) → α) (fun F => F []) (fun r _ ih F => force r.1 fun x => force r.2 fun y => ih fun L => F ((x, y) :: L)) P
theorem evN_eq {α : Type} : ∀ (P : List (Nat × Nat)) (F : List (Nat × Nat) → α), evN P F = F P
  | [], _ => rfl
  | r :: P, F => by
    show force r.1 (fun x => force r.2 fun y => evN P fun L => F ((x, y) :: L)) = _
    rw [force_eq, force_eq, evN_eq P]
/-- packed values of the quadratic form for the type `i`, with shifts -/
noncomputable def row (i : Nat) : Nat := Nat.add (sumR (fun r : LC => Nat.mul (Nat.mul r.g (dgt L.t r.A i)) r.A) L.G) (sumR (fun p : LPr => Nat.add (Nat.mul (dgt L.t p.A i) p.Q) (Nat.mul (dgt L.t p.Q i) p.A)) L.P)
/-- sum of the squares of the shifts -/
noncomputable def c2 : Nat := sumR (fun r : LC => Nat.mul r.g (Nat.mul r.o r.o)) L.G
/-- coefficient of the linear term of a coordinate -/
def lc (r : LC) : Int := r.g * (r.a + r.b - 2 * r.o)
/-- sum of the coordinates with the weights `g o` -/
noncomputable def go : Nat := sumR (fun r : LC => Nat.mul (Nat.mul r.g r.o) r.A) L.G
/-- the positive and the negative linear terms -/
noncomputable def ps : Nat := sumR (fun r : LC => Nat.mul (Int.toNat (lc r)) r.A) L.G
noncomputable def ng : Nat := Nat.add (sumR (fun r : LC => Nat.mul (Int.toNat (-lc r)) r.A) L.G) (sumR (fun p : LPr => Nat.mul (Nat.mul 2 p.k) p.Q) L.P)
/-- bounds for the digits -/
noncomputable def gb : Nat := sumR (fun r : LC => Nat.mul (Nat.mul r.g r.o) (Nat.pow 2 r.v)) L.G
noncomputable def rb : Nat := Nat.add (sumR (fun r : LC => Nat.mul r.g (Nat.mul (Nat.pow 2 r.v) (Nat.pow 2 r.v))) L.G) (Nat.mul L.P.length (Nat.pow 2 (Nat.succ L.u)))
noncomputable def pb : Nat := sumR (fun r : LC => Nat.mul (Int.toNat (lc r)) (Nat.pow 2 r.v)) L.G
noncomputable def nb : Nat := Nat.add (sumR (fun r : LC => Nat.mul (Int.toNat (-lc r)) (Nat.pow 2 r.v)) L.G) (sumR (fun p : LPr => Nat.mul (Nat.mul 2 p.k) (Nat.pow 2 L.u)) L.P)
/-- constant of the inequality for one type -/
noncomputable def c1 : Int := lsum (fun r : LC => (r.g : Int) * (r.o * r.o) - r.g * ((r.a + r.b) * r.o)) L.G + L.B + 2 * (((L.n : Int) - 1) * L.oh)
/-- the numbers whose multiples give the quadratic form -/
noncomputable def ml : List (Nat × Nat) := (L.G.map fun r => (r.A, Nat.mul r.g r.A)) ++ L.P.flatMap fun p => [(p.A, p.Q), (p.Q, p.A)]
/-- length of the list for the distance `d` -/
noncomputable def ln (d : Nat) : Nat := (L.E.getD d []).length
/-- facts about the data -/
noncomputable def factD : Bool := L.ev fun L => force (Nat.pow 2 L.t) fun w => force (oneN L.t L.N) fun one =>
  and (Nat.blt 0 L.t) (and (allL (fun r : LC => and (or (decide (r.a = r.b)) (decide (r.a = r.b + 1))) (digT w one r.v r.A)) L.G) (and (allL (fun p : LPr => and (digT w one 1 p.A) (digT w one L.u p.Q)) L.P)
    (and (allB (fun j => Nat.ble (dgt L.t L.H j) L.S) L.N) (and (allB (fun d => and (Nat.beq (L.O.getD d 0) (sumK d L.ln)) (Nat.ble (Nat.add (L.O.getD d 0) (L.ln d)) L.N)) 8)
      (and (Nat.blt (Nat.add (Nat.add (Nat.mul (Nat.succ L.K) 64) (Nat.mul 2 L.gb)) (Nat.mul 2 (Nat.add L.S L.oh))) (Nat.pow 2 (Nat.pred L.t))) (and (Nat.ble (Nat.add L.rb (Nat.add (Nat.mul 3 L.S) L.c2)) (Nat.pow 2 (Nat.pred L.t))) (and (Nat.blt L.pb w) (Nat.blt L.nb w))))))))
/-- The test for the type with the index `i`, the distance `d` and the page function `c`. `M` is the list `ml` and `V` the table of the distance `d`. -/
noncomputable def elE (w : Nat) (M : List (Nat × Nat)) (V : List (List Nat)) (go one top ps ng cp cn k0 h2 c0 i d c : Nat) : Bool :=
  force (Nat.mul L.t i) fun j => force (sumR (fun p : Nat × Nat => Nat.mul (dg w j p.1) p.2) M) fun R => force (dg w j L.H) fun h =>
    and (DC.okB top (Nat.sub (Nat.add (Nat.add (Nat.mul L.K (DC.crN c V 0)) go) (Nat.add (Nat.mul (Nat.add (Nat.add (dg w j go) (Nat.sub L.S h)) k0) one) top)) (Nat.add R h2)))
      (Nat.ble (Nat.add (Nat.add (Nat.add (dg w j R) (dg w j ps)) cp) (Nat.mul 2 h))
        (Nat.add (Nat.add (dg w j ng) (Nat.mul (Nat.mul 2 L.n) h)) (Nat.add (Nat.mul 2 (Nat.add (Nat.mul L.K (crD 8 d (uncode c0) (uncode c))) (Nat.mul L.k (dg w j L.T)))) cn)))
/-- The test for some ranges of the list: distance, first position and number of types -/
noncomputable def okR (c0 : Nat) (Pa : List (Nat × Nat × Nat)) : Bool := L.ev fun L => force (Nat.pow 2 L.t) fun w => evLL (tbl L.t L.E) fun J => evN L.ml fun M => evL ((List.range 8).map L.ln) fun l =>
  force L.go fun go => force (oneN L.t L.N) fun one => force (Nat.mul (Nat.pow 2 (Nat.pred L.t)) one) fun top => force L.ps fun ps => force L.ng fun ng => force (Int.toNat L.c1) fun cp => force (Int.toNat (-L.c1)) fun cn =>
    force (Nat.add (Nat.mul 2 L.oh) L.S) fun k0 => force (Nat.add L.H (Nat.mul (Nat.add L.c2 (Nat.mul 2 L.S)) one)) fun h2 =>
      allL (fun q => evLL (vt L.t (fun d => l.getD d 0) J q.1) fun V => allX (fun i c => L.elE w M V go one top ps ng cp cn k0 h2 c0 i q.1 c) (((L.E.getD q.1 []).drop q.2.1).take q.2.2) (Nat.add (L.O.getD q.1 0) q.2.1)) Pa
/-- the ranges contain all types -/
def covP (E : List (List Nat)) (Pa : List (Nat × Nat × Nat)) : Bool :=
  (List.range 8).all fun d => (List.range (E.getD d []).length).all fun k => Pa.any fun q => Nat.beq q.1 d && (Nat.ble q.2.1 k && Nat.blt k (q.2.1 + q.2.2))
variable {L}

/-! ### Soundness -/
/-- the facts that follow from the test `factD` -/
structure Fa (L : LocC) : Prop where
  t0 : 0 < L.t
  sh : ∀ r, r ∈ L.G → r.a = r.b ∨ r.a = r.b + 1
  v : ∀ r, r ∈ L.G → ∀ j, j < L.N → dgt L.t r.A j < 2 ^ r.v
  p : ∀ p, p ∈ L.P → ∀ j, j < L.N → dgt L.t p.A j ≤ 1 ∧ dgt L.t p.Q j ≤ 2 ^ L.u
  h : ∀ j, j < L.N → dgt L.t L.H j ≤ L.S
  o : ∀ d, d < 8 → L.O.getD d 0 = sumN d L.ln ∧ L.O.getD d 0 + L.ln d ≤ L.N
  b1 : (L.K + 1) * 64 + 2 * L.gb + 2 * (L.S + L.oh) < 2 ^ (L.t - 1)
  b2 : L.rb + (3 * L.S + L.c2) ≤ 2 ^ (L.t - 1)
  b3 : L.pb < 2 ^ L.t
  b4 : L.nb < 2 ^ L.t
theorem fact_parts (hF : L.factD = true) : L.Fa := by
  unfold factD at hF
  rw [ev_eq, force_eq, force_eq] at hF
  simp only [Bool.and_eq_true] at hF
  obtain ⟨h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := hF
  have ht : 0 < L.t := Nat.le_of_ble_eq_true h2
  refine ⟨ht, fun r hr => ?_, fun r hr j hj => ?_, fun p hp j hj => ?_, fun j hj => Nat.le_of_ble_eq_true (allB_sound h5 j hj), fun d hd => ?_, Nat.le_of_ble_eq_true h7, Nat.le_of_ble_eq_true h8, Nat.le_of_ble_eq_true h9, Nat.le_of_ble_eq_true h10⟩
  · have := allL_sound h3 r hr
    rw [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_iff, decide_eq_true_iff] at this; exact this.1
  · have := allL_sound h3 r hr
    rw [Bool.and_eq_true] at this; exact digT_sound ht this.2 j hj
  · have := allL_sound h4 p hp
    rw [Bool.and_eq_true] at this
    have a1 := digT_sound ht this.1 j hj
    exact ⟨by omega, Nat.le_of_lt (digT_sound ht this.2 j hj)⟩
  · have := allB_sound h6 d hd
    rw [Bool.and_eq_true] at this
    exact ⟨by rw [Nat.eq_of_beq_eq_true this.1, sumK_eq], Nat.le_of_ble_eq_true this.2⟩
theorem ln_lt {d k c : Nat} (h : (L.E.getD d [])[k]? = some c) : k < L.ln d := by
  unfold ln
  rcases Nat.lt_or_ge k (L.E.getD d []).length with h1 | h1
  · exact h1
  · rw [List.getElem?_eq_none h1] at h; exact absurd h (by simp)
theorem At.lt (hf : L.Fa) {i d c : Nat} (h : L.At i d c) : i < L.N := by
  obtain ⟨hd, k, h1, h2⟩ := h
  have h3 := (hf.o d hd).2
  have h4 := ln_lt h1
  omega
theorem half_lt (hf : L.Fa) : 2 ^ (L.t - 1) < 2 ^ L.t := Nat.pow_lt_pow_right (by decide) (by have := hf.t0; omega)
/-- digits of the packed values -/
theorem row_eq (hf : L.Fa) {i j : Nat} (hi : i < L.N) (hj : j < L.N) :
    dgt L.t (L.row i) j = sumG (fun r : LC => r.g * dgt L.t r.A i * dgt L.t r.A j) L.G + sumG (fun p : LPr => dgt L.t p.A i * dgt L.t p.Q j + dgt L.t p.Q i * dgt L.t p.A j) L.P := by
  have hv := hf.v
  have hp := hf.p
  have h2 : sumG (fun r : LC => r.g * (2 ^ r.v * 2 ^ r.v)) L.G + L.P.length * 2 ^ (L.u + 1) < 2 ^ L.t := by
    have h3 := hf.b2
    have h4 := half_lt hf
    unfold rb at h3
    rw [sumR_eq] at h3
    have h3 : sumG (fun r : LC => r.g * (2 ^ r.v * 2 ^ r.v)) L.G + L.P.length * 2 ^ (L.u + 1) + (3 * L.S + L.c2) ≤ 2 ^ (L.t - 1) := h3
    omega
  -- all multiples in one list
  let M : List (Nat × Nat) := L.G.map (fun r => (r.g * dgt L.t r.A i, r.A)) ++ L.P.flatMap fun p => [(dgt L.t p.A i, p.Q), (dgt L.t p.Q i, p.A)]
  have sp : ∀ F : Nat × Nat → Nat, sumG F M = sumG (fun r : LC => F (r.g * dgt L.t r.A i, r.A)) L.G + sumG (fun p : LPr => F (dgt L.t p.A i, p.Q) + F (dgt L.t p.Q i, p.A)) L.P := by
    intro F
    show sumG F (L.G.map _ ++ L.P.flatMap _) = _
    have a1 : ∀ A B : List (Nat × Nat), sumG F (A ++ B) = sumG F A + sumG F B := by
      intro A B
      induction A with
      | nil => simp [sumG]
      | cons a A ih => show F a + sumG F (A ++ B) = _; rw [ih]; show _ = F a + sumG F A + _; omega
    rw [a1]
    congr 1
    · generalize L.G = G
      induction G with
      | nil => rfl
      | cons a A ih => show _ + sumG F (A.map _) = _; rw [ih]; rfl
    · generalize L.P = G
      induction G with
      | nil => rfl
      | cons a A ih => rw [List.flatMap_cons, a1, ih]; simp only [sumG]; omega
  have e : L.row i = sumG (fun q : Nat × Nat => q.1 * q.2) M := by
    rw [sp]; unfold row; rw [sumR_eq, sumR_eq]; rfl
  rw [e, dgt_sum L.t L.N (fun q : Nat × Nat => q.1) (fun q => q.2) M (fun j hj => ?_) j hj, sp]
  rw [sp]
  refine Nat.lt_of_le_of_lt (Nat.add_le_add (sumG_mono fun r hr => ?_) (Nat.le_trans (sumG_mono (G := fun _ => 2 ^ (L.u + 1)) fun p hq => ?_) ?_)) h2
  · show r.g * dgt L.t r.A i * dgt L.t r.A j ≤ _
    rw [Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.le_of_lt (hv r hr i hi)) (Nat.le_of_lt (hv r hr j hj)))
  · obtain ⟨a1, a2⟩ := hp p hq i hi
    obtain ⟨b1, b2⟩ := hp p hq j hj
    have c1 := Nat.mul_le_mul a1 b2
    have c2 := Nat.mul_le_mul a2 b1
    show dgt L.t p.A i * dgt L.t p.Q j + dgt L.t p.Q i * dgt L.t p.A j ≤ 2 ^ (L.u + 1)
    rw [Nat.pow_succ]; omega
  · generalize L.P = G
    induction G with
    | nil => simp [sumG]
    | cons a A ih => simp only [sumG, List.length_cons]; rw [Nat.succ_mul]; omega

theorem row_le (hf : L.Fa) {i j : Nat} (hi : i < L.N) (hj : j < L.N) : dgt L.t (L.row i) j ≤ L.rb := by
  have hv := hf.v
  have hp := hf.p
  rw [row_eq hf hi hj]
  unfold rb
  rw [sumR_eq]
  refine Nat.add_le_add (sumG_mono fun r hr => ?_) (Nat.le_trans (sumG_mono (G := fun _ => 2 ^ (L.u + 1)) fun p hq => ?_) (sumG_leC fun _ _ => Nat.le_refl _))
  · show r.g * dgt L.t r.A i * dgt L.t r.A j ≤ _
    rw [Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.le_of_lt (hv r hr i hi)) (Nat.le_of_lt (hv r hr j hj)))
  · obtain ⟨a1, a2⟩ := hp p hq i hi
    obtain ⟨b1, b2⟩ := hp p hq j hj
    have c1 := Nat.mul_le_mul a1 b2
    have c2 := Nat.mul_le_mul a2 b1
    show dgt L.t p.A i * dgt L.t p.Q j + dgt L.t p.Q i * dgt L.t p.A j ≤ 2 ^ (L.u + 1)
    rw [Nat.pow_succ]; omega
theorem go_dgt (hf : L.Fa) {j : Nat} (hj : j < L.N) : dgt L.t L.go j = sumG (fun r : LC => r.g * r.o * dgt L.t r.A j) L.G ∧ dgt L.t L.go j ≤ L.gb := by
  have hv := hf.v
  have hb : L.gb < 2 ^ L.t := by have := hf.b1; have := half_lt hf; omega
  have le : ∀ j, j < L.N → sumG (fun r : LC => r.g * r.o * dgt L.t r.A j) L.G ≤ L.gb := fun j hj => by
    unfold gb; rw [sumR_eq]
    exact sumG_mono fun r hr => Nat.mul_le_mul_left _ (Nat.le_of_lt (hv r hr j hj))
  have h := dgt_sum L.t L.N (fun r : LC => r.g * r.o) (fun r => r.A) L.G (fun j hj => Nat.lt_of_le_of_lt (le j hj) hb) j hj
  have e : L.go = sumG (fun r : LC => r.g * r.o * r.A) L.G := by unfold go; rw [sumR_eq]; rfl
  rw [e, h]; exact ⟨rfl, le j hj⟩
/-- the digits of the numbers of crossings -/
theorem cr_dgt (hf : L.Fa) {d c : Nat} : (∀ j, dgt L.t (crP L.t L.ln L.E d c) j ≤ 64) ∧
    ∀ d' k c', d' < 8 → (L.E.getD d' [])[k]? = some c' → dgt L.t (crP L.t L.ln L.E d c) (L.O.getD d' 0 + k) = crel 8 ((d' + 8 - d) % 8) (uncode c) (uncode c') := by
  have h4 := hf.b1
  have ht : ∀ e f f', crel 8 e f f' < 2 ^ L.t := fun e f f' => by
    have h1 := crel_le 8 e f f'
    have h2 : 2 ^ (L.t - 1) ≤ 2 ^ L.t := Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _)
    have h3 := Nat.mul_le_mul_right 64 (Nat.le_add_left 1 L.K)
    omega
  refine ⟨fun j => dgt_catN_le 8 0 j fun d' _ => ⟨pkl_lt (fun c' => ht _ _ _) _, dgt_pkl_le (fun c' => ht _ _ _) (fun c' => crel_le 8 _ _ _) _⟩, fun d' k c' hd' hk => ?_⟩
  have hk' := ln_lt hk
  have h1 := dgt_catN (t := L.t) (l := L.ln) (B := fun d' => pkl L.t (fun c' => crel 8 ((d' + 8 - d) % 8) (uncode c) (uncode c')) (L.E.getD d' [])) (O := fun d => sumN d L.ln) (fun d => rfl) 8 0 d' k
    (fun d' _ => pkl_lt (fun c' => ht _ _ _) _) (Nat.zero_le _) (by omega) hk'
  have e0 : sumN 0 L.ln = 0 := rfl
  rw [← (hf.o d' hd').1, e0, Nat.sub_zero] at h1
  unfold crP
  rw [h1]; exact dgt_pkl (fun c' => ht _ _ _) hk
/-- the linear terms of the coordinates for one type -/
theorem lin_id (t i : Nat) : ∀ G : List LC, lsum (fun r : LC => (r.g : Int) * (((dgt t r.A i : Int) - r.o) * ((dgt t r.A i : Int) - r.o))) G + lsum (fun r : LC => (r.g : Int) * ((r.a + r.b) * ((dgt t r.A i : Int) - r.o))) G + (sumG (fun r => Int.toNat (-lc r) * dgt t r.A i) G : Int)
    = (sumG (fun r : LC => r.g * dgt t r.A i * dgt t r.A i) G : Int) + (sumG (fun r => Int.toNat (lc r) * dgt t r.A i) G : Int) + lsum (fun r : LC => (r.g : Int) * (r.o * r.o) - r.g * ((r.a + r.b) * r.o)) G
  | [] => by simp [lsum, sumG]
  | r :: G => by
    have ih := lin_id t i G
    have h1 : ((Int.toNat (lc r) : Nat) : Int) - (Int.toNat (-lc r) : Nat) = lc r := by omega
    simp only [lsum, sumG, Int.natCast_add, Int.natCast_mul]
    have h2 : ((Int.toNat (lc r) : Nat) : Int) * (dgt t r.A i : Int) = (Int.toNat (-lc r) : Nat) * (dgt t r.A i : Int) + (r.g * (r.a + r.b - 2 * r.o)) * (dgt t r.A i : Int) := by
      rw [← Int.add_mul]; congr 1; show _ = _ + lc r; omega
    rw [h2]
    generalize ((Int.toNat (-lc r) : Nat) : Int) = z at *
    generalize (dgt t r.A i : Int) = x at *
    generalize lsum _ G = s1 at *
    generalize lsum _ G = s2 at *
    generalize lsum _ G = s3 at *
    generalize (sumG _ G : Int) = s4 at *
    generalize (sumG _ G : Int) = s5 at *
    generalize (sumG _ G : Int) = s6 at *
    grind
/-- the row as a sum over one list -/
theorem ml_row (i : Nat) : sumR (fun p : Nat × Nat => Nat.mul (dgt L.t p.1 i) p.2) L.ml = L.row i := by
  rw [sumR_eq]
  unfold ml row
  rw [sumG_append, sumG_map, sumG_flatMap, sumR_eq, sumR_eq]
  show _ = sumG _ L.G + sumG _ L.P
  congr 1
  apply sumG_congrM; intro r _
  show dgt L.t r.A i * (r.g * r.A) = r.g * dgt L.t r.A i * r.A
  rw [← Nat.mul_assoc, Nat.mul_comm (dgt L.t r.A i)]
/-- digits of the linear terms -/
theorem lin_dgt (hf : L.Fa) {i : Nat} (hi : i < L.N) : dgt L.t L.ps i = sumG (fun r => Int.toNat (lc r) * dgt L.t r.A i) L.G ∧
    dgt L.t L.ng i = sumG (fun r => Int.toNat (-lc r) * dgt L.t r.A i) L.G + sumG (fun p : LPr => 2 * p.k * dgt L.t p.Q i) L.P := by
  have h1 := hf.b3
  have h2 := hf.b4
  have hv := hf.v
  have hp := hf.p
  unfold pb at h1
  unfold nb at h2
  rw [sumR_eq] at h1
  rw [sumR_eq, sumR_eq] at h2
  have h2 : sumG (fun r : LC => Int.toNat (-lc r) * 2 ^ r.v) L.G + sumG (fun p : LPr => 2 * p.k * 2 ^ L.u) L.P < 2 ^ L.t := h2
  constructor
  · unfold ps
    rw [sumR_eq]
    exact dgt_sum L.t L.N (fun r => Int.toNat (lc r)) (fun r => r.A) L.G (fun j hj => Nat.lt_of_le_of_lt (sumG_mono fun r hr => Nat.mul_le_mul_left _ (Nat.le_of_lt (hv r hr j hj))) h1) i hi
  · have b1 : ∀ j, j < L.N → sumG (fun r => Int.toNat (-lc r) * dgt L.t r.A j) L.G ≤ sumG (fun r : LC => Int.toNat (-lc r) * 2 ^ r.v) L.G := fun j hj => sumG_mono fun r hr => Nat.mul_le_mul_left _ (Nat.le_of_lt (hv r hr j hj))
    have b2 : ∀ j, j < L.N → sumG (fun p : LPr => 2 * p.k * dgt L.t p.Q j) L.P ≤ sumG (fun p : LPr => 2 * p.k * 2 ^ L.u) L.P := fun j hj => sumG_mono fun p hq => Nat.mul_le_mul_left _ (hp p hq j hj).2
    have d1 := dgt_sum L.t L.N (fun r => Int.toNat (-lc r)) (fun r : LC => r.A) L.G (fun j hj => by have := b1 j hj; omega)
    have d2 := dgt_sum L.t L.N (fun p : LPr => 2 * p.k) (fun p => p.Q) L.P (fun j hj => by have := b2 j hj; omega)
    have e : L.ng = sumG (fun r : LC => Int.toNat (-lc r) * r.A) L.G + sumG (fun p : LPr => 2 * p.k * p.Q) L.P := by unfold ng; rw [sumR_eq, sumR_eq]; rfl
    rw [e, dgt_two (fun j hj => by rw [d1 j hj, d2 j hj]; have := b1 j hj; have := b2 j hj; omega) hi, d1 i hi, d2 i hi]
/-- the inequalities for one type -/
theorem elE_sound (hf : L.Fa) {c0 i d c : Nat} (hi : L.At i d c)
    (h : L.elE (2 ^ L.t) L.ml (vt L.t L.ln (tbl L.t L.E) d) L.go (oneN L.t L.N) (Nat.mul (Nat.pow 2 (Nat.pred L.t)) (oneN L.t L.N)) L.ps L.ng (Int.toNat L.c1) (Int.toNat (-L.c1)) (Nat.add (Nat.mul 2 L.oh) L.S)
      (Nat.add L.H (Nat.mul (Nat.add L.c2 (Nat.mul 2 L.S)) (oneN L.t L.N))) c0 i d c = true) :
    (∀ e j c', 2 * e ≤ 8 → L.At j ((d + e) % 8) c' → L.frm i j + (L.h i + L.h j) ≤ L.K * (crel 8 e (uncode c) (uncode c') : Int)) ∧
    L.frm i i + L.lin i + L.B ≤ 2 * (((L.n : Int) - 1) * L.h i) + 2 * (L.K * (crD 8 d (uncode c0) (uncode c) : Int)) + 2 * (L.k * (dgt L.t L.T i : Int)) := by
  have htp := hf.t0
  have h4 := hf.b1
  have h5 := hf.b2
  have iN := hi.lt hf
  unfold elE at h
  rw [force_eq, force_eq, force_eq, crN_vt, show sumR (fun p : Nat × Nat => Nat.mul (dg (2 ^ L.t) (Nat.mul L.t i) p.1) p.2) L.ml = L.row i from L.ml_row i, Bool.and_eq_true] at h
  obtain ⟨h1, h2⟩ := h
  have hH := hf.h
  have e2 : 2 ^ L.t = 2 * 2 ^ (L.t - 1) := by obtain ⟨s, hs⟩ : ∃ s, L.t = s + 1 := ⟨L.t - 1, by omega⟩; rw [hs, Nat.pow_succ, Nat.add_sub_cancel]; omega
  have go := fun {j : Nat} (hj : j < L.N) => go_dgt hf hj
  have one := fun {j : Nat} (hj : j < L.N) => show dgt L.t (oneN L.t L.N) j = 1 by rw [oneN_eq htp]; exact onesN_dgt _ htp _ j hj
  obtain ⟨cr64, crd⟩ := cr_dgt hf (d := d) (c := c)
  have Hi := hH i iN
  have hK := Nat.add_mul L.K 1 64
  -- the inequalities with all other types
  let CR : Nat := crP L.t L.ln L.E d c
  let k1 : Nat := dgt L.t L.go i + (L.S - dgt L.t L.H i) + (2 * L.oh + L.S)
  let k2 : Nat := L.c2 + 2 * L.S
  have key : ∀ j, j < L.N → dgt L.t (L.row i) j + dgt L.t L.H j + k2 ≤ L.K * dgt L.t CR j + dgt L.t L.go j + k1 := by
    have dZ : ∀ j, j < L.N → dgt L.t (L.K * CR + L.go + k1 * oneN L.t L.N) j = L.K * dgt L.t CR j + dgt L.t L.go j + k1 ∧ L.K * dgt L.t CR j + dgt L.t L.go j + k1 < 2 ^ (L.t - 1) := by
      have bd : ∀ j, j < L.N → L.K * dgt L.t CR j + dgt L.t L.go j + k1 < 2 ^ (L.t - 1) := fun j hj => by
        have b1 := Nat.mul_le_mul_left L.K (cr64 j)
        have b1 : L.K * dgt L.t CR j ≤ L.K * 64 := b1
        have b2 := (go hj).2
        have b3 := (go iN).2
        show _ + (dgt L.t L.go i + (L.S - dgt L.t L.H i) + (2 * L.oh + L.S)) < _
        omega
      intro j hj
      refine ⟨?_, bd j hj⟩
      have := dgt_sum L.t L.N (fun p : Nat × Nat => p.1) (fun p => p.2) [(L.K, CR), (1, L.go), (k1, oneN L.t L.N)] (fun j hj => by
        simp only [sumG]; rw [one hj]; have := bd j hj; omega) j hj
      simp only [sumG] at this
      rw [one hj, show L.K * CR + (1 * L.go + (k1 * oneN L.t L.N + 0)) = L.K * CR + L.go + k1 * oneN L.t L.N by omega] at this
      rw [this]; omega
    have dW : ∀ j, j < L.N → dgt L.t (L.row i + L.H + k2 * oneN L.t L.N) j = dgt L.t (L.row i) j + dgt L.t L.H j + k2 ∧ dgt L.t (L.row i) j + dgt L.t L.H j + k2 ≤ 2 ^ (L.t - 1) := by
      have bd : ∀ j, j < L.N → dgt L.t (L.row i) j + dgt L.t L.H j + k2 ≤ 2 ^ (L.t - 1) := fun j hj => by
        have b1 := row_le hf iN hj
        have b2 := hH j hj
        show _ + (L.c2 + 2 * L.S) ≤ _
        omega
      intro j hj
      refine ⟨?_, bd j hj⟩
      have := dgt_sum L.t L.N (fun p : Nat × Nat => p.1) (fun p => p.2) [(1, L.row i), (1, L.H), (k2, oneN L.t L.N)] (fun j hj => by
        simp only [sumG]; rw [one hj]; have := bd j hj; have := Nat.pow_pos (n := L.t - 1) (show 0 < 2 by decide); omega) j hj
      simp only [sumG] at this
      rw [one hj, show 1 * L.row i + (1 * L.H + (k2 * oneN L.t L.N + 0)) = L.row i + L.H + k2 * oneN L.t L.N by omega] at this
      rw [this]; omega
    intro j hj
    have h6 := ok_cmp (Z := L.K * CR + L.go + k1 * oneN L.t L.N) (W := L.row i + L.H + k2 * oneN L.t L.N) htp (by omega) (by
      have e : L.K * CR + L.go + k1 * oneN L.t L.N + 2 ^ (L.t - 1) * oneN L.t L.N - (L.row i + L.H + k2 * oneN L.t L.N) = (L.K * CR + L.go) + (k1 * oneN L.t L.N + 2 ^ (L.t - 1) * oneN L.t L.N) - (L.row i + (L.H + k2 * oneN L.t L.N)) := by rw [Nat.add_assoc, Nat.add_assoc (L.row i)]
      rw [e]; exact h1) (fun j hj => by rw [(dZ j hj).1]; exact (dZ j hj).2) (fun j hj => by rw [(dW j hj).1]; exact (dW j hj).2) hj
    rw [(dZ j hj).1, (dW j hj).1] at h6; exact h6
  constructor
  · intro e j c' he hj
    have hd := hi.1
    have jN := hj.lt hf
    have h6 := key _ jN
    have hj' := hj
    obtain ⟨hd', k, hk, rfl⟩ := hj'
    rw [show dgt L.t CR (L.O.getD ((d + e) % 8) 0 + k) = crel 8 (((d + e) % 8 + 8 - d) % 8) (uncode c) (uncode c') from crd _ k c' hd' hk, show ((d + e) % 8 + 8 - d) % 8 = e by omega, row_eq hf iN jN, (go jN).1] at h6
    generalize L.O.getD ((d + e) % 8) 0 + k = j at *
    have h7 : _ + (L.c2 + 2 * L.S) ≤ _ + (dgt L.t L.go i + (L.S - dgt L.t L.H i) + (2 * L.oh + L.S)) := h6
    rw [(go iN).1] at h7
    have h8 := Int.ofNat_le.mpr h7
    have h9 := dot_shift L.t i j L.G
    have s1 : ((L.S - dgt L.t L.H i : Nat) : Int) = (L.S : Int) - dgt L.t L.H i := Int.ofNat_sub Hi
    have s2 : (L.c2 : Int) = (sumG (fun r : LC => r.g * (r.o * r.o)) L.G : Nat) := by unfold c2; rw [sumR_eq]; rfl
    have s3 := sumG_int (fun p : LPr => dgt L.t p.A i * dgt L.t p.Q j + dgt L.t p.Q i * dgt L.t p.A j) L.P
    rw [lsum_ext (fun p : LPr => by rw [Int.natCast_add, Int.natCast_mul, Int.natCast_mul]) L.P] at s3
    simp only [Int.natCast_add, Int.natCast_mul, s1, s2, s3] at h8
    show lsum (fun r : LC => (r.g : Int) * (((dgt L.t r.A i : Int) - r.o) * ((dgt L.t r.A j : Int) - r.o))) L.G + lsum (fun p : LPr => (dgt L.t p.A i : Int) * dgt L.t p.Q j + dgt L.t p.Q i * dgt L.t p.A j) L.P
      + (((dgt L.t L.H i : Int) - L.oh) + ((dgt L.t L.H j : Int) - L.oh)) ≤ _
    omega
  · have h3 := Nat.le_of_ble_eq_true h2
    obtain ⟨m1, m2⟩ := lin_dgt hf iN
    have h3 : dgt L.t (L.row i) i + dgt L.t L.ps i + Int.toNat L.c1 + 2 * dgt L.t L.H i ≤ dgt L.t L.ng i + 2 * L.n * dgt L.t L.H i + (2 * (L.K * crD 8 d (uncode c0) (uncode c) + L.k * dgt L.t L.T i) + Int.toNat (-L.c1)) := h3
    rw [row_eq hf iN iN, m1, m2] at h3
    have h3 := Int.ofNat_le.mpr h3
    have l1 := lin_id L.t i L.G
    have l2 : lsum (fun p : LPr => (dgt L.t p.A i : Int) * dgt L.t p.Q i + dgt L.t p.Q i * dgt L.t p.A i) L.P = ((sumG (fun p : LPr => dgt L.t p.A i * dgt L.t p.Q i + dgt L.t p.Q i * dgt L.t p.A i) L.P : Nat) : Int) := by
      rw [sumG_int]; apply lsum_ext; intro p
      rw [Int.natCast_add, Int.natCast_mul, Int.natCast_mul]
    have l3 : lsum (fun p : LPr => -(2 * p.k) * (dgt L.t p.Q i : Int)) L.P = -((sumG (fun p : LPr => 2 * p.k * dgt L.t p.Q i) L.P : Nat) : Int) := by
      rw [sumG_int]
      generalize L.P = P
      induction P with
      | nil => rfl
      | cons p P ih => simp only [lsum]; rw [ih, Int.natCast_mul, Int.natCast_mul]; grind
    have l4 : ((Int.toNat L.c1 : Nat) : Int) - (Int.toNat (-L.c1) : Nat) = lsum (fun r : LC => (r.g : Int) * (r.o * r.o) - r.g * ((r.a + r.b) * r.o)) L.G + L.B + 2 * (((L.n : Int) - 1) * L.oh) := by
      show _ = L.c1; omega
    unfold frm lin h
    rw [l2, l3]
    show lsum (fun r : LC => (r.g : Int) * (((dgt L.t r.A i : Int) - r.o) * ((dgt L.t r.A i : Int) - r.o))) L.G + _ + (lsum (fun r : LC => (r.g : Int) * ((r.a + r.b) * ((dgt L.t r.A i : Int) - r.o))) L.G + _) + L.B ≤ 2 * (((L.n : Int) - 1) * ((dgt L.t L.H i : Int) - L.oh)) + _ + _
    simp only [Int.natCast_add, Int.natCast_mul] at h3
    generalize lsum _ L.G = s1 at *
    generalize lsum _ L.G = s2 at *
    generalize lsum _ L.G = s3 at *
    generalize (sumG _ L.G : Int) = s4 at *
    generalize (sumG _ L.G : Int) = s5 at *
    generalize (sumG _ L.G : Int) = s6 at *
    generalize (sumG _ L.P : Int) = s7 at *
    generalize (sumG _ L.P : Int) = s8 at *
    generalize ((Int.toNat L.c1 : Nat) : Int) = s9 at *
    generalize ((Int.toNat (-L.c1) : Nat) : Int) = s10 at *
    grind
theorem covP_sound {E : List (List Nat)} {Pa : List (Nat × Nat × Nat)} (h : covP E Pa = true) {d k c : Nat} (hd : d < 8) (hk : (E.getD d [])[k]? = some c) : ∃ q, q ∈ Pa ∧ q.1 = d ∧ q.2.1 ≤ k ∧ k < q.2.1 + q.2.2 := by
  have h1 : k < (E.getD d []).length := by
    rcases Nat.lt_or_ge k (E.getD d []).length with h | h
    · exact h
    · rw [List.getElem?_eq_none h] at hk; exact absurd hk (by simp)
  have h2 := List.all_eq_true.mp (List.all_eq_true.mp h d (List.mem_range.mpr hd)) k (List.mem_range.mpr h1)
  rw [List.any_eq_true] at h2
  obtain ⟨q, h3, h4⟩ := h2
  rw [Bool.and_eq_true, Bool.and_eq_true] at h4
  exact ⟨q, h3, Nat.eq_of_beq_eq_true h4.1, Nat.le_of_ble_eq_true h4.2.1, Nat.le_of_ble_eq_true h4.2.2⟩
theorem flip8 : Flip 8 := by decide
/-- the certificate is correct if the tests for all ranges succeed -/
theorem okR_sound {c0 : Nat} {Pa : List (Nat × Nat × Nat)} (hF : L.factD = true) (hc : covP L.E Pa = true) (h : ∀ q, q ∈ Pa → ∃ Pb, q ∈ Pb ∧ L.okR c0 Pb = true) : L.Ok c0 := by
  have hf := fact_parts hF
  have key : ∀ i d c, L.At i d c → (∀ e j c', 2 * e ≤ 8 → L.At j ((d + e) % 8) c' → L.frm i j + (L.h i + L.h j) ≤ L.K * (crel 8 e (uncode c) (uncode c') : Int)) ∧
      L.frm i i + L.lin i + L.B ≤ 2 * (((L.n : Int) - 1) * L.h i) + 2 * (L.K * (crD 8 d (uncode c0) (uncode c) : Int)) + 2 * (L.k * (dgt L.t L.T i : Int)) := fun i d c hi => by
    obtain ⟨h1, k, h2, h3⟩ := hi
    obtain ⟨q, q1, q2, q3, q4⟩ := covP_sound hc h1 h2
    obtain ⟨Pb, q5, q6⟩ := h q q1
    unfold okR at q6
    rw [ev_eq, force_eq, evLL_eq, evN_eq, evL_eq, force_eq, force_eq, force_eq, force_eq, force_eq, force_eq, force_eq, force_eq, force_eq] at q6
    have h4 := allL_sound q6 q q5
    rw [evLL_eq] at h4
    have ev : vt L.t (fun d => ((List.range 8).map L.ln).getD d 0) (tbl L.t L.E) q.1 = vt L.t L.ln (tbl L.t L.E) q.1 := by
      have e8 : ∀ d, d < 8 → ((List.range 8).map L.ln).getD d 0 = L.ln d := fun d hd => by
        rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hd]; rfl
      unfold vt
      apply List.map_congr_left; intro a _
      apply List.map_congr_left; intro p _
      exact catN_len 8 0 fun d hd => e8 d (by omega)
    rw [ev] at h4
    have h5 : (((L.E.getD q.1 []).drop q.2.1).take q.2.2)[k - q.2.1]? = some c := by
      rw [List.getElem?_take_of_lt (by omega), List.getElem?_drop, show q.2.1 + (k - q.2.1) = k by omega, q2]; exact h2
    have h6 := allX_sound h4 (k - q.2.1) c h5
    rw [show Nat.add (L.O.getD q.1 0) q.2.1 + (k - q.2.1) = i by show L.O.getD q.1 0 + q.2.1 + (k - q.2.1) = i; rw [h3, q2]; omega, q2] at h6
    exact elE_sound hf ⟨h1, k, h2, h3⟩ h6
  refine ⟨hf.sh, fun i d c i' d' c' h h' => ?_, fun i d c hi => (key i d c hi).2⟩
  rcases cr_half flip8 ⟨d, c, []⟩ ⟨d', c', []⟩ h.1 h'.1 with ⟨e, h1, h2, h3⟩ | ⟨e, h1, h2, h3⟩
  · rw [h3]
    have h2 : (d + e) % 8 = d' := h2
    subst h2; exact (key i d c h).1 e i' c' h1 h'
  · rw [h3]
    have h2 : (d' + e) % 8 = d := h2
    subst h2
    rw [frm_symm, Int.add_comm (L.h i)]; exact (key i' d' c' h').1 e i c h1 h
/-- all types of the lists -/
def allR (E : List (List Nat)) : List (Nat × Nat × Nat) := (List.range 8).map fun d => (d, 0, (E.getD d []).length)
noncomputable def okD (L : LocC) (c0 : Nat) : Bool := and L.factD (and (covP L.E (allR L.E)) (L.okR c0 (allR L.E)))
theorem okD_sound {c0 : Nat} (h : L.okD c0 = true) : L.Ok c0 := by
  unfold okD at h
  rw [Bool.and_eq_true, Bool.and_eq_true] at h
  exact okR_sound h.1 h.2.1 fun q hq => ⟨_, hq, h.2.2⟩
end LocC
end BookCrossing.Cyclic
