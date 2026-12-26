import BookCrossing.Finite.Search
/-! The search is correct: if it is successful, all sets of 7 or 8 types have at least the cost that is stated. -/
namespace BookCrossing.Finite
open BookCrossing.K6.Exact (pk pk_nil pk_succ pk_congr pk_add pk_smul pk_dig pk_and pk_xor pk_op pk_mark pk_lt pk_ones pk_append)

theorem force_eq {α : Type} (n : Nat) (f : Nat → α) : force n f = f n := by cases n <;> rfl
theorem an_eq (a b : Bool) : an a b = (a && b) := by cases a <;> rfl
theorem oo_eq (a b : Bool) : oo a b = (a || b) := by cases a <;> rfl
theorem im_eq (a b : Bool) : im a b = (!a || b) := by cases a <;> rfl
theorem beq_true {a b : Nat} (h : Nat.beq a b = true) : a = b := Nat.eq_of_beq_eq_true h
theorem ble_true {a b : Nat} (h : Nat.ble a b = true) : a ≤ b := Nat.le_of_ble_eq_true h

/-! ### Marks -/
def mark (W t : Nat) : Bool := W.testBit (9 * t + 8)
theorem mark_xor (a b s : Nat) : mark (Nat.xor a b) s = (mark a s ^^ mark b s) := Nat.testBit_xor _ _ _
theorem mark_land (a b s : Nat) : mark (Nat.land a b) s = (mark a s && mark b s) := Nat.testBit_and _ _ _
theorem mark_zero (s : Nat) : mark 0 s = false := Nat.zero_testBit _
theorem mark_bit (s t : Nat) : mark (bit s) t = decide (s = t) := by
  show (2 ^ (9 * s + 8)).testBit (9 * t + 8) = _
  rw [Nat.testBit_two_pow]
  by_cases h : s = t
  · rw [h]; simp
  · rw [decide_eq_false h, decide_eq_false (by omega)]

theorem loop_sound {p TB : Nat} {proc : Nat → Nat → Bool} : ∀ (fuel W : Nat), loop p TB proc fuel W = true → ∀ t, mark W t = true → proc (bit t) t = true
  | 0, W, h, t, ht => by
    have h : W = 0 := beq_true h
    rw [h, mark_zero] at ht; exact absurd ht (by decide)
  | fuel + 1, W, h, t, ht => by
    have h : oo (Nat.beq W 0) (force (Nat.land W (Nat.sub W 1)) fun W1 => force (Nat.xor W W1) fun L => force (pos p TB L) fun s => an (Nat.beq L (bit s)) (an (proc L s) (loop p TB proc fuel W1))) = true := h
    rw [oo_eq, force_eq, force_eq, force_eq, an_eq, an_eq, Bool.or_eq_true, Bool.and_eq_true, Bool.and_eq_true] at h
    rcases h with h | ⟨h1, h2, h3⟩
    · rw [beq_true h, mark_zero] at ht; exact absurd ht (by decide)
    · have h1 := beq_true h1
      generalize pos p TB (Nat.xor W (Nat.land W (Nat.sub W 1))) = s at h1 h2
      have h4 := mark_xor W (Nat.land W (Nat.sub W 1)) t
      rw [h1] at h2 h4
      rw [mark_bit, ht] at h4
      by_cases e : s = t
      · rw [e] at h2; exact h2
      · rw [decide_eq_false e] at h4
        refine loop_sound fuel _ h3 t ?_
        cases c : mark (Nat.land W (Nat.sub W 1)) t
        · rw [c] at h4; exact absurd h4 (by decide)
        · rfl

/-! ### Digits -/
theorem digits (x : Nat) : ∀ n, x % 2 ^ (9 * n) = pk n fun j => x / 2 ^ (9 * j) % 512
  | 0 => by rw [pk_nil]; exact Nat.mod_one x
  | n + 1 => by rw [pk_succ, ← digits x n, Nat.mul_add 9, Nat.pow_add, Nat.mod_mul]
theorem pk_sub {n : Nat} {F G : Nat → Nat} (h : ∀ i, i < n → G i ≤ F i) : pk n F - pk n G = pk n fun i => F i - G i := by
  have e : pk n F = pk n (fun i => F i - G i) + pk n G := by
    rw [← pk_add]; apply pk_congr; intro i hi; have := h i hi; omega
  rw [e, Nat.add_sub_cancel]
theorem pk_or {n : Nat} {F G : Nat → Nat} (hF : ∀ i, i < n → F i < 512) (hG : ∀ i, i < n → G i < 512) : pk n F ||| pk n G = pk n fun i => F i ||| G i :=
  pk_op (· || ·) (· ||| ·) (fun x y i => Nat.testBit_or x y i) (fun hx hy => Nat.or_lt_two_pow hx hy) rfl hF hG
theorem pk_zeros : ∀ n, pk n (fun _ => 0) = 0
  | 0 => pk_nil _
  | n + 1 => by rw [pk_succ, pk_zeros n]; rfl
/-- the first `k` digits -/
theorem pk_low (F : Nat → Nat) (k : Nat) : ∀ d, pk (k + d) (fun i => if i < k then F i else 0) = pk k F := by
  intro d
  rw [pk_append]
  have h1 : pk k (fun i => if i < k then F i else 0) = pk k F := pk_congr fun i hi => ite_eq_left hi
  have h2 : pk d (fun i => if k + i < k then F (k + i) else 0) = 0 := 
    (pk_congr fun i _ => by show (if k + i < k then F (k + i) else 0) = 0; rw [ite_eq_right (by omega)]).trans (pk_zeros d)
  rw [h1, h2]; omega
theorem pk_one {n t : Nat} (h : t < n) (a : Nat) : pk n (fun i => if i = t then a else 0) = 2 ^ (9 * t) * a := by
  obtain ⟨d, rfl⟩ : ∃ d, n = t + 1 + d := ⟨n - t - 1, by omega⟩
  rw [pk_append, pk_succ]
  have h1 : pk t (fun i => if i = t then a else 0) = 0 := (pk_congr fun i hi => by show (if i = t then a else 0) = 0; rw [ite_eq_right (by omega)]).trans (pk_zeros t)
  have h2 : pk d (fun i => if t + 1 + i = t then a else 0) = 0 := (pk_congr fun i _ => by show (if t + 1 + i = t then a else 0) = 0; rw [ite_eq_right (by omega)]).trans (pk_zeros d)
  rw [h1, h2, ite_eq_left rfl]; omega
theorem and256 : ∀ x, x < 512 → x &&& 256 = if 256 ≤ x then 256 else 0 := by decide +kernel

/-! ### Cost matrices -/
/-- a cost matrix, given by its rows as one number with digits of 9 bits -/
structure Mat where
  N : Nat
  R : Nat
namespace Mat
def D (A : Mat) (i j : Nat) : Nat := bif Nat.blt i A.N && Nat.blt j A.N then A.R / 2 ^ (9 * A.N * i) / 2 ^ (9 * j) % 512 else 0
/-- the matrix is symmetric with entries at most 18 -/
def check (A : Mat) : Bool := (List.range A.N).all fun i => (List.range A.N).all fun j => Nat.beq (A.D i j) (A.D j i) && Nat.ble (A.D i j) 18
theorem D_out {A : Mat} {i j : Nat} (h : ¬ (i < A.N ∧ j < A.N)) : A.D i j = 0 := by
  unfold D
  have : (Nat.blt i A.N && Nat.blt j A.N) = false := by
    rw [Bool.and_eq_false_iff]
    by_cases c : i < A.N
    · right; cases e : Nat.blt j A.N
      · rfl
      · exact absurd ⟨c, Nat.le_of_ble_eq_true e⟩ h
    · left; cases e : Nat.blt i A.N
      · rfl
      · exact absurd (Nat.le_of_ble_eq_true e) c
  rw [this]; rfl
theorem D_in {A : Mat} {i j : Nat} (hi : i < A.N) (hj : j < A.N) : A.D i j = A.R / 2 ^ (9 * A.N * i) / 2 ^ (9 * j) % 512 := by
  unfold D
  have h1 : Nat.blt i A.N = true := Nat.ble_eq_true_of_le hi
  have h2 : Nat.blt j A.N = true := Nat.ble_eq_true_of_le hj
  rw [h1, h2]; rfl
theorem check_spec {A : Mat} (h : A.check = true) : (∀ i j, A.D i j = A.D j i) ∧ ∀ i j, A.D i j ≤ 18 := by
  unfold check at h
  rw [List.all_eq_true] at h
  have key : ∀ i j, i < A.N → j < A.N → A.D i j = A.D j i ∧ A.D i j ≤ 18 := by
    intro i j hi hj
    have h1 := h i (List.mem_range.mpr hi)
    rw [List.all_eq_true] at h1
    have h2 := h1 j (List.mem_range.mpr hj)
    rw [Bool.and_eq_true] at h2
    exact ⟨beq_true h2.1, ble_true h2.2⟩
  constructor
  · intro i j
    by_cases c : i < A.N ∧ j < A.N
    · exact (key i j c.1 c.2).1
    · rw [D_out c, D_out fun h => c ⟨h.2, h.1⟩]
  · intro i j
    by_cases c : i < A.N ∧ j < A.N
    · exact (key i j c.1 c.2).2
    · rw [D_out c]; exact Nat.zero_le _
end Mat

/-- the numbers used by the search -/
structure Par (A : Mat) (w O H M E : Nat) : Prop where
  sym : ∀ i j, A.D i j = A.D j i
  le : ∀ i j, A.D i j ≤ 18
  w : w = 9 * A.N
  O : O = pk A.N fun _ => 1
  H : H = pk A.N fun _ => 256
  M : M = 2 ^ (9 * A.N) - 1
  E : E = pk A.N fun y => 255 + A.D y y

section
variable {A : Mat} {w O H M E : Nat} (P : Par A w O H M E)
include P
theorem row_eq {s : Nat} (hs : s < A.N) : row w M A.R s = pk A.N (A.D s) := by
  show (A.R >>> (w * s)) &&& M = _
  rw [P.M, Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow, P.w, digits]
  exact pk_congr fun j hj => (Mat.D_in hs hj).symm
omit P in
theorem dg_eq {n v s : Nat} {F : Nat → Nat} (hv : v = pk n F) (hF : ∀ i, i < n → F i < 512) (hs : s < n) : dg v s = F s := by
  show (v >>> (9 * s)) &&& (2 ^ 9 - 1) = _
  rw [Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow, hv]; exact pk_dig hF hs
theorem mark_H {t : Nat} (ht : t < A.N) : mark H t = true := by
  unfold mark; rw [P.H, pk_mark (fun _ _ => by decide) ht]; rfl
theorem mark_geq {u b : Nat} {F : Nat → Nat} (hu : u = pk A.N F) (hF : ∀ i, i < A.N → F i < 256) (hb : b ≤ 256) {t : Nat} (ht : t < A.N) : mark (geq O H u b) t = decide (b ≤ F t) := by
  unfold geq
  rw [mark_land, mark_H P ht, Bool.and_true]
  show mark (u + (256 - b) * O) t = _
  rw [P.O, hu, ← pk_smul, ← pk_add]
  unfold mark
  rw [pk_mark (fun i hi => by have := hF i hi; omega) ht]
  by_cases c : b ≤ F t
  · rw [decide_eq_true c, decide_eq_true (by omega)]
  · rw [decide_eq_false c, decide_eq_false (by omega)]
theorem mark_leq {v b : Nat} {F : Nat → Nat} (hv : v = pk A.N F) (hF : ∀ i, i < A.N → F i < 256) (hb : b < 256) {t : Nat} (ht : t < A.N) : mark (leq O H v b) t = decide (F t ≤ b) := by
  unfold leq
  rw [mark_xor, mark_H P ht, mark_geq P hv hF hb ht]
  by_cases c : F t ≤ b
  · rw [decide_eq_true c, decide_eq_false (by omega)]; rfl
  · rw [decide_eq_false c, decide_eq_true (by omega)]; rfl
theorem leaf_sound {lo hi c v : Nat} {F : Nat → Nat} (hv : v = pk A.N F) (hF : ∀ i, i < A.N → F i < 256) (hhi : hi ≤ 256) (h : leaf O H lo hi c v = true) : lo ≤ c ∧ ∀ t, t < A.N → hi ≤ F t + c := by
  unfold leaf at h
  rw [an_eq, Bool.and_eq_true] at h
  refine ⟨ble_true h.1, fun t ht => ?_⟩
  have h1 := mark_geq P hv hF (b := hi - c) (by omega) ht
  have h2 : geq O H v (hi - c) = H := beq_true h.2
  rw [h2, mark_H P ht] at h1
  have := of_decide_eq_true h1.symm
  omega

/-- the test succeeds for the last element of a set -/
theorem canon_complete {S : List Nat} {t v' : Nat} {B : Nat → Nat} (hS : S.length ≤ 6) (ht : t < A.N) (hv : v' = pk A.N (cs A.D (t :: S)))
    (hB : ∀ y, y < A.N → B y = 0 ∨ (B y = 256 ∧ y ∈ S)) (hc : Canon A.D S t) : canon O E (pk A.N B) (bit t) (cs A.D S t) v' = true := by
  have h1 : Nat.div (Nat.mul 2 (bit t)) 511 = pk A.N fun i => if i < t + 1 then 1 else 0 := by
    obtain ⟨d, hd⟩ : ∃ d, A.N = t + 1 + d := ⟨A.N - t - 1, by omega⟩
    rw [hd, pk_low (fun _ => 1)]
    have h2 := pk_ones (t + 1)
    show 2 * 2 ^ (9 * t + 8) / 511 = _
    have h3 : 2 ^ (9 * (t + 1)) = 2 ^ (9 * t + 8) * 2 := Nat.pow_succ ..
    rw [Nat.mul_comm, ← h3, ← h2]; omega
  have hd := cs_le P.le t S
  have hy : ∀ y, cs A.D (t :: S) y ≤ 18 * 7 := fun y => by
    have := cs_le P.le y (t :: S); simp only [List.length_cons] at this; omega
  have h2 : Nat.sub (Nat.add (Nat.add E (Nat.mul (cs A.D S t) O)) (Nat.div (Nat.mul 2 (bit t)) 511)) v'
      = pk A.N fun y => 255 + A.D y y + cs A.D S t * 1 + (if y < t + 1 then 1 else 0) - cs A.D (t :: S) y := by
    rw [h1, P.E, P.O, hv]
    show pk A.N (fun y => 255 + A.D y y) + cs A.D S t * pk A.N (fun _ => 1) + pk A.N (fun i => if i < t + 1 then 1 else 0) - pk A.N (cs A.D (t :: S)) = _
    rw [← pk_smul, ← pk_add, ← pk_add]
    exact pk_sub fun y _ => by have := hy y; omega
  unfold canon
  rw [h2]
  suffices h : Nat.land (pk A.N fun y => 255 + A.D y y + cs A.D S t * 1 + (if y < t + 1 then 1 else 0) - cs A.D (t :: S) y) (pk A.N B) = pk A.N B by rw [h]; exact Nat.beq_refl _
  show pk A.N _ &&& pk A.N B = pk A.N B
  have hl : ∀ y, y < A.N → 255 + A.D y y + cs A.D S t * 1 + (if y < t + 1 then 1 else 0) - cs A.D (t :: S) y < 512 := by
    intro y _
    have := P.le y y
    split <;> omega
  rw [pk_and hl fun y hy => by rcases hB y hy with e | ⟨e, _⟩ <;> rw [e] <;> decide]
  apply pk_congr; intro y hyN
  rcases hB y hyN with e | ⟨e, he⟩
  · rw [e]; exact Nat.and_zero _
  · rw [e, and256 _ (hl y hyN)]
    have h3 := hc y he
    apply ite_eq_left
    simp only [cs]
    split <;> split at h3 <;> omega
end
end BookCrossing.Finite
