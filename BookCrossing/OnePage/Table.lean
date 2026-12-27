import BookCrossing.OnePage.Bits
import BookCrossing.Num.Tree
import BookCrossing.Sums
/-! Tables of products. A row of a table stores, for every gap, three functions of `m` truth values with values between `-32768` and `32767`.
`tabT` is the packed form of the sum of the products over all rows. -/
namespace BookCrossing.OnePage
open BookCrossing

/-! ## Packing of integer valued functions -/
def packZ (b : Nat) : (d : Nat) → ((Nat → Bool) → Int) → Int
  | 0, F => F zero
  | d + 1, F => packZ b d (fun f => F (upd f d false)) + (W b d : Int) * packZ b d (fun f => F (upd f d true))
theorem packZ_congr {b : Nat} : ∀ {d : Nat} {F G : (Nat → Bool) → Int}, (∀ f, Low d f → F f = G f) → packZ b d F = packZ b d G
  | 0, _, _, h => h _ fun _ _ => rfl
  | d + 1, F, G, h => by
    simp only [packZ]
    rw [packZ_congr fun f hf => h _ (low_upd hf false), packZ_congr fun f hf => h _ (low_upd hf true)]
theorem packZ_add (b : Nat) : ∀ (d : Nat) (F G : (Nat → Bool) → Int), packZ b d (fun f => F f + G f) = packZ b d F + packZ b d G
  | 0, _, _ => rfl
  | d + 1, F, G => by
    simp only [packZ, packZ_add b d, Int.mul_add]; omega
theorem packZ_nat (b : Nat) : ∀ (d : Nat) (F : (Nat → Bool) → Nat), packZ b d (fun f => (F f : Int)) = (pack b d F : Nat)
  | 0, _ => rfl
  | d + 1, F => by
    simp only [packZ, pack, packZ_nat b d, Int.natCast_add, Int.natCast_mul]
theorem packZ_smul (b : Nat) (c : Int) : ∀ (d : Nat) (F : (Nat → Bool) → Int), packZ b d (fun f => c * F f) = c * packZ b d F
  | 0, _ => rfl
  | d + 1, F => by
    simp only [packZ, packZ_smul b c d, Int.mul_add]
    rw [Int.mul_left_comm]
theorem packZ_lsum {ρ : Type} (b d : Nat) (F : ρ → (Nat → Bool) → Int) : ∀ L : List ρ, packZ b d (fun f => lsum (fun r => F r f) L) = lsum (fun r => packZ b d (F r)) L
  | [] => by
    have := packZ_nat b d fun _ => 0
    rw [pack_zero] at this; exact this
  | r :: L => by
    simp only [lsum]
    rw [packZ_add b d (F r) fun f => lsum (fun r => F r f) L, packZ_lsum b d F L]
/-- The product of a function of the first `m` arguments and a function of the others is packed into the product of two numbers. -/
theorem packZ_mul (b m : Nat) (A : (Nat → Bool) → Int) (hA : ∀ f n x, m ≤ n → A (upd f n x) = A f) :
    ∀ (d : Nat) (B : (Nat → Bool) → Int), packZ b (m + d) (fun f => A f * B fun n => f (n + m)) = packZ b m A * packZ (b * 2 ^ m) d B
  | 0, B => by
    show packZ b m _ = packZ b m A * B zero
    rw [Int.mul_comm, ← packZ_smul]
    apply packZ_congr
    intro f hf
    rw [Int.mul_comm]; congr 2
    funext n; exact hf _ (by omega)
  | d + 1, B => by
    have e : ∀ f x, (fun n => upd f (m + d) x (n + m)) = upd (fun n => f (n + m)) d x := by
      intro f x; funext n
      by_cases h : n = d
      · subst h; rw [Nat.add_comm n m, upd_same, upd_same]
      · rw [upd_ne _ _ h, upd_ne _ _ (show n + m ≠ m + d by omega)]
    have h0 := packZ_mul b m A hA d fun f => B (upd f d false)
    have h1 := packZ_mul b m A hA d fun f => B (upd f d true)
    show packZ b (m + d) (fun f => A (upd f (m + d) false) * B fun n => upd f (m + d) false (n + m)) + (W b (m + d) : Int) * packZ b (m + d) (fun f => A (upd f (m + d) true) * B fun n => upd f (m + d) true (n + m)) =
      packZ b m A * (packZ (b * 2 ^ m) d (fun f => B (upd f d false)) + (W (b * 2 ^ m) d : Int) * packZ (b * 2 ^ m) d (fun f => B (upd f d true)))
    simp only [e, hA _ _ _ (Nat.le_add_right m d), h0, h1, W_wide, Int.mul_add]
    rw [Int.mul_left_comm]

theorem nsum_int {ι : Type} (F : ι → Nat) : ∀ L : List ι, ((nsum F L : Nat) : Int) = lsum (fun a => (F a : Int)) L
  | [] => rfl
  | a :: L => by
    show ((F a + nsum F L : Nat) : Int) = (F a : Int) + lsum (fun a => (F a : Int)) L
    rw [Int.natCast_add, nsum_int F L]
/-- packed form of the function `1` -/
def rep (b : Nat) : Nat → Nat
  | 0 => 1
  | d + 1 => Nat.add (rep b d) (Nat.mul (W b d) (rep b d))
theorem rep_eq (b : Nat) : ∀ d, rep b d = pack b d fun _ => 1
  | 0 => rfl
  | d + 1 => by
    show rep b d + W b d * rep b d = _
    rw [rep_eq b d]; rfl
theorem pack_const (b c d : Nat) : pack b d (fun _ => c) = c * rep b d := by
  have h := pack_smul b c d fun _ => 1
  rw [← rep_eq] at h; simpa using h
theorem packZ_const (b d : Nat) (c : Int) : packZ b d (fun _ => c) = c * (rep b d : Nat) := by
  have h := packZ_smul b c d fun _ => ((1 : Nat) : Int)
  rw [packZ_nat, ← rep_eq] at h; simpa using h

/-! ## Digits of a number -/
def dig (b : Nat) : (d : Nat) → Nat → (Nat → Bool) → Nat
  | 0, x, _ => x
  | d + 1, x, f => dig b d (bif f d then x / W b d else x % W b d) f
theorem dig_congr (b : Nat) : ∀ (d x : Nat) (f f' : Nat → Bool), (∀ n, n < d → f n = f' n) → dig b d x f = dig b d x f'
  | 0, _, _, _, _ => rfl
  | d + 1, x, f, f', h => by
    show dig b d (bif f d then _ else _) f = dig b d (bif f' d then _ else _) f'
    rw [h d (Nat.lt_succ_self d)]
    exact dig_congr b d _ f f' fun n hn => h n (Nat.lt_succ_of_lt hn)
theorem dig_lt (b : Nat) : ∀ (d x : Nat) (f : Nat → Bool), x < W b d → dig b d x f < 2 ^ b
  | 0, x, _, h => by rw [W_zero] at h; exact h
  | d + 1, x, f, h => by
    rw [W_succ] at h
    apply dig_lt b d
    cases f d
    · exact Nat.mod_lt _ (W_pos b d)
    · exact Nat.div_lt_of_lt_mul h
theorem pack_dig (b : Nat) : ∀ d x : Nat, x < W b d → pack b d (dig b d x) = x
  | 0, _, _ => rfl
  | d + 1, x, h => by
    rw [W_succ] at h
    have h0 := pack_dig b d (x % W b d) (Nat.mod_lt _ (W_pos b d))
    have h1 := pack_dig b d (x / W b d) (Nat.div_lt_of_lt_mul h)
    have e : ∀ (y : Bool) (f : Nat → Bool), dig b (d + 1) x (upd f d y) = dig b d (bif y then x / W b d else x % W b d) f := by
      intro y f
      show dig b d (bif upd f d y d then _ else _) (upd f d y) = _
      rw [upd_same]
      exact dig_congr b d _ _ _ fun n hn => upd_ne _ _ (Nat.ne_of_lt hn)
    show pack b d (fun f => dig b (d + 1) x (upd f d false)) + W b d * pack b d (fun f => dig b (d + 1) x (upd f d true)) = x
    simp only [e, Bool.cond_false, Bool.cond_true]
    rw [h0, h1]; exact Nat.mod_add_div _ _
/-- the first `D` arguments are free, the others are the binary digits of `c` -/
def fix (D c : Nat) (f : Nat → Bool) : Nat → Bool := fun n => bif Nat.blt n D then f n else Nat.testBit c (n - D)
theorem fix_lt {D n : Nat} (c : Nat) (f : Nat → Bool) (h : n < D) : fix D c f n = f n := by
  unfold fix; rw [show Nat.blt n D = true from ble_true h]; rfl
theorem fix_ge (D c : Nat) (f : Nat → Bool) (n : Nat) : fix D c f (D + n) = Nat.testBit c n := by
  unfold fix; rw [show Nat.blt (D + n) D = false from ble_false (by omega), Nat.add_sub_cancel_left]; rfl
/-- the part of the number `x` with these values of the last `q` arguments -/
def chk (b D c : Nat) : Nat → Nat → Nat
  | 0, x => x
  | q + 1, x => chk b D c q (bif Nat.testBit c q then Nat.div x (W b (Nat.add D q)) else Nat.mod x (W b (Nat.add D q)))
theorem dig_chk (b D c : Nat) (f : Nat → Bool) : ∀ q x : Nat, dig b (D + q) x (fix D c f) = dig b D (chk b D c q x) f
  | 0, x => dig_congr b D x _ _ fun n hn => fix_lt c f hn
  | q + 1, x => by
    show dig b (D + q) (bif fix D c f (D + q) then _ else _) (fix D c f) = _
    rw [fix_ge, dig_chk b D c f q]; rfl
/-! ## Rows
A row is a number with `m + q` arguments: `m` arguments of the function and the binary digits of the gap. Every digit contains three entries with 16 bits. -/
/-- entry of a list, or `d` -/
def gl {α : Type} (d : α) : List α → Nat → α
  | [], _ => d
  | x :: _, 0 => x
  | _ :: l, g + 1 => gl d l g
def ent : List Nat → Nat → Nat := gl 0
def bl : List Bool → Nat → Bool := gl false

/-- mask for the entry number `i` -/
def fm (i : Nat) : Nat := Nat.mul 65535 (Nat.pow 2 (Nat.mul 16 i))
/-- the entry number `i` -/
def pe (b d N i : Nat) (f : Nat → Bool) : Nat := Nat.shiftRight (Nat.land (dig b d N f) (fm i)) (Nat.mul 16 i)
def ph (b d N i : Nat) (f : Nat → Bool) : Int := (pe b d N i f : Int) - 32768
/-- packed form of the entries of a number `N` with `d` arguments -/
def fld (b d N i : Nat) : Nat := Nat.shiftRight (Nat.land N (Nat.mul (fm i) (rep b d))) (Nat.mul 16 i)
theorem land_fm (x i : Nat) : 2 ^ (16 * i) * ((x &&& fm i) >>> (16 * i)) = x &&& fm i ∧ (x &&& fm i) >>> (16 * i) ≤ 65535 := by
  have h0 : 0 < 2 ^ (16 * i) := Nat.pow_pos (by decide)
  have e : fm i = 65535 * 2 ^ (16 * i) := rfl
  constructor
  · have h : (x &&& fm i) % 2 ^ (16 * i) = 0 := by
      rw [Nat.and_mod_two_pow, e, Nat.mul_mod_left, Nat.and_zero]
    have h1 := Nat.div_add_mod (x &&& fm i) (2 ^ (16 * i))
    rw [Nat.shiftRight_eq_div_pow]; omega
  · rw [Nat.shiftRight_eq_div_pow]
    have h1 : x &&& fm i ≤ fm i := Nat.and_le_right
    have h2 := Nat.div_le_div_right (c := 2 ^ (16 * i)) h1
    rw [e, Nat.mul_div_cancel _ h0] at h2
    rw [e]; exact h2
theorem pe_le (b d N i : Nat) (f : Nat → Bool) : pe b d N i f ≤ 65535 := (land_fm (dig b d N f) i).2
theorem ph_bound (b d N i : Nat) (f : Nat → Bool) : -32768 ≤ ph b d N i f ∧ ph b d N i f ≤ 32767 := by
  have := pe_le b d N i f
  unfold ph; omega
theorem pe_congr (b d N i : Nat) {f f' : Nat → Bool} (h : ∀ n, n < d → f n = f' n) : pe b d N i f = pe b d N i f' := by
  unfold pe; rw [dig_congr b d N f f' h]
def three : List Nat := [0, 1, 2]
theorem fm_lt {i : Nat} (h : i ∈ three) : fm i < 2 ^ 48 := by
  simp only [three, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> decide
/-- The entries of a number are packed into the number `fld`. The number of bits per digit can be larger than 48. -/
theorem pack_pe {b c : Nat} (hc : 48 ≤ c) (d N i : Nat) (hi : i ∈ three) (hN : ∀ f, dig b d N f < 2 ^ c) (Nw : Nat) (hw : pack c d (dig b d N) = Nw) :
    pack c d (pe b d N i) = fld c d Nw i := by
  have hf : fm i < 2 ^ c := Nat.lt_of_lt_of_le (fm_lt hi) (Nat.pow_le_pow_right (by decide) hc)
  have h1 := pack_land c d (dig b d N) (fun _ => fm i) hN fun _ => hf
  rw [pack_const, hw] at h1
  have h2 : pack c d (fun f => Nat.land (dig b d N f) (fm i)) = 2 ^ (16 * i) * pack c d (pe b d N i) := by
    rw [← pack_smul]
    exact pack_congr fun f _ => (land_fm (dig b d N f) i).1.symm
  show _ = Nat.land Nw (fm i * rep c d) >>> (16 * i)
  rw [h1, h2, Nat.shiftRight_eq_div_pow, Nat.mul_div_cancel_left _ (Nat.pow_pos (by decide))]
/-- packed form of the functions with values between `-32768` and `32767` -/
def off (c d x : Nat) : Int := Int.sub (Int.ofNat x) (Int.ofNat (Nat.mul 32768 (rep c d)))
theorem packZ_off (c d : Nat) (F : (Nat → Bool) → Nat) (x : Nat) (h : pack c d F = x) : packZ c d (fun f => (F f : Int) - 32768) = off c d x := by
  have h1 := packZ_add c d (fun f => (F f : Int)) fun _ => -32768
  rw [packZ_nat, packZ_const, h] at h1
  have h2 : packZ c d (fun f => (F f : Int) - 32768) = packZ c d fun f => (F f : Int) + -32768 := packZ_congr fun f _ => by omega
  rw [h2, h1]
  show _ = ((x : Nat) : Int) - ((32768 * rep c d : Nat) : Int)
  omega

/-! ## Wide form of a number -/
def tr (s : Nat × Nat) (i : Nat) : Nat := bif Nat.beq i s.1 then s.2 else bif Nat.beq i s.2 then s.1 else i
def cidx : List (Nat × Nat) → Nat → Nat
  | [], n => n
  | s :: L, n => tr s (cidx L n)
theorem comp_cidx : ∀ (L : List (Nat × Nat)) (f : Nat → Bool) (n : Nat), comp L f n = f (cidx L n)
  | [], _, _ => rfl
  | s :: L, f, n => by
    show comp L (swp s.1 s.2 f) n = f (tr s (cidx L n))
    rw [comp_cidx L]
    show (bif Nat.beq _ s.1 then f s.2 else bif Nat.beq _ s.2 then f s.1 else f _) = f (bif _ then _ else _)
    cases Nat.beq (cidx L n) s.1 <;> cases Nat.beq (cidx L n) s.2 <;> rfl
/-- The exchanges `L` move the first `d` arguments by `m` places and the last `m` arguments to the front. -/
def rotOK (m d : Nat) (L : List (Nat × Nat)) : Bool :=
  good (Nat.add m d) L && ((List.range d).all (fun n => Nat.beq (cidx L n) (Nat.add n m)) && (List.range m).all fun n => Nat.beq (cidx L (Nat.add d n)) n)
/-- exchanges of the first five arguments with the next five arguments -/
def rotT : List (Nat × Nat) := [(0, 5), (1, 6), (2, 7), (3, 8), (4, 9)]
theorem rot_ok : rotOK 5 5 rotT = true := by decide +kernel
/-- the arguments `f` followed by the arguments `f'` -/
def cat (m : Nat) (f f' : Nat → Bool) : Nat → Bool := fun n => bif Nat.blt n m then f n else f' (n - m)
theorem cat_lt {m n : Nat} (f f' : Nat → Bool) (h : n < m) : cat m f f' n = f n := by
  unfold cat; rw [show Nat.blt n m = true from ble_true h]; rfl
theorem cat_ge (m : Nat) (f f' : Nat → Bool) (n : Nat) : cat m f f' (m + n) = f' n := by
  unfold cat; rw [show Nat.blt (m + n) m = false from ble_false (by omega), Nat.add_sub_cancel_left]; rfl
/-- a packed function as a number with larger digits -/
theorem pack_cat (b m : Nat) : ∀ (d : Nat) (G : (Nat → Bool) → Nat), (∀ f f', (∀ n, n < m + d → f n = f' n) → G f = G f') →
    pack b (m + d) G = pack (b * 2 ^ m) d fun f' => pack b m fun f => G (cat m f f')
  | 0, G, h => pack_congr fun f _ => h _ _ fun n hn => (cat_lt f zero hn).symm
  | d + 1, G, h => by
    have e : ∀ (x : Bool) (f f' : Nat → Bool), G (upd (cat m f f') (m + d) x) = G (cat m f (upd f' d x)) := by
      intro x f f'
      apply h
      intro n _
      by_cases hn : n < m
      · rw [upd_ne _ _ (by omega), cat_lt _ _ hn, cat_lt _ _ hn]
      · obtain ⟨k, rfl⟩ : ∃ k, n = m + k := ⟨n - m, by omega⟩
        rw [cat_ge]
        by_cases hk : k = d
        · subst hk; rw [upd_same, upd_same]
        · rw [upd_ne _ _ (by omega), upd_ne _ _ hk, cat_ge]
    have h' : ∀ (x : Bool) (f f' : Nat → Bool), (∀ n, n < m + d → f n = f' n) → G (upd f (m + d) x) = G (upd f' (m + d) x) := by
      intro x f f' hf
      apply h
      intro n hn
      by_cases hk : n = m + d
      · subst hk; rw [upd_same, upd_same]
      · rw [upd_ne _ _ hk, upd_ne _ _ hk]; exact hf n (by omega)
    show pack b (m + d) (fun f => G (upd f (m + d) false)) + W b (m + d) * pack b (m + d) (fun f => G (upd f (m + d) true)) =
      pack (b * 2 ^ m) d (fun f' => pack b m fun f => G (cat m f (upd f' d false))) + W (b * 2 ^ m) d * pack (b * 2 ^ m) d (fun f' => pack b m fun f => G (cat m f (upd f' d true)))
    rw [pack_cat b m d _ (h' false), pack_cat b m d _ (h' true), W_wide]
    simp only [e]
/-- the digit number `h` of a packed function -/
theorem pack_digit (b : Nat) : ∀ (m h : Nat) (F : (Nat → Bool) → Nat), (∀ f, F f < 2 ^ b) → (∀ f f', (∀ n, n < m → f n = f' n) → F f = F f') → h < 2 ^ m →
    ∃ lo hi, lo < 2 ^ (b * h) ∧ pack b m F = lo + 2 ^ (b * h) * (F (Nat.testBit h) + 2 ^ b * hi)
  | 0, h, F, _, hl, hh => by
    have : h = 0 := by simpa using hh
    subst this
    refine ⟨0, 0, by simp, ?_⟩
    show F zero = _
    rw [hl zero (Nat.testBit 0) fun n hn => absurd hn (Nat.not_lt_zero _)]; simp
  | m + 1, h, F, hF, hl, hh => by
    have hl' : ∀ (x : Bool) (f f' : Nat → Bool), (∀ n, n < m → f n = f' n) → F (upd f m x) = F (upd f' m x) := by
      intro x f f' hf
      apply hl
      intro n hn
      by_cases hk : n = m
      · subst hk; rw [upd_same, upd_same]
      · rw [upd_ne _ _ hk, upd_ne _ _ hk]; exact hf n (by omega)
    show ∃ lo hi, lo < 2 ^ (b * h) ∧ pack b m (fun f => F (upd f m false)) + W b m * pack b m (fun f => F (upd f m true)) = _
    by_cases hc : h < 2 ^ m
    · obtain ⟨lo, hi, h1, h2⟩ := pack_digit b m h (fun f => F (upd f m false)) (fun f => hF _) (hl' false) hc
      refine ⟨lo, hi + 2 ^ (b * (2 ^ m - h - 1)) * pack b m (fun f => F (upd f m true)), h1, ?_⟩
      have e : F (upd (Nat.testBit h) m false) = F (Nat.testBit h) := by
        apply hl
        intro n hn
        by_cases hk : n = m
        · subst hk; rw [upd_same, Nat.testBit_lt_two_pow hc]
        · exact upd_ne _ _ hk
      have w : W b m = 2 ^ (b * h) * (2 ^ b * 2 ^ (b * (2 ^ m - h - 1))) := by
        rw [W_eq, ← Nat.pow_add, ← Nat.pow_add]
        congr 1
        rw [show 2 ^ m = h + (1 + (2 ^ m - h - 1)) by omega, Nat.mul_add, Nat.mul_add, Nat.mul_one]
        congr 3; omega
      rw [h2, e, w]
      generalize pack b m (fun f => F (upd f m true)) = P
      generalize 2 ^ (b * (2 ^ m - h - 1)) = V
      generalize 2 ^ (b * h) = U
      generalize 2 ^ b = Z
      grind
    · obtain ⟨k, rfl⟩ : ∃ k, h = 2 ^ m + k := ⟨h - 2 ^ m, by omega⟩
      have hk : k < 2 ^ m := by rw [Nat.pow_succ] at hh; omega
      obtain ⟨lo, hi, h1, h2⟩ := pack_digit b m k (fun f => F (upd f m true)) (fun f => hF _) (hl' true) hk
      have p0 : pack b m (fun f => F (upd f m false)) < W b m := pack_lt b m _ fun f => hF _
      have e : F (upd (Nat.testBit k) m true) = F (Nat.testBit (2 ^ m + k)) := by
        apply hl
        intro n hn
        by_cases hk' : n = m
        · subst hk'; rw [upd_same, Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow hk]; rfl
        · rw [upd_ne _ _ hk', Nat.testBit_two_pow_add_gt (by omega)]
      have w : 2 ^ (b * (2 ^ m + k)) = W b m * 2 ^ (b * k) := by rw [W_eq, ← Nat.pow_add, Nat.mul_add]
      refine ⟨pack b m (fun f => F (upd f m false)) + W b m * lo, hi, ?_, ?_⟩
      · rw [w]
        have := Nat.mul_le_mul_left (W b m) h1
        rw [Nat.succ_eq_add_one, Nat.mul_add] at this
        omega
      · rw [h2, e, w]
        generalize pack b m (fun f => F (upd f m false)) = P
        generalize W b m = V
        generalize 2 ^ (b * k) = U
        generalize 2 ^ b = Z
        grind
/-- the entry number `i` of the digit number `h` -/
theorem digit_entry {lo D hi h i : Nat} (hlo : lo < 2 ^ (48 * h)) (hD : D < 2 ^ 48) (hi' : i < 3) :
    ((lo + 2 ^ (48 * h) * (D + 2 ^ 48 * hi)) &&& fm (3 * h + i)) >>> (16 * (3 * h + i)) = (D &&& fm i) >>> (16 * i) := by
  have e : ∀ j, fm j = 2 ^ (16 * j) * (2 ^ 16 - 1) := fun j => Nat.mul_comm _ _
  apply Nat.eq_of_testBit_eq
  intro n
  rw [Nat.testBit_shiftRight, Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_and, e, e, Nat.testBit_two_pow_mul, Nat.testBit_two_pow_mul, Nat.testBit_two_pow_sub_one, Nat.testBit_two_pow_sub_one]
  have a1 : 16 * (3 * h + i) + n - 16 * (3 * h + i) = n := by omega
  have a2 : 16 * i + n - 16 * i = n := by omega
  rw [a1, a2]
  by_cases hn : n < 16
  · have k1 : ¬ (16 * (3 * h + i) + n < 48 * h) := by omega
    have k2 : 16 * (3 * h + i) + n - 48 * h = 16 * i + n := by omega
    have k3 : 16 * i + n < 48 := by omega
    rw [Nat.add_comm lo, Nat.testBit_two_pow_mul_add _ hlo, ite_eq_right k1, k2, Nat.add_comm D, Nat.testBit_two_pow_mul_add _ hD, ite_eq_left k3]
    simp
  · simp [hn]

/-! ## Sums of products -/
/-- sum of the products over the rows; `g, h` are the gaps -/
def gram (m q : Nat) (L : List Nat) (g h : Nat) (f f' : Nat → Bool) : Int :=
  lsum (fun N => lsum (fun i => ph 48 (m + q) (N % W 48 (m + q)) i (fix m g f) * ph 48 (m + q) (N % W 48 (m + q)) i (fix m h f')) three) L
/-- packed entries of the first factor: the entry number `i` of the row `N` for the gap `g` -/
def dN (m q g N i : Nat) : Nat := fld 48 m (chk 48 m g q (Nat.mod N (W 48 (Nat.add m q)))) i
/-- packed entries of the second factor, with room for all entries of the first factor between two digits -/
def eN (m q h N i : Nat) : Nat := fld (Nat.mul 48 (Nat.pow 2 m)) m (perm 48 (Nat.add m m) rotT (Nat.mod N (W 48 (Nat.add m q)))) (Nat.add (Nat.mul 3 h) i)
/-- packed form of `gram`, as a function of the arguments of both factors -/
def gramN (m q : Nat) (L : List Nat) (g h : Nat) : Int :=
  lsum (fun N => lsum (fun i => Int.mul (off 48 m (dN m q g N i)) (off (Nat.mul 48 (Nat.pow 2 m)) m (eN m q h N i))) three) L
theorem gram_comm (m q : Nat) (L : List Nat) (g h : Nat) (f f' : Nat → Bool) : gram m q L g h f f' = gram m q L h g f' f :=
  lsum_ext (fun _ => lsum_ext (fun _ => Int.mul_comm _ _) _) _
theorem fix_congr {D : Nat} (c : Nat) {f f' : Nat → Bool} (h : ∀ n, n < D → f n = f' n) : fix D c f = fix D c f' := by
  funext n
  unfold fix
  by_cases hn : n < D
  · rw [h n hn]
  · rw [show Nat.blt n D = false from ble_false (by omega)]; rfl
theorem gram_congr (m q : Nat) (L : List Nat) (g h : Nat) {f f' f1 f1' : Nat → Bool} (h1 : ∀ n, n < m → f n = f1 n) (h2 : ∀ n, n < m → f' n = f1' n) :
    gram m q L g h f f' = gram m q L g h f1 f1' := by
  unfold gram; rw [fix_congr g h1, fix_congr h h2]
theorem chk_lt (m c : Nat) : ∀ (q x : Nat), x < W 48 (m + q) → chk 48 m c q x < W 48 m
  | 0, _, hx => hx
  | q + 1, x, hx => by
    apply chk_lt m c q
    rw [← Nat.add_assoc, W_succ] at hx
    cases Nat.testBit c q
    · exact Nat.mod_lt _ (W_pos _ _)
    · exact Nat.div_lt_of_lt_mul hx
/-- entries of a packed function with large digits -/
theorem pack_fld {c d j : Nat} (F : (Nat → Bool) → Nat) (hF : ∀ f, F f < 2 ^ c) (hj : fm j < 2 ^ c) : pack c d (fun f => (F f &&& fm j) >>> (16 * j)) = fld c d (pack c d F) j := by
  have h1 := pack_land c d F (fun _ => fm j) hF fun _ => hj
  rw [pack_const] at h1
  have h2 : pack c d (fun f => Nat.land (F f) (fm j)) = 2 ^ (16 * j) * pack c d (fun f => (F f &&& fm j) >>> (16 * j)) := by
    rw [← pack_smul]
    exact pack_congr fun f _ => (land_fm (F f) j).1.symm
  show _ = Nat.land (pack c d F) (fm j * rep c d) >>> (16 * j)
  rw [h1, h2, Nat.shiftRight_eq_div_pow, Nat.mul_div_cancel_left _ (Nat.pow_pos (by decide))]
theorem eN_eq {m : Nat} (hm : rotOK m m rotT = true) {h i : Nat} (hh : h < 2 ^ m) (hi : i < 3) (N : Nat) :
    pack (48 * 2 ^ m) m (fun f => pe 48 (m + m) (N % W 48 (m + m)) i (fix m h f)) = eN m m h N i := by
  unfold rotOK at hm
  rw [Bool.and_eq_true, Bool.and_eq_true] at hm
  obtain ⟨g1, g2, g3⟩ := hm
  have e2 : ∀ n, n < m → cidx rotT n = n + m := fun n hn => Nat.eq_of_beq_eq_true (List.all_eq_true.1 g2 n (List.mem_range.2 hn))
  have e3 : ∀ n, n < m → cidx rotT (m + n) = n := fun n hn => Nat.eq_of_beq_eq_true (List.all_eq_true.1 g3 n (List.mem_range.2 hn))
  have hN : N % W 48 (m + m) < W 48 (m + m) := Nat.mod_lt _ (W_pos _ _)
  show _ = fld (48 * 2 ^ m) m (perm 48 (m + m) rotT (N % W 48 (m + m))) (3 * h + i)
  generalize N % W 48 (m + m) = N' at *
  have hd : ∀ f, dig 48 (m + m) N' f < 2 ^ 48 := fun f => dig_lt 48 (m + m) _ f hN
  have hl : ∀ f f' : Nat → Bool, (∀ n, n < m + m → f n = f' n) → dig 48 (m + m) N' (comp rotT f) = dig 48 (m + m) N' (comp rotT f') := by
    intro f f' hf
    apply dig_congr
    intro n hn
    rw [comp_cidx, comp_cidx]
    rcases Nat.lt_or_ge n m with h1 | h1
    · rw [e2 n h1]; exact hf _ (by omega)
    · obtain ⟨k, rfl⟩ : ∃ k, n = m + k := ⟨n - m, by omega⟩
      rw [e3 k (by omega)]; exact hf _ (by omega)
  have hY : ∀ f', pack 48 m (fun f => dig 48 (m + m) N' (comp rotT (cat m f f'))) < 2 ^ (48 * 2 ^ m) := fun f' => pack_lt 48 m _ fun f => hd _
  have hj : fm (3 * h + i) < 2 ^ (48 * 2 ^ m) := by
    have h1 : fm (3 * h + i) < 2 ^ 16 * 2 ^ (16 * (3 * h + i)) := Nat.mul_lt_mul_of_pos_right (by decide) (Nat.pow_pos (by decide))
    rw [← Nat.pow_add] at h1
    exact Nat.lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by decide) (by omega))
  have x1 : perm 48 (m + m) rotT N' = pack (48 * 2 ^ m) m fun f' => pack 48 m fun f => dig 48 (m + m) N' (comp rotT (cat m f f')) := by
    have h1 := pack_perm 48 (m + m) (dig 48 (m + m) N') hd rotT g1
    rw [pack_dig 48 (m + m) _ hN] at h1
    rw [← h1]
    exact pack_cat 48 m m _ hl
  rw [x1, ← pack_fld _ hY hj]
  apply pack_congr
  intro f' _
  obtain ⟨lo, hi', h1, h2⟩ := pack_digit 48 m h (fun f => dig 48 (m + m) N' (comp rotT (cat m f f'))) (fun f => hd _) (fun f f1 hf => hl _ _ fun n hn => by
    rcases Nat.lt_or_ge n m with k1 | k1
    · rw [cat_lt _ _ k1, cat_lt _ _ k1]; exact hf n k1
    · obtain ⟨k, rfl⟩ : ∃ k, n = m + k := ⟨n - m, by omega⟩
      rw [cat_ge, cat_ge]) hh
  rw [h2, digit_entry h1 (hd _) hi]
  show pe 48 (m + m) N' i (fix m h f') = pe 48 (m + m) N' i (comp rotT (cat m (Nat.testBit h) f'))
  apply pe_congr
  intro n hn
  rw [comp_cidx]
  rcases Nat.lt_or_ge n m with k1 | k1
  · rw [e2 n k1, fix_lt h f' k1, Nat.add_comm, cat_ge]
  · obtain ⟨k, rfl⟩ : ∃ k, n = m + k := ⟨n - m, by omega⟩
    rw [e3 k (by omega), fix_ge, cat_lt _ _ (by omega)]
theorem gramN_eq {m : Nat} (hm : rotOK m m rotT = true) (L : List Nat) (g : Nat) {h : Nat} (hh : h < 2 ^ m) :
    packZ 48 (m + m) (fun f => gram m m L g h f fun n => f (n + m)) = gramN m m L g h := by
  unfold gramN gram
  rw [packZ_lsum 48 (m + m) fun N f => lsum (fun i => ph 48 (m + m) (N % W 48 (m + m)) i (fix m g f) * ph 48 (m + m) (N % W 48 (m + m)) i (fix m h fun n => f (n + m))) three]
  refine lsum_ext (fun N => ?_) L
  rw [packZ_lsum 48 (m + m) fun i f => ph 48 (m + m) (N % W 48 (m + m)) i (fix m g f) * ph 48 (m + m) (N % W 48 (m + m)) i (fix m h fun n => f (n + m))]
  refine lsum_congr fun i hi => ?_
  have hN : N % W 48 (m + m) < W 48 (m + m) := Nat.mod_lt _ (W_pos _ _)
  rw [packZ_mul 48 m (fun f => ph 48 (m + m) (N % W 48 (m + m)) i (fix m g f)) (fun f n x hn => by rw [fix_congr g fun k hk => upd_ne f x (by omega)]) m fun f => ph 48 (m + m) (N % W 48 (m + m)) i (fix m h f)]
  have e : ∀ c f, pe 48 (m + m) (N % W 48 (m + m)) i (fix m c f) = pe 48 m (chk 48 m c m (N % W 48 (m + m))) i f := by
    intro c f; unfold pe; rw [dig_chk]
  have hc := fun c => chk_lt m c m _ hN
  have a1 : packZ 48 m (fun f => ph 48 (m + m) (N % W 48 (m + m)) i (fix m g f)) = off 48 m (dN m m g N i) := by
    apply packZ_off
    refine Eq.trans (pack_congr fun f _ => e g f) ?_
    exact pack_pe (Nat.le_refl _) m _ i hi (fun f => dig_lt 48 m _ f (hc g)) _ (pack_dig 48 m _ (hc g))
  have a2 : packZ (48 * 2 ^ m) m (fun f => ph 48 (m + m) (N % W 48 (m + m)) i (fix m h f)) = off (48 * 2 ^ m) m (eN m m h N i) := by
    apply packZ_off
    exact eN_eq hm hh (by simp only [three, List.mem_cons, List.not_mem_nil, or_false] at hi; omega) N
  rw [a1, a2]; rfl
theorem mul_bound {u v : Int} (hu : -32768 ≤ u ∧ u ≤ 32767) (hv : -32768 ≤ v ∧ v ≤ 32767) : -1073741824 ≤ u * v ∧ u * v ≤ 1073741824 := by
  have h1 := Int.mul_nonneg (show 0 ≤ 32768 - u by omega) (show 0 ≤ 32768 + v by omega)
  have h2 := Int.mul_nonneg (show 0 ≤ 32768 + u by omega) (show 0 ≤ 32768 - v by omega)
  have h3 := Int.mul_nonneg (show 0 ≤ 32768 - u by omega) (show 0 ≤ 32768 - v by omega)
  have h4 := Int.mul_nonneg (show 0 ≤ 32768 + u by omega) (show 0 ≤ 32768 + v by omega)
  have e1 : (32768 - u) * (32768 + v) = 1073741824 + 32768 * v - 32768 * u - u * v := by grind
  have e2 : (32768 + u) * (32768 - v) = 1073741824 - 32768 * v + 32768 * u - u * v := by grind
  have e3 : (32768 - u) * (32768 - v) = 1073741824 - 32768 * v - 32768 * u + u * v := by grind
  have e4 : (32768 + u) * (32768 + v) = 1073741824 + 32768 * v + 32768 * u + u * v := by grind
  rw [e1] at h1; rw [e2] at h2; rw [e3] at h3; rw [e4] at h4
  generalize u * v = z at *
  omega
/-- products of two entries, summed over the rows -/
def grm (d : Nat) (L : List Nat) (F F' : Nat → Bool) : Int := lsum (fun N => lsum (fun i => ph 48 d (N % W 48 d) i F * ph 48 d (N % W 48 d) i F') three) L
theorem grm_bound (d : Nat) (F F' : Nat → Bool) : ∀ L : List Nat, -(3221225472 * (L.length : Int)) ≤ grm d L F F' ∧ grm d L F F' ≤ 3221225472 * L.length
  | [] => by simp [grm, lsum]
  | N :: L => by
    have ih := grm_bound d F F' L
    have p0 := mul_bound (ph_bound 48 d (N % W 48 d) 0 F) (ph_bound 48 d (N % W 48 d) 0 F')
    have p1 := mul_bound (ph_bound 48 d (N % W 48 d) 1 F) (ph_bound 48 d (N % W 48 d) 1 F')
    have p2 := mul_bound (ph_bound 48 d (N % W 48 d) 2 F) (ph_bound 48 d (N % W 48 d) 2 F')
    have e : grm d (N :: L) F F' = (ph 48 d (N % W 48 d) 0 F * ph 48 d (N % W 48 d) 0 F' + (ph 48 d (N % W 48 d) 1 F * ph 48 d (N % W 48 d) 1 F' + (ph 48 d (N % W 48 d) 2 F * ph 48 d (N % W 48 d) 2 F' + 0))) + grm d L F F' := rfl
    rw [e, List.length_cons, Int.natCast_add]
    omega

/-! ## Tables for all truth values -/
/-- `2 ^ 38`, added to make all entries positive -/
def CC : Nat := 274877906944
/-- entry of the table: the first `m` arguments belong to the first factor, the next `m` to the second one, the others select the list of rows -/
def tabF (m q d : Nat) (t : T (List Nat) d) (g h : Nat) (f : Nat → Bool) : Int :=
  gram m q (look d t fun n => f (n + (m + m))) g h f fun n => f (n + m)
/-- sum over all rows -/
def rsum (F : Nat → Nat → Nat) (L : List Nat) : Nat := nsum (fun N => nsum (F N) three) L
/-- packed table for one list of rows. The entries are shifted by `32768`, the last two terms of the difference correct this. -/
def leafN (m q g h : Nat) (L : List Nat) : Nat :=
  Nat.sub
    (Nat.add (Nat.mul (Nat.add CC (Nat.mul 3221225472 L.length)) (Nat.mul (rep 48 m) (rep (Nat.mul 48 (Nat.pow 2 m)) m))) (rsum (fun N i => Nat.mul (dN m q g N i) (eN m q h N i)) L))
    (Nat.mul 32768 (Nat.add (Nat.mul (rsum (dN m q g) L) (rep (Nat.mul 48 (Nat.pow 2 m)) m)) (Nat.mul (rep 48 m) (rsum (eN m q h) L))))
/-- the shift by `32768` in both factors -/
theorem gramN_nat (m q g h : Nat) : ∀ L : List Nat, gramN m q L g h = (rsum (fun N i => Nat.mul (dN m q g N i) (eN m q h N i)) L : Nat) + 3221225472 * L.length * ((rep 48 m : Nat) * (rep (48 * 2 ^ m) m : Nat)) -
    32768 * ((rsum (dN m q g) L : Nat) * (rep (48 * 2 ^ m) m : Nat) + (rep 48 m : Nat) * (rsum (eN m q h) L : Nat))
  | [] => by simp [gramN, lsum, rsum, nsum]
  | N :: L => by
    have ih := gramN_nat m q g h L
    have e1 : ∀ F : Nat → Nat → Nat, ((rsum F (N :: L) : Nat) : Int) = F N 0 + (F N 1 + F N 2) + (rsum F L : Nat) := by
      intro F
      show (((F N 0 + (F N 1 + (F N 2 + 0))) + rsum F L : Nat) : Int) = _
      simp only [Int.natCast_add]; rfl
    have e2 : gramN m q (N :: L) g h = (off 48 m (dN m q g N 0) * off (48 * 2 ^ m) m (eN m q h N 0) + (off 48 m (dN m q g N 1) * off (48 * 2 ^ m) m (eN m q h N 1) + (off 48 m (dN m q g N 2) * off (48 * 2 ^ m) m (eN m q h N 2) + 0))) + gramN m q L g h := rfl
    have e3 : ∀ c d x, off c d x = (x : Int) - 32768 * (rep c d : Nat) := by
      intro c d x
      show ((x : Nat) : Int) - ((32768 * rep c d : Nat) : Int) = _
      rw [Int.natCast_mul]; rfl
    have e4 : ∀ a b : Nat, ((Nat.mul a b : Nat) : Int) = (a : Int) * b := fun a b => Int.natCast_mul a b
    rw [e2, ih, e1, e1, e1, List.length_cons, Int.natCast_add]
    simp only [e3, e4]
    generalize ((rep 48 m : Nat) : Int) = R
    generalize ((rep (48 * 2 ^ m) m : Nat) : Int) = S
    generalize ((dN m q g N 0 : Nat) : Int) = d0
    generalize ((dN m q g N 1 : Nat) : Int) = d1
    generalize ((dN m q g N 2 : Nat) : Int) = d2
    generalize ((eN m q h N 0 : Nat) : Int) = f0
    generalize ((eN m q h N 1 : Nat) : Int) = f1
    generalize ((eN m q h N 2 : Nat) : Int) = f2
    grind
def tabT (m q g h : Nat) : (d : Nat) → T (List Nat) d → Nat
  | 0, L => leafN m q g h L
  | d + 1, t => Nat.add (tabT m q g h d t.1) (Nat.mul (W 48 (Nat.add (Nat.add m m) d)) (tabT m q g h d t.2))
/-- all lists of rows are short -/
def short : (d : Nat) → T (List Nat) d → Bool
  | 0, L => Nat.ble L.length 85
  | d + 1, t => short d t.1 && short d t.2
theorem short_look : ∀ (d : Nat) (t : T (List Nat) d) (s : Nat → Bool), short d t = true → (look d t s).length ≤ 85
  | 0, _, _, h => Nat.le_of_ble_eq_true h
  | d + 1, t, s, h => by
    have h' : (short d t.1 && short d t.2) = true := h
    rw [Bool.and_eq_true] at h'
    show (look d (bif s d then t.2 else t.1) s).length ≤ 85
    cases s d
    · exact short_look d _ s h'.1
    · exact short_look d _ s h'.2
theorem gram_short (m q : Nat) (L : List Nat) (hL : L.length ≤ 85) (g h : Nat) (f f' : Nat → Bool) : 0 ≤ (CC : Int) + gram m q L g h f f' ∧ (CC : Int) + gram m q L g h f f' < 549755813888 := by
  have h1 : -(3221225472 * (L.length : Int)) ≤ gram m q L g h f f' ∧ gram m q L g h f f' ≤ 3221225472 * L.length := grm_bound (m + q) _ _ L
  have e : (CC : Int) = 274877906944 := rfl
  omega
theorem leafN_eq {m : Nat} (hm : rotOK m m rotT = true) (g : Nat) {h : Nat} (hh : h < 2 ^ m) (L : List Nat) (hL : L.length ≤ 85) :
    pack 48 (m + m) (fun f => ((CC : Int) + gram m m L g h f fun n => f (n + m)).toNat) = leafN m m g h L := by
  let F : (Nat → Bool) → Int := fun f => (CC : Int) + gram m m L g h f fun n => f (n + m)
  have hF : ∀ f, 0 ≤ F f := fun f => (gram_short m m L hL g h f fun n => f (n + m)).1
  have h1 : packZ 48 (m + m) F = ((CC * rep 48 (m + m) : Nat) : Int) + gramN m m L g h := by
    show packZ 48 (m + m) (fun f => (CC : Int) + gram m m L g h f fun n => f (n + m)) = _
    rw [packZ_add 48 (m + m) (fun _ => (CC : Int)) fun f => gram m m L g h f fun n => f (n + m), packZ_const, Int.natCast_mul, gramN_eq hm L g hh]
  have h0 : (CC : Int) * (rep 48 (m + m) : Nat) + gramN m m L g h = ((Nat.add (Nat.mul (Nat.add CC (Nat.mul 3221225472 L.length)) (Nat.mul (rep 48 m) (rep (Nat.mul 48 (Nat.pow 2 m)) m))) (rsum (fun N i => Nat.mul (dN m m g N i) (eN m m h N i)) L) : Nat) : Int) -
      ((Nat.mul 32768 (Nat.add (Nat.mul (rsum (dN m m g) L) (rep (Nat.mul 48 (Nat.pow 2 m)) m)) (Nat.mul (rep 48 m) (rsum (eN m m h) L))) : Nat) : Int) := by
    have hr : rep 48 (m + m) = rep 48 m * rep (48 * 2 ^ m) m := by
      have h := packZ_mul 48 m (fun _ => 1) (fun _ _ _ _ => rfl) m fun _ => 1
      have h' : packZ 48 (m + m) (fun _ => 1) = packZ 48 m (fun _ => 1) * packZ (48 * 2 ^ m) m (fun _ => 1) := h
      rw [packZ_const, packZ_const, packZ_const, Int.one_mul, Int.one_mul, Int.one_mul] at h'
      exact_mod_cast h'
    have c1 : ∀ a b : Nat, ((Nat.mul a b : Nat) : Int) = (a : Int) * b := fun a b => Int.natCast_mul a b
    have c2 : ∀ a b : Nat, ((Nat.add a b : Nat) : Int) = (a : Int) + b := fun a b => Int.natCast_add a b
    rw [gramN_nat, hr, Int.natCast_mul]
    simp only [c1, c2]
    show (CC : Int) * ((rep 48 m : Nat) * (rep (48 * 2 ^ m) m : Nat)) + _ = ((CC : Int) + 3221225472 * L.length) * ((rep 48 m : Nat) * (rep (48 * 2 ^ m) m : Nat)) + _ - 32768 * (_ * (rep (48 * 2 ^ m) m : Nat) + (rep 48 m : Nat) * _)
    rw [Int.add_mul]; omega
  refine Eq.trans ?_ (Int.toNat_sub _ _)
  rw [← h0, ← Int.natCast_mul, ← h1, show packZ 48 (m + m) F = packZ 48 (m + m) (fun f => (((F f).toNat : Nat) : Int)) from packZ_congr fun f _ => (Int.toNat_of_nonneg (hF f)).symm, packZ_nat]; rfl
theorem tabF_upd (m q d : Nat) (t : T (List Nat) (d + 1)) (g h : Nat) (f : Nat → Bool) (x : Bool) :
    tabF m q (d + 1) t g h (upd f (m + m + d) x) = tabF m q d (bif x then t.2 else t.1) g h f := by
  unfold tabF
  rw [gram_congr m q _ g h (f1 := f) (f1' := fun n => f (n + m)) (fun n hn => upd_ne _ _ (by omega)) (fun n hn => upd_ne _ _ (by omega))]
  congr 1
  show look d (bif upd f (m + m + d) x (d + (m + m)) then t.2 else t.1) _ = _
  rw [Nat.add_comm d (m + m), upd_same]
  exact look_congr d _ _ _ fun n hn => upd_ne _ _ (by omega)
theorem tabF_bound (m q d : Nat) (t : T (List Nat) d) (ht : short d t = true) (g h : Nat) (f : Nat → Bool) : 0 ≤ (CC : Int) + tabF m q d t g h f ∧ (CC : Int) + tabF m q d t g h f < 549755813888 :=
  gram_short m q _ (short_look d t _ ht) g h _ _
theorem tabT_eq {m : Nat} (hm : rotOK m m rotT = true) (g : Nat) {h : Nat} (hh : h < 2 ^ m) : ∀ (d : Nat) (t : T (List Nat) d), short d t = true → pack 48 (m + m + d) (fun f => ((CC : Int) + tabF m m d t g h f).toNat) = tabT m m g h d t
  | 0, L, hL => leafN_eq hm g hh L (Nat.le_of_ble_eq_true hL)
  | d + 1, t, ht => by
    have h' : (short d t.1 && short d t.2) = true := ht
    rw [Bool.and_eq_true] at h'
    show pack 48 (m + m + d) (fun f => ((CC : Int) + tabF m m (d + 1) t g h (upd f (m + m + d) false)).toNat) + W 48 (m + m + d) * pack 48 (m + m + d) (fun f => ((CC : Int) + tabF m m (d + 1) t g h (upd f (m + m + d) true)).toNat) =
      tabT m m g h d t.1 + W 48 (m + m + d) * tabT m m g h d t.2
    rw [← tabT_eq hm g hh d t.1 h'.1, ← tabT_eq hm g hh d t.2 h'.2]
    simp only [tabF_upd]; rfl
/-- `e` further arguments without influence -/
def ext (b D : Nat) : Nat → Nat → Nat
  | 0, x => x
  | e + 1, x => Nat.add (ext b D e x) (Nat.mul (W b (Nat.add D e)) (ext b D e x))
theorem ext_pack (b D : Nat) (F : (Nat → Bool) → Nat) (hF : ∀ f n x, D ≤ n → F (upd f n x) = F f) : ∀ e : Nat, pack b (D + e) F = ext b D e (pack b D F)
  | 0 => rfl
  | e + 1 => by
    show pack b (D + e) (fun f => F (upd f (D + e) false)) + W b (D + e) * pack b (D + e) (fun f => F (upd f (D + e) true)) = ext b D e (pack b D F) + W b (D + e) * ext b D e (pack b D F)
    simp only [hF _ _ _ (Nat.le_add_right D e)]
    rw [← ext_pack b D F hF e]
theorem tabF_local (m q d : Nat) (t : T (List Nat) d) (g h : Nat) (f : Nat → Bool) (n : Nat) (x : Bool) (hn : m + m + d ≤ n) : tabF m q d t g h (upd f n x) = tabF m q d t g h f := by
  unfold tabF
  rw [gram_congr m q _ g h (f1 := f) (f1' := fun n => f (n + m)) (fun k hk => upd_ne _ _ (by omega)) (fun k hk => upd_ne _ _ (by omega))]
  congr 1
  exact look_congr d _ _ _ fun k hk => upd_ne _ _ (by omega)
end BookCrossing.OnePage
