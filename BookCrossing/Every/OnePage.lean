import BookCrossing.Every.Identity
/-! A lower bound for the number of crossings on one page with weights that only depend on the lengths of the edges. -/
namespace BookCrossing.Every

/-- a product as a sum of minima -/
theorem prod_min : ∀ x y : Nat, sumN (x + y + 1) (fun i => min (min x y) (min i (x + y - i))) = x * y
  | 0, y => by
    rw [sumN_congr (G := fun _ => 0) fun i _ => by omega, sumN_zero]; simp
  | x + 1, 0 => by
    rw [sumN_congr (G := fun _ => 0) fun i _ => by omega, sumN_zero]; simp
  | x + 1, y + 1 => by
    rw [show x + 1 + (y + 1) + 1 = (x + y + 1) + 1 + 1 by omega, sumN_first]
    show _ + (sumN (x + y + 1) (fun i => min (min (x + 1) (y + 1)) (min (i + 1) (x + 1 + (y + 1) - (i + 1)))) + min (min (x + 1) (y + 1)) (min (x + y + 1 + 1) (x + 1 + (y + 1) - (x + y + 1 + 1)))) = _
    rw [sumN_congr (G := fun i => 1 + min (min x y) (min i (x + y - i))) fun i hi => by omega, sumN_add, sumN_const, prod_min x y,
      show min (min (x + 1) (y + 1)) (min 0 (x + 1 + (y + 1) - 0)) = 0 by omega, show min (min (x + 1) (y + 1)) (min (x + y + 1 + 1) (x + 1 + (y + 1) - (x + y + 1 + 1))) = 0 by omega]
    grind
/-- a sum over `i ≤ N` of a function of `min i (N - i)` -/
theorem sym_split (F : Nat → Nat) (N q : Nat) (h : 2 * q < N) :
    sumN (N + 1) (fun i => F (min i (N - i))) = 2 * sumN (q + 1) F + sumN (N - 1 - 2 * q) fun t => F (min (q + 1 + t) (N - (q + 1 + t))) := by
  rw [show N + 1 = (q + 1) + ((N - 1 - 2 * q) + (q + 1)) by omega, sumN_split, sumN_split (fun i => F (min (q + 1 + i) (N - (q + 1 + i)))),
    sumN_congr (n := q + 1) (F := fun i => F (min i (N - i))) (G := F) fun i hi => by congr 1; omega,
    sumN_congr (n := q + 1) (F := fun i => F (min (q + 1 + (N - 1 - 2 * q + i)) (N - (q + 1 + (N - 1 - 2 * q + i))))) (G := fun i => F (q + 1 - 1 - i)) fun i hi => by congr 1; omega, sumN_rev]
  omega

/-- sums over all edges -/
def SP (n i : Nat) : Nat := t2 n fun a b => i - (b - a - 1)
def SQ (n i : Nat) : Nat := t2 n fun a b => i - out n a b
def SL (g : Nat → Nat → Nat) (n i : Nat) : Nat := t2 n fun a b => i - L g n a b
/-- the weight of an edge at level `i` -/
def lev (n i a b : Nat) : Nat := min (min (b - a - 1) (out n a b)) i
def Y (g : Nat → Nat → Nat) (n i : Nat) : Nat := t2 n fun a b => g a b * lev n i a b

section
variable {g : Nat → Nat → Nat} (hg : ∀ a b, g a b ≤ 1) {n i : Nat}
include hg
/-- the inequality for the levels in the middle -/
theorem levels_middle (hi : 2 * i + 2 ≤ n) : SP n i + SQ n i ≤ SL g n i + SL (co g) n i + Y g n i := by
  have h1 := first_bound hg n i
  have h2 := second_bound (co_le g) n i (by omega)
  have h3 : t2 n (fun a b => g a b * min (b - a - 1) i) = Y g n i + t2 n fun a b => (1 - co g a b) * (i - out n a b) := by
    unfold Y
    rw [← t2_add]
    refine t2_congr fun a b hab hb => ?_
    rw [show 1 - co g a b = g a b by have := hg a b; unfold co; omega, ← Nat.mul_add]
    congr 1
    unfold lev out; omega
  unfold SP SQ SL
  omega
/-- the inequality for the levels close to 0 -/
theorem levels_low (hi : i + 2 ≤ n) : 3 * SQ n i ≤ SL g n i + SL (co g) n i := by
  have h1 := second_bound hg n i hi
  have h2 := second_bound (co_le g) n i hi
  have h3 : t2 n (fun a b => (1 - g a b) * (i - out n a b)) + t2 n (fun a b => (1 - co g a b) * (i - out n a b)) = t2 n fun a b => i - out n a b := by
    rw [← t2_add]
    refine t2_congr fun a b _ _ => ?_
    rcases bit_cases (hg a b) with h | h <;> unfold co <;> rw [h] <;> simp
  unfold SQ SL
  omega

/-- A lower bound for the crossings on one page. There is equality if the page consists of `q + 1` or `q + 2` consecutive classes of parallel edges. -/
theorem one_page (n q : Nat) (hq : 2 * q + 3 ≤ n) : sumN (q + 1) (fun i => Y g n i + 2 * SQ n i) ≤ X g n + sumN (q + 1) (SP n) := by
  have hid := crossing_identity hg n
  let A : Nat → Nat := fun j => t2 n fun a b => min (min (L g n a b) (L (co g) n a b)) j
  let B : Nat → Nat := fun j => t2 n fun a b => lev n j a b
  have e1 : t2 n (fun a b => L g n a b * L (co g) n a b) = sumN (n - 2 + 1) fun i => A (min i (n - 2 - i)) := by
    show _ = sumN (n - 2 + 1) fun i => t2 n fun a b => min (min (L g n a b) (L (co g) n a b)) (min i (n - 2 - i))
    rw [← t2_sumN]
    refine t2_congr fun a b hab hb => ?_
    rw [← prod_min, L_co hg n a b hab hb]
  have hs : ∀ a b, a < b → b < n → (b - a - 1) + out n a b = n - 2 := fun a b _ _ => by unfold out; omega
  have e2 : t2 n (fun a b => (b - a - 1) * out n a b) = sumN (n - 2 + 1) fun i => B (min i (n - 2 - i)) := by
    show _ = sumN (n - 2 + 1) fun i => t2 n fun a b => min (min (b - a - 1) (out n a b)) (min i (n - 2 - i))
    rw [← t2_sumN]
    refine t2_congr fun a b hab hb => ?_
    rw [← prod_min, hs a b hab hb]
  have e3 : t2 n (fun a b => g a b * ((b - a - 1) * out n a b)) = sumN (n - 2 + 1) fun i => Y g n (min i (n - 2 - i)) := by
    show _ = sumN (n - 2 + 1) fun i => t2 n fun a b => g a b * min (min (b - a - 1) (out n a b)) (min i (n - 2 - i))
    rw [← t2_sumN]
    refine t2_congr fun a b hab hb => ?_
    rw [sumN_mul, ← prod_min (b - a - 1), hs a b hab hb]
  rw [e1, e2, e3, sym_split A (n - 2) q (by omega), sym_split B (n - 2) q (by omega), sym_split (Y g n) (n - 2) q (by omega)] at hid
  -- the sums at level `j`
  have hA : ∀ j, 2 * j + 2 ≤ n → A j + (SL g n j + SL (co g) n j) = t2 n fun _ _ => j := by
    intro j hj
    show t2 n _ + (t2 n _ + t2 n _) = _
    rw [← t2_add, ← t2_add]
    refine t2_congr fun a b hab hb => ?_
    have := L_co hg n a b hab hb
    omega
  have hB : ∀ j, 2 * j + 2 ≤ n → B j + (SP n j + SQ n j) = t2 n fun _ _ => j := by
    intro j hj
    show t2 n _ + (t2 n _ + t2 n _) = _
    rw [← t2_add, ← t2_add]
    refine t2_congr fun a b hab hb => ?_
    have := hs a b hab hb
    unfold lev; omega
  have h1 : sumN (n - 2 - 1 - 2 * q) (fun t => A (min (q + 1 + t) (n - 2 - (q + 1 + t)))) ≤
      sumN (n - 2 - 1 - 2 * q) (fun t => B (min (q + 1 + t) (n - 2 - (q + 1 + t)))) + sumN (n - 2 - 1 - 2 * q) fun t => Y g n (min (q + 1 + t) (n - 2 - (q + 1 + t))) := by
    rw [← sumN_add]
    refine sumN_le fun t ht => ?_
    have a1 := hA (min (q + 1 + t) (n - 2 - (q + 1 + t))) (by omega)
    have a2 := hB (min (q + 1 + t) (n - 2 - (q + 1 + t))) (by omega)
    have a3 := levels_middle hg (n := n) (i := min (q + 1 + t) (n - 2 - (q + 1 + t))) (by omega)
    omega
  have h2 : sumN (q + 1) A + 2 * sumN (q + 1) (SQ n) ≤ sumN (q + 1) B + sumN (q + 1) (SP n) := by
    rw [← sumN_mul, ← sumN_add, ← sumN_add]
    refine sumN_le fun j hj => ?_
    have a1 := hA j (by omega)
    have a2 := hB j (by omega)
    have a3 := levels_low hg (n := n) (i := j) (by omega)
    omega
  rw [sumN_add, sumN_mul]
  omega
end
end BookCrossing.Every
