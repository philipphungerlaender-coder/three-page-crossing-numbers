import BookCrossing.Check.Side
/-! Tables over all page functions for the self-crossings of a type and for its crossings with a fixed type. The kernel builds them with shared partial sums. -/
namespace BookCrossing.Check
open BookCrossing
open BookCrossing.Num (K upd sumN sumN_congr sumN_comm sumN_add sumN_zero cnt)

/-! ### Additive functions -/
/-- the table of `a + ∑ j < d, w j (f j)` -/
noncomputable def add3 (w : Nat → Nat → Nat) (d : Nat) : Nat → T3 Nat d :=
  Nat.rec (motive := fun d => Nat → T3 Nat d) (fun a => a) (fun d ih a => (ih (Nat.add a (w d 0)), ih (Nat.add a (w d 1)), ih (Nat.add a (w d 2)))) d
theorem look3_add3 (w : Nat → Nat → Nat) : ∀ (d a : Nat) (f : Nat → Nat), (∀ i, i < d → f i < 3) → look3 d (add3 w d a) f = a + sumN d fun j => w j (f j)
  | 0, a, _, _ => (Nat.add_zero a).symm
  | d + 1, a, f, hf => by
    have hr : ∀ i, i < d → f i < 3 := fun i hi => hf i (Nat.lt_succ_of_lt hi)
    have h3 := hf d (Nat.lt_succ_self d)
    show (match f d with
      | 0 => look3 d (add3 w d (a + w d 0)) f
      | 1 => look3 d (add3 w d (a + w d 1)) f
      | _ => look3 d (add3 w d (a + w d 2)) f) = a + (sumN d (fun j => w j (f j)) + w d (f d))
    match hx : f d, h3 with
    | 0, _ => show look3 d (add3 w d (a + w d 0)) f = _; rw [look3_add3 w d _ f hr]; omega
    | 1, _ => show look3 d (add3 w d (a + w d 1)) f = _; rw [look3_add3 w d _ f hr]; omega
    | 2, _ => show look3 d (add3 w d (a + w d 2)) f = _; rw [look3_add3 w d _ f hr]; omega

/-! ### Self-crossings -/
/-- number of pairs of edges on the same page -/
def pairs (d : Nat) (f : Nat → Nat) : Nat := sumN d fun j => sumN j fun i => bif f i == f j then 1 else 0
/-- the table of `pairs`; `x`, `y` and `z` count the edges on the three pages that are already fixed -/
noncomputable def self3 (d : Nat) : Nat → Nat → Nat → Nat → T3 Nat d :=
  Nat.rec (motive := fun d => Nat → Nat → Nat → Nat → T3 Nat d) (fun a _ _ _ => a)
    (fun _ ih a x y z => (ih (Nat.add a x) (Nat.succ x) y z, ih (Nat.add a y) x (Nat.succ y) z, ih (Nat.add a z) x y (Nat.succ z))) d
def three (x y z : Nat) : Nat → Nat := fun q => match q with | 0 => x | 1 => y | _ => z
theorem look3_self3 : ∀ (d a x y z : Nat) (f : Nat → Nat), (∀ i, i < d → f i < 3) → look3 d (self3 d a x y z) f = a + (sumN d (fun j => three x y z (f j)) + pairs d f)
  | 0, a, _, _, _, _, _ => (Nat.add_zero a).symm
  | d + 1, a, x, y, z, f, hf => by
    have hr : ∀ i, i < d → f i < 3 := fun i hi => hf i (Nat.lt_succ_of_lt hi)
    have h3 := hf d (Nat.lt_succ_self d)
    have e : pairs (d + 1) f = pairs d f + sumN d fun i => bif f i == f d then 1 else 0 := rfl
    rw [e]
    show (match f d with
      | 0 => look3 d (self3 d (a + x) (x + 1) y z) f
      | 1 => look3 d (self3 d (a + y) x (y + 1) z) f
      | _ => look3 d (self3 d (a + z) x y (z + 1)) f) = a + (sumN d (fun j => three x y z (f j)) + three x y z (f d) + (pairs d f + sumN d fun i => bif f i == f d then 1 else 0))
    match hx : f d, h3 with
    | 0, _ =>
      show look3 d (self3 d (a + x) (x + 1) y z) f = _
      rw [look3_self3 d _ _ _ _ f hr]
      have h : sumN d (fun j => three (x + 1) y z (f j)) = sumN d (fun j => three x y z (f j)) + sumN d fun i => bif f i == 0 then 1 else 0 := by
        rw [← sumN_add]; apply sumN_congr; intro j hj
        match hy : f j, hr j hj with
        | 0, _ => rfl
        | 1, _ => rfl
        | 2, _ => rfl
      rw [h]; show _ = a + (sumN d (fun j => three x y z (f j)) + x + _); omega
    | 1, _ =>
      show look3 d (self3 d (a + y) x (y + 1) z) f = _
      rw [look3_self3 d _ _ _ _ f hr]
      have h : sumN d (fun j => three x (y + 1) z (f j)) = sumN d (fun j => three x y z (f j)) + sumN d fun i => bif f i == 1 then 1 else 0 := by
        rw [← sumN_add]; apply sumN_congr; intro j hj
        match hy : f j, hr j hj with
        | 0, _ => rfl
        | 1, _ => rfl
        | 2, _ => rfl
      rw [h]; show _ = a + (sumN d (fun j => three x y z (f j)) + y + _); omega
    | 2, _ =>
      show look3 d (self3 d (a + z) x y (z + 1)) f = _
      rw [look3_self3 d _ _ _ _ f hr]
      have h : sumN d (fun j => three x y (z + 1) (f j)) = sumN d (fun j => three x y z (f j)) + sumN d fun i => bif f i == 2 then 1 else 0 := by
        rw [← sumN_add]; apply sumN_congr; intro j hj
        match hy : f j, hr j hj with
        | 0, _ => rfl
        | 1, _ => rfl
        | 2, _ => rfl
      rw [h]; show _ = a + (sumN d (fun j => three x y z (f j)) + z + _); omega

/-- a double sum over a square, split at the diagonal -/
theorem sumN_split (A : Nat → Nat → Nat) : ∀ m, sumN m (fun i => sumN m fun j => A i j) = sumN m (fun j => sumN j fun i => A i j + A j i) + sumN m fun i => A i i
  | 0 => rfl
  | m + 1 => by
    have h := sumN_split A m
    have e1 : sumN (m + 1) (fun i => sumN (m + 1) fun j => A i j) = sumN m (fun i => sumN m (fun j => A i j) + A i m) + (sumN m (fun j => A m j) + A m m) := rfl
    have e2 : sumN (m + 1) (fun j => sumN j fun i => A i j + A j i) = sumN m (fun j => sumN j fun i => A i j + A j i) + sumN m (fun i => A i m + A m i) := rfl
    have e3 : sumN (m + 1) (fun i => A i i) = sumN m (fun i => A i i) + A m m := rfl
    rw [e1, e2, e3, sumN_add m (fun i => sumN m fun j => A i j) (fun i => A i m), sumN_add m (fun i => A i m) (fun i => A m i), h]; omega

/-- Two vertices of the same type force one crossing for every pair of edges on the same page. -/
theorem cnt_self (m g : Nat) (f : Nat → Nat) : cnt m g g f f = pairs m f := by
  unfold cnt pairs
  rw [sumN_split fun i j => bif (f i == f j) && K g g i j then 1 else 0]
  have h0 : sumN m (fun i => bif (f i == f i) && K g g i i then 1 else 0) = 0 := by
    have : ∀ i, i < m → (bif (f i == f i) && K g g i i then 1 else 0) = 0 := by
      intro i _
      have : K g g i i = false := by rw [Bool.eq_false_iff]; intro h; rw [K_iff] at h; omega
      rw [this, Bool.and_false]; rfl
    rw [sumN_congr this, sumN_zero]
  rw [h0, Nat.add_zero]
  apply sumN_congr; intro j _
  apply sumN_congr; intro i hi
  have e : (f j == f i) = (f i == f j) := BEq.comm
  have hk : (K g g i j = true ∧ K g g j i = false) ∨ (K g g i j = false ∧ K g g j i = true) := by
    rw [Bool.eq_false_iff, Bool.eq_false_iff, Ne, Ne, K_iff, K_iff]; omega
  rw [e]
  rcases hk with ⟨a, b⟩ | ⟨a, b⟩ <;> rw [a, b] <;> cases (f i == f j) <;> rfl

/-! ### A test for four tables -/
noncomputable def allT (p : Nat → Nat → Nat → Nat → Bool) (d : Nat) : T3 Nat d → T3 Nat d → T3 Nat d → T3 Nat d → Bool :=
  Nat.rec (motive := fun d => T3 Nat d → T3 Nat d → T3 Nat d → T3 Nat d → Bool) (fun a b c e => p a b c e)
    (fun _ ih a b c e => and (ih a.1 b.1 c.1 e.1) (and (ih a.2.1 b.2.1 c.2.1 e.2.1) (ih a.2.2 b.2.2 c.2.2 e.2.2))) d
theorem allT_sound (p : Nat → Nat → Nat → Nat → Bool) : ∀ (d : Nat) (a b c e : T3 Nat d), allT p d a b c e = true → ∀ f : Nat → Nat, p (look3 d a f) (look3 d b f) (look3 d c f) (look3 d e f) = true
  | 0, _, _, _, _, h, _ => h
  | d + 1, a, b, c, e, h, f => by
    have h' : (allT p d a.1 b.1 c.1 e.1 && (allT p d a.2.1 b.2.1 c.2.1 e.2.1 && allT p d a.2.2 b.2.2 c.2.2 e.2.2)) = true := h
    rw [Bool.and_eq_true, Bool.and_eq_true] at h'
    simp only [look3]
    split
    · exact allT_sound p d _ _ _ _ h'.1 f
    · exact allT_sound p d _ _ _ _ h'.2.1 f
    · exact allT_sound p d _ _ _ _ h'.2.2 f

/-! ### Crossings with a fixed type -/
variable {m : Nat}
/-- crossings of the edge to `a j` on page `y` at a vertex in gap `g` with the edges at an earlier vertex of the type `τ` -/
def wL (τ : Ty m) (g j y : Nat) : Nat := sumN m fun i => bif (τ.fn i == y) && K τ.g g i j then 1 else 0
/-- the same for a later vertex of the type `τ` -/
def wR (τ : Ty m) (g i y : Nat) : Nat := sumN m fun j => bif (y == τ.fn j) && K g τ.g i j then 1 else 0
theorem cnt_left (τ : Ty m) (g : Nat) (f : Nat → Nat) : cnt m τ.g g τ.fn f = sumN m fun j => wL τ g j (f j) := sumN_comm m m _
theorem cnt_right (τ : Ty m) (g : Nat) (f : Nat → Nat) : cnt m g τ.g f τ.fn = sumN m fun i => wR τ g i (f i) := rfl
/-- crossings with `τ`, from the two orders -/
def comb (t g a b : Nat) : Nat := bif Nat.blt t g then a else bif Nat.blt g t then b else Nat.min a b
theorem comb_co (τ x : Ty m) : comb τ.g x.g (cnt m τ.g x.g τ.fn x.fn) (cnt m x.g τ.g x.fn τ.fn) = Ty.co τ x := by
  unfold comb Ty.co
  rw [blt_eq, blt_eq]
  by_cases h : τ.g.val < x.g.val
  · rw [decide_eq_true h, ite_eq_left h]; rfl
  · rw [decide_eq_false h, ite_eq_right h]
    by_cases h2 : x.g.val < τ.g.val
    · rw [decide_eq_true h2, ite_eq_left h2]; rfl
    · have e : x.g.val = τ.g.val := by omega
      rw [decide_eq_false h2, ite_eq_right h2, e]; rfl
end BookCrossing.Check
