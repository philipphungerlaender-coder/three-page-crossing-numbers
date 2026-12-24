import BookCrossing.Num.Pack
/-! Fast evaluation in the kernel: only natural numbers, and recursors instead of compiled recursion.
Every function has a simple specification that is proved here. -/
namespace BookCrossing.Check
open BookCrossing BookCrossing.Num

/-! ### Packed tables indexed by subsets -/
/-- entry of a packed table (fields of `w` bits) that belongs to the set `s` -/
def fld (w : Nat) : (d : Nat) → Nat → (Nat → Bool) → Nat
  | 0, x, _ => x % 2 ^ w
  | d + 1, x, s => bif s d then fld w d (x / 2 ^ (w * 2 ^ d)) s else fld w d (x % 2 ^ (w * 2 ^ d)) s

theorem fld_lt (w : Nat) : ∀ (d x : Nat) (s : Nat → Bool), fld w d x s < 2 ^ w
  | 0, x, _ => Nat.mod_lt _ (Nat.pow_pos (by decide))
  | d + 1, x, s => by
    show (bif s d then _ else _) < _
    cases s d <;> exact fld_lt w d _ s

theorem fld_congr (w : Nat) : ∀ (d x : Nat) (s s' : Nat → Bool), (∀ i, i < d → s i = s' i) → fld w d x s = fld w d x s'
  | 0, _, _, _, _ => rfl
  | d + 1, x, s, s', h => by
    show (bif s d then _ else _) = (bif s' d then _ else _)
    rw [h d (Nat.lt_succ_self d)]
    cases s' d <;> exact fld_congr w d _ s s' fun i hi => h i (Nat.lt_succ_of_lt hi)

def cut (w d : Nat) : Nat := Nat.pow 2 (Nat.mul w (Nat.pow 2 d))
def c0 (b d : Nat) : Nat := Nat.sub (Nat.add (W b d) (Nat.mul (W b d) (W b d))) 1
def c1 (b d : Nat) : Nat := Nat.add 1 (Nat.mul (W b d) (W b d))
def c2 (b d : Nat) : Nat := Nat.add 1 (W b d)
def c3 (b d : Nat) : Nat := Nat.sub (Nat.mul (W b d) (W b d)) 1

/-- the packed number with digits `fld w d x (part f 0)`; similarly `ex1` and `ex2` for the other two parts -/
noncomputable def ex0 (b w d : Nat) : Nat → Nat :=
  Nat.rec (motive := fun _ => Nat → Nat) (fun x => Nat.mod x (Nat.pow 2 w)) (fun d ih x =>
    Nat.add (Nat.add (ih (Nat.div x (cut w d))) (ih (Nat.mod x (cut w d)))) (Nat.mul (c0 b d) (ih (Nat.mod x (cut w d))))) d
noncomputable def ex1 (b w d : Nat) : Nat → Nat :=
  Nat.rec (motive := fun _ => Nat → Nat) (fun x => Nat.mod x (Nat.pow 2 w)) (fun d ih x =>
    Nat.add (Nat.add (Nat.mul (c1 b d) (ih (Nat.mod x (cut w d)))) (ih (Nat.div x (cut w d)))) (Nat.mul (Wm b d) (ih (Nat.div x (cut w d))))) d
noncomputable def ex2 (b w d : Nat) : Nat → Nat :=
  Nat.rec (motive := fun _ => Nat → Nat) (fun x => Nat.mod x (Nat.pow 2 w)) (fun d ih x =>
    Nat.add (Nat.add (Nat.mul (c2 b d) (ih (Nat.mod x (cut w d)))) (ih (Nat.div x (cut w d)))) (Nat.mul (c3 b d) (ih (Nat.div x (cut w d))))) d

/-- the elements that `f` puts into part `q` -/
def part (f : Nat → Nat) (q : Nat) : Nat → Bool := fun i => f i == q

theorem fld_upd (w d x : Nat) (f : Nat → Nat) (y q : Nat) :
    fld w (d + 1) x (part (upd f d y) q) = bif y == q then fld w d (x / 2 ^ (w * 2 ^ d)) (part f q) else fld w d (x % 2 ^ (w * 2 ^ d)) (part f q) := by
  show (bif upd f d y d == q then _ else _) = _
  have h : upd f d y d = y := by simp [upd]
  rw [h]
  cases y == q <;> exact fld_congr w d _ _ _ fun i hi => by simp [part, upd, Nat.ne_of_lt hi]

theorem one_le_W (b d : Nat) : 1 ≤ W b d := W_pos b d

theorem ex0_eq (b w : Nat) : ∀ d x, ex0 b w d x = pack b d fun f => fld w d x (part f 0)
  | 0, _ => rfl
  | d + 1, x => by
    simp only [pack, fld_upd]
    show (ex0 b w d (x / 2 ^ (w * 2 ^ d)) + ex0 b w d (x % 2 ^ (w * 2 ^ d))) + ((W b d + W b d * W b d) - 1) * ex0 b w d (x % 2 ^ (w * 2 ^ d)) = _
    rw [ex0_eq b w d, ex0_eq b w d]
    show _ = pack b d (fun f => fld w d (x / 2 ^ (w * 2 ^ d)) (part f 0)) + W b d * (pack b d (fun f => fld w d (x % 2 ^ (w * 2 ^ d)) (part f 0)) + W b d * pack b d (fun f => fld w d (x % 2 ^ (w * 2 ^ d)) (part f 0)))
    generalize pack b d (fun f => fld w d (x / 2 ^ (w * 2 ^ d)) (part f 0)) = u
    generalize pack b d (fun f => fld w d (x % 2 ^ (w * 2 ^ d)) (part f 0)) = v
    obtain ⟨k, hk⟩ : ∃ k, W b d = k + 1 := ⟨W b d - 1, by have := one_le_W b d; omega⟩
    rw [hk]
    have e : (k + 1 + (k + 1) * (k + 1)) - 1 = k + (k + 1) * (k + 1) := by omega
    rw [e]; grind

theorem ex1_eq (b w : Nat) : ∀ d x, ex1 b w d x = pack b d fun f => fld w d x (part f 1)
  | 0, _ => rfl
  | d + 1, x => by
    simp only [pack, fld_upd]
    show ((1 + W b d * W b d) * ex1 b w d (x % 2 ^ (w * 2 ^ d)) + ex1 b w d (x / 2 ^ (w * 2 ^ d))) + (W b d - 1) * ex1 b w d (x / 2 ^ (w * 2 ^ d)) = _
    rw [ex1_eq b w d, ex1_eq b w d]
    show _ = pack b d (fun f => fld w d (x % 2 ^ (w * 2 ^ d)) (part f 1)) + W b d * (pack b d (fun f => fld w d (x / 2 ^ (w * 2 ^ d)) (part f 1)) + W b d * pack b d (fun f => fld w d (x % 2 ^ (w * 2 ^ d)) (part f 1)))
    generalize pack b d (fun f => fld w d (x / 2 ^ (w * 2 ^ d)) (part f 1)) = u
    generalize pack b d (fun f => fld w d (x % 2 ^ (w * 2 ^ d)) (part f 1)) = v
    obtain ⟨k, hk⟩ : ∃ k, W b d = k + 1 := ⟨W b d - 1, by have := one_le_W b d; omega⟩
    rw [hk]
    have e : (k + 1) - 1 = k := by omega
    rw [e]; grind

theorem ex2_eq (b w : Nat) : ∀ d x, ex2 b w d x = pack b d fun f => fld w d x (part f 2)
  | 0, _ => rfl
  | d + 1, x => by
    simp only [pack, fld_upd]
    show ((1 + W b d) * ex2 b w d (x % 2 ^ (w * 2 ^ d)) + ex2 b w d (x / 2 ^ (w * 2 ^ d))) + (W b d * W b d - 1) * ex2 b w d (x / 2 ^ (w * 2 ^ d)) = _
    rw [ex2_eq b w d, ex2_eq b w d]
    show _ = pack b d (fun f => fld w d (x % 2 ^ (w * 2 ^ d)) (part f 2)) + W b d * (pack b d (fun f => fld w d (x % 2 ^ (w * 2 ^ d)) (part f 2)) + W b d * pack b d (fun f => fld w d (x / 2 ^ (w * 2 ^ d)) (part f 2)))
    generalize pack b d (fun f => fld w d (x / 2 ^ (w * 2 ^ d)) (part f 2)) = u
    generalize pack b d (fun f => fld w d (x % 2 ^ (w * 2 ^ d)) (part f 2)) = v
    obtain ⟨k, hk⟩ : ∃ k, W b d = k + 1 := ⟨W b d - 1, by have := one_le_W b d; omega⟩
    rw [hk]
    have e : (k + 1) * (k + 1) - 1 = k * k + 2 * k := by
      have : (k + 1) * (k + 1) = k * k + 2 * k + 1 := by grind
      omega
    rw [e]; grind

/-- packed number for part `q` -/
noncomputable def ex (b w d q : Nat) (x : Nat) : Nat :=
  Nat.rec (motive := fun _ => Nat) (ex0 b w d x) (fun q' _ => Nat.rec (motive := fun _ => Nat) (ex1 b w d x) (fun _ _ => ex2 b w d x) q') q
theorem ex_eq (b w d x : Nat) : ∀ q, q < 3 → ex b w d q x = pack b d fun f => fld w d x (part f q)
  | 0, _ => ex0_eq b w d x
  | 1, _ => ex1_eq b w d x
  | 2, _ => ex2_eq b w d x

/-! ### Rows of a list of packed tables -/
/-- what remains of a packed table at the set `s`, before the last reduction -/
def res (w : Nat) : (d : Nat) → Nat → (Nat → Bool) → Nat
  | 0, x, _ => x
  | d + 1, x, s => bif s d then res w d (x / 2 ^ (w * 2 ^ d)) s else res w d (x % 2 ^ (w * 2 ^ d)) s
theorem res_mod (w : Nat) : ∀ d x s, res w d x s % 2 ^ w = fld w d x s
  | 0, _, _ => rfl
  | d + 1, x, s => by
    show (bif s d then _ else _) % _ = (bif s d then _ else _)
    cases s d <;> exact res_mod w d _ s

noncomputable def los (d : Nat) (ws : List Nat) : List Nat → List Nat :=
  List.rec (motive := fun _ => List Nat → List Nat) (fun _ => []) (fun w _ ih xs => List.rec (motive := fun _ => List Nat) [] (fun x xs' _ => Nat.mod x (cut w d) :: ih xs') xs) ws
noncomputable def his (d : Nat) (ws : List Nat) : List Nat → List Nat :=
  List.rec (motive := fun _ => List Nat → List Nat) (fun _ => []) (fun w _ ih xs => List.rec (motive := fun _ => List Nat) [] (fun x xs' _ => Nat.div x (cut w d) :: ih xs') xs) ws

/-- tree over all subsets; at every leaf `fin` is applied to the list of entries -/
noncomputable def tree {α : Type} (fin : List Nat → α) (ws : List Nat) (d : Nat) : List Nat → T α d :=
  Nat.rec (motive := fun d => List Nat → T α d) (fun xs => fin xs) (fun d ih xs => (ih (los d ws xs), ih (his d ws xs))) d

def ress (d : Nat) (s : Nat → Bool) : List Nat → List Nat → List Nat
  | w :: ws, x :: xs => res w d x s :: ress d s ws xs
  | _, _ => []

theorem ress_lo (d : Nat) (s : Nat → Bool) (h : s d = false) : ∀ ws xs, ress d s ws (los d ws xs) = ress (d + 1) s ws xs
  | [], _ => rfl
  | w :: ws, [] => rfl
  | w :: ws, x :: xs => by
    show res w d (x % 2 ^ (w * 2 ^ d)) s :: ress d s ws (los d ws xs) = (bif s d then _ else _) :: ress (d + 1) s ws xs
    rw [ress_lo d s h ws xs, h]; rfl
theorem ress_hi (d : Nat) (s : Nat → Bool) (h : s d = true) : ∀ ws xs, ress d s ws (his d ws xs) = ress (d + 1) s ws xs
  | [], _ => rfl
  | w :: ws, [] => rfl
  | w :: ws, x :: xs => by
    show res w d (x / 2 ^ (w * 2 ^ d)) s :: ress d s ws (his d ws xs) = (bif s d then _ else _) :: ress (d + 1) s ws xs
    rw [ress_hi d s h ws xs, h]; rfl
theorem ress_zero (s : Nat → Bool) : ∀ ws xs, ws.length = xs.length → ress 0 s ws xs = xs
  | [], [], _ => rfl
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | w :: ws, x :: xs, h => by
    show x :: ress 0 s ws xs = _
    rw [ress_zero s ws xs (by simpa using h)]

theorem length_los (d : Nat) : ∀ ws xs, ws.length = xs.length → ws.length = (los d ws xs).length
  | [], [], _ => rfl
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | w :: ws, x :: xs, h => by
    show _ = (_ :: los d ws xs).length
    rw [List.length_cons, List.length_cons, length_los d ws xs (by simpa using h)]
theorem length_his (d : Nat) : ∀ ws xs, ws.length = xs.length → ws.length = (his d ws xs).length
  | [], [], _ => rfl
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | w :: ws, x :: xs, h => by
    show _ = (_ :: his d ws xs).length
    rw [List.length_cons, List.length_cons, length_his d ws xs (by simpa using h)]

theorem look_tree {α : Type} (fin : List Nat → α) (ws : List Nat) (s : Nat → Bool) : ∀ (d : Nat) (xs : List Nat), ws.length = xs.length →
    look d (tree fin ws d xs) s = fin (ress d s ws xs)
  | 0, xs, h => by rw [ress_zero s ws xs h]; rfl
  | d + 1, xs, h => by
    show look d (bif s d then tree fin ws d (his d ws xs) else tree fin ws d (los d ws xs)) s = _
    cases hs : s d
    · show look d (tree fin ws d (los d ws xs)) s = _
      rw [look_tree fin ws s d _ (length_los d ws xs h), ress_lo d s hs]
    · show look d (tree fin ws d (his d ws xs)) s = _
      rw [look_tree fin ws s d _ (length_his d ws xs h), ress_hi d s hs]

/-- `∑ e * (x mod 2 ^ w) * X` over a list of triples `(w, e, X)` -/
noncomputable def dot (Q : List (Nat × Nat × Nat)) : List Nat → Nat :=
  List.rec (motive := fun _ => List Nat → Nat) (fun _ => 0) (fun t _ ih xs => List.rec (motive := fun _ => Nat) 0
    (fun x xs' _ => Nat.add (Nat.mul (Nat.mul t.2.1 (Nat.mod x (Nat.pow 2 t.1))) t.2.2) (ih xs')) xs) Q
/-- `∑ e * (2 ^ w - x mod 2 ^ w)` over a list of pairs `(w, e)` -/
noncomputable def dotc (Q : List (Nat × Nat)) : List Nat → Nat :=
  List.rec (motive := fun _ => List Nat → Nat) (fun _ => 0) (fun t _ ih xs => List.rec (motive := fun _ => Nat) 0
    (fun x xs' _ => Nat.add (Nat.mul t.2 (Nat.sub (Nat.pow 2 t.1) (Nat.mod x (Nat.pow 2 t.1)))) (ih xs')) xs) Q

/-! ### Partitions -/
noncomputable def all3 {α : Type} (p : α → α → α → Bool) (d : Nat) : T α d → T α d → T α d → Bool :=
  Nat.rec (motive := fun d => T α d → T α d → T α d → Bool) (fun a b c => p a b c)
    (fun _ ih a b c => and (ih a.2 b.1 c.1) (and (ih a.1 b.2 c.1) (ih a.1 b.1 c.2))) d

theorem all3_sound {α : Type} (p : α → α → α → Bool) : ∀ (d : Nat) (a b c : T α d), all3 p d a b c = true →
    ∀ f : Nat → Nat, (∀ i, i < d → f i < 3) → p (look d a (part f 0)) (look d b (part f 1)) (look d c (part f 2)) = true
  | 0, _, _, _, h, _, _ => h
  | d + 1, a, b, c, h, f, hf => by
    have h' : (all3 p d a.2 b.1 c.1 && (all3 p d a.1 b.2 c.1 && all3 p d a.1 b.1 c.2)) = true := h
    rw [Bool.and_eq_true, Bool.and_eq_true] at h'
    have hr : ∀ i, i < d → f i < 3 := fun i hi => hf i (Nat.lt_succ_of_lt hi)
    show p (look d (bif f d == 0 then a.2 else a.1) _) (look d (bif f d == 1 then b.2 else b.1) _) (look d (bif f d == 2 then c.2 else c.1) _) = true
    have h3 := hf d (Nat.lt_succ_self d)
    match hx : f d, h3 with
    | 0, _ => exact all3_sound p d _ _ _ h'.1 f hr
    | 1, _ => exact all3_sound p d _ _ _ h'.2.1 f hr
    | 2, _ => exact all3_sound p d _ _ _ h'.2.2 f hr

/-- tables over all partitions -/
def T3 (α : Type) : Nat → Type
  | 0 => α
  | d + 1 => T3 α d × T3 α d × T3 α d
/-- tabulation of a function of partitions -/
noncomputable def tab3 {α : Type} (d : Nat) : ((Nat → Nat) → α) → T3 α d :=
  Nat.rec (motive := fun d => ((Nat → Nat) → α) → T3 α d) (fun F => F fun _ => 0)
    (fun d ih F => (ih fun f => F (upd f d 0), ih fun f => F (upd f d 1), ih fun f => F (upd f d 2))) d
def look3 {α : Type} : (d : Nat) → T3 α d → (Nat → Nat) → α
  | 0, t, _ => t
  | d + 1, t, f => match f d with
    | 0 => look3 d t.1 f
    | 1 => look3 d t.2.1 f
    | _ => look3 d t.2.2 f
def LocalF {α : Type} (d : Nat) (F : (Nat → Nat) → α) : Prop := ∀ f f' : Nat → Nat, (∀ i, i < d → f i = f' i) → F f = F f'
theorem localF_upd {α : Type} {d : Nat} {F : (Nat → Nat) → α} (h : LocalF (d + 1) F) (x : Nat) : LocalF d fun f => F (upd f d x) := by
  intro f f' hf
  apply h
  intro i hi
  by_cases e : i = d
  · simp [upd, e]
  · simp [upd, e]; exact hf i (by omega)
theorem look3_tab3 {α : Type} : ∀ (d : Nat) (F : (Nat → Nat) → α), LocalF d F → ∀ f : Nat → Nat, (∀ i, i < d → f i < 3) → look3 d (tab3 d F) f = F f
  | 0, F, hl, f, _ => hl _ _ fun i hi => absurd hi (Nat.not_lt_zero i)
  | d + 1, F, hl, f, hf => by
    have hr : ∀ i, i < d → f i < 3 := fun i hi => hf i (Nat.lt_succ_of_lt hi)
    have key : ∀ x, f d = x → F f = F (upd f d x) := by
      intro x hx
      apply hl
      intro i _
      by_cases e : i = d
      · simp [upd, e, hx]
      · simp [upd, e]
    have h3 := hf d (Nat.lt_succ_self d)
    show (match f d with
      | 0 => look3 d (tab3 d fun f => F (upd f d 0)) f
      | 1 => look3 d (tab3 d fun f => F (upd f d 1)) f
      | _ => look3 d (tab3 d fun f => F (upd f d 2)) f) = _
    match hx : f d, h3 with
    | 0, _ => rw [key 0 hx]; exact look3_tab3 d _ (localF_upd hl 0) f hr
    | 1, _ => rw [key 1 hx]; exact look3_tab3 d _ (localF_upd hl 1) f hr
    | 2, _ => rw [key 2 hx]; exact look3_tab3 d _ (localF_upd hl 2) f hr

/-- packed number of a table over all partitions -/
noncomputable def pack3 (b d : Nat) : T3 Nat d → Nat :=
  Nat.rec (motive := fun d => T3 Nat d → Nat) (fun t => t) (fun d ih t => join b d (ih t.1) (ih t.2.1) (ih t.2.2)) d
theorem pack3_tab3 (b : Nat) : ∀ (d : Nat) (F : (Nat → Nat) → Nat), pack3 b d (tab3 d F) = pack b d F
  | 0, _ => rfl
  | d + 1, F => by
    show join b d (pack3 b d (tab3 d fun f => F (upd f d 0))) (pack3 b d (tab3 d fun f => F (upd f d 1))) (pack3 b d (tab3 d fun f => F (upd f d 2))) = _
    rw [join_eq, pack3_tab3 b d, pack3_tab3 b d, pack3_tab3 b d]; rfl

/-- all partitions, with an additional table -/
noncomputable def all4 {α β : Type} (p : α → α → α → β → Bool) (d : Nat) : T α d → T α d → T α d → T3 β d → Bool :=
  Nat.rec (motive := fun d => T α d → T α d → T α d → T3 β d → Bool) (fun a b c t => p a b c t)
    (fun _ ih a b c t => and (ih a.2 b.1 c.1 t.1) (and (ih a.1 b.2 c.1 t.2.1) (ih a.1 b.1 c.2 t.2.2))) d
theorem all4_sound {α β : Type} (p : α → α → α → β → Bool) : ∀ (d : Nat) (a b c : T α d) (t : T3 β d), all4 p d a b c t = true →
    ∀ f : Nat → Nat, (∀ i, i < d → f i < 3) → p (look d a (part f 0)) (look d b (part f 1)) (look d c (part f 2)) (look3 d t f) = true
  | 0, _, _, _, _, h, _, _ => h
  | d + 1, a, b, c, t, h, f, hf => by
    have h' : (all4 p d a.2 b.1 c.1 t.1 && (all4 p d a.1 b.2 c.1 t.2.1 && all4 p d a.1 b.1 c.2 t.2.2)) = true := h
    rw [Bool.and_eq_true, Bool.and_eq_true] at h'
    have hr : ∀ i, i < d → f i < 3 := fun i hi => hf i (Nat.lt_succ_of_lt hi)
    have h3 := hf d (Nat.lt_succ_self d)
    show p (look d (bif f d == 0 then a.2 else a.1) _) (look d (bif f d == 1 then b.2 else b.1) _) (look d (bif f d == 2 then c.2 else c.1) _) (match f d with
      | 0 => look3 d t.1 f
      | 1 => look3 d t.2.1 f
      | _ => look3 d t.2.2 f) = true
    match hx : f d, h3 with
    | 0, _ => exact all4_sound p d _ _ _ _ h'.1 f hr
    | 1, _ => exact all4_sound p d _ _ _ _ h'.2.1 f hr
    | 2, _ => exact all4_sound p d _ _ _ _ h'.2.2 f hr

end BookCrossing.Check
