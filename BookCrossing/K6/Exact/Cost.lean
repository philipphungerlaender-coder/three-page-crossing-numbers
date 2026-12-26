import BookCrossing.Cyclic.Words
/-! Types of b-vertices for `m = 6` as numbers below 4374 = 6 · 729: 729 times the gap plus the index of the page function, which is counted from the gap. The cost of two types, and its symmetries. -/
namespace BookCrossing.K6.Exact
open BookCrossing BookCrossing.Check BookCrossing.Cyclic
open BookCrossing.Num (K sumN sumN_comm sumN_congr sumN_le)

/-- crossings of two vertices in the same gap, in this order -/
def ordc (c c' : Nat) : Nat := crel 6 0 (uncode c) (uncode c')
/-- crossings that two vertices force if their gaps have the distance `e` -/
def cst (e c c' : Nat) : Nat := if e = 0 then min (ordc c c') (ordc c' c) else crel 6 e (uncode c) (uncode c')
/-- the gap of a type -/
def gap (t : Nat) : Nat := t / 729 % 6
/-- the index of its page function -/
def cd (t : Nat) : Nat := t % 729
/-- crossings that two vertices of the types `t` and `s` force -/
def D (t s : Nat) : Nat := cst ((gap s + 6 - gap t) % 6) (cd t) (cd s)

theorem gap_lt (t : Nat) : gap t < 6 := Nat.mod_lt _ (by decide)
theorem cd_lt (t : Nat) : cd t < 729 := Nat.mod_lt _ (by decide)

theorem X_flip : ∀ e, e < 6 → e ≠ 0 → ∀ i, i < 6 → ∀ j, j < 6 → X 6 e i j = X 6 (6 - e) j i := by decide
theorem crel_flip {e : Nat} (he : e < 6) (h0 : e ≠ 0) (f f' : Nat → Nat) : crel 6 e f f' = crel 6 (6 - e) f' f := by
  unfold crel
  rw [sumN_comm]
  apply sumN_congr; intro j hj
  apply sumN_congr; intro i hi
  rw [X_flip e he h0 i hi j hj, show (f i == f' j) = (f' j == f i) from BEq.comm]
theorem D_symm (t s : Nat) : D t s = D s t := by
  have h1 := gap_lt t; have h2 := gap_lt s
  unfold D cst
  by_cases h : (gap s + 6 - gap t) % 6 = 0
  · rw [ite_eq_left h, ite_eq_left (by omega), Nat.min_comm]
  · rw [ite_eq_right h, ite_eq_right (by omega), crel_flip (Nat.mod_lt _ (by decide)) h]
    congr 1; omega

theorem X_count : ∀ e, e < 6 → (sumN 6 fun i => sumN 6 fun j => bif X 6 e i j then 1 else 0) ≤ 15 := by decide
theorem crel_le15 {e : Nat} (he : e < 6) (f f' : Nat → Nat) : crel 6 e f f' ≤ 15 := by
  refine Nat.le_trans ?_ (X_count e he)
  unfold crel
  apply sumN_le; intro i _
  apply sumN_le; intro j _
  cases f i == f' j <;> cases X 6 e i j <;> decide
theorem cst_le {e : Nat} (he : e < 6) (c c' : Nat) : cst e c c' ≤ 15 := by
  unfold cst
  split
  · exact Nat.le_trans (Nat.min_le_left _ _) (crel_le15 (by decide) _ _)
  · exact crel_le15 he _ _
theorem D_le (t s : Nat) : D t s ≤ 15 := cst_le (Nat.mod_lt _ (by decide)) _ _

/-! ### Symmetries -/
/-- both types have the same gap, and `t` before `s` gives fewer crossings than `s` before `t` -/
def Bef (t s : Nat) : Prop := gap t = gap s ∧ ordc (cd t) (cd s) < ordc (cd s) (cd t)
/-- a map that preserves all costs -/
structure Hom (φ : Nat → Nat) : Prop where
  lt : ∀ t, t < 4374 → φ t < 4374
  cost : ∀ t, t < 4374 → ∀ s, s < 4374 → D (φ t) (φ s) = D t s
  bef : (∀ t, t < 4374 → ∀ s, s < 4374 → Bef t s → Bef (φ t) (φ s)) ∨ (∀ t, t < 4374 → ∀ s, s < 4374 → Bef t s → Bef (φ s) (φ t))
theorem Hom.comp {φ φ' : Nat → Nat} (a : Hom φ) (b : Hom φ') : Hom (fun t => φ (φ' t)) where
  lt t h := a.lt _ (b.lt _ h)
  cost t h s h' := by rw [a.cost _ (b.lt _ h) _ (b.lt _ h'), b.cost _ h _ h']
  bef := by
    rcases a.bef with x | x <;> rcases b.bef with y | y
    · exact .inl fun t h s h' q => x _ (b.lt _ h) _ (b.lt _ h') (y _ h _ h' q)
    · exact .inr fun t h s h' q => x _ (b.lt _ h') _ (b.lt _ h) (y _ h _ h' q)
    · exact .inr fun t h s h' q => x _ (b.lt _ h) _ (b.lt _ h') (y _ h _ h' q)
    · exact .inl fun t h s h' q => x _ (b.lt _ h') _ (b.lt _ h) (y _ h _ h' q)
/-- a symmetry `φ` of the costs with inverse `ψ` -/
structure Aut (φ ψ : Nat → Nat) : Prop where
  l : Hom φ
  r : Hom ψ
  inv : ∀ t, t < 4374 → ψ (φ t) = t
  inv' : ∀ t, t < 4374 → φ (ψ t) = t
theorem Aut.symm {φ ψ : Nat → Nat} (h : Aut φ ψ) : Aut ψ φ := ⟨h.r, h.l, h.inv', h.inv⟩
theorem Aut.comp {φ ψ φ' ψ' : Nat → Nat} (a : Aut φ ψ) (b : Aut φ' ψ') : Aut (fun t => φ (φ' t)) (fun t => ψ' (ψ t)) where
  l := a.l.comp b.l
  r := b.r.comp a.r
  inv t h := by show ψ' (ψ (φ (φ' t))) = t; rw [a.inv _ (b.l.lt _ h), b.inv _ h]
  inv' t h := by show φ (φ' (ψ' (ψ t))) = t; rw [b.inv' _ (a.r.lt _ h), a.inv' _ h]

theorem gap_mk {g c : Nat} (hg : g < 6) (hc : c < 729) : gap (729 * g + c) = g := by unfold gap; omega
theorem cd_mk {g c : Nat} (hc : c < 729) : cd (729 * g + c) = c := by unfold cd; omega
theorem mk_gap_cd {t : Nat} (h : t < 4374) : 729 * gap t + cd t = t := by unfold gap cd; omega

/-- rotation by `r` gaps -/
def rotA (r t : Nat) : Nat := 729 * ((gap t + r) % 6) + cd t
theorem gap_rot (q t : Nat) : gap (rotA q t) = (gap t + q) % 6 := gap_mk (Nat.mod_lt _ (by decide)) (cd_lt t)
theorem cd_rot (q t : Nat) : cd (rotA q t) = cd t := cd_mk (cd_lt t)
theorem hom_rot (r : Nat) : Hom (rotA r) where
  lt t _ := by
    have h1 := cd_lt t; have h2 : (gap t + r) % 6 < 6 := Nat.mod_lt _ (by decide)
    unfold rotA; omega
  cost t _ s _ := by
    have h1 := gap_lt t; have h2 := gap_lt s
    unfold D; rw [gap_rot, gap_rot, cd_rot, cd_rot]; congr 1; omega
  bef := .inl fun t _ s _ h => by unfold Bef at *; rw [gap_rot, gap_rot, cd_rot, cd_rot, h.1]; exact ⟨rfl, h.2⟩
theorem aut_rot (r : Nat) (hr : r ≤ 6) : Aut (rotA r) (rotA (6 - r)) := by
  have key : ∀ a b, a + b = 6 → ∀ t, t < 4374 → rotA b (rotA a t) = t := by
    intro a b hab t h
    have h2 := gap_lt t
    show 729 * ((gap (rotA a t) + b) % 6) + cd (rotA a t) = t
    rw [gap_rot, cd_rot, show ((gap t + a) % 6 + b) % 6 = gap t by omega, mk_gap_cd h]
  exact ⟨hom_rot r, hom_rot _, key r (6 - r) (by omega), key (6 - r) r (by omega)⟩

theorem uncode_eq (f : Nat → Nat) (hf : ∀ i, i < 6 → f i < 3) (i : Nat) (hi : i < 6) : uncode (code 6 f) i = f i := uncode_code hf i hi
theorem code_uncode (c : Nat) (hc : c < 729) : code 6 (uncode c) = c := by
  simp only [code, uncode]
  show 0 + c / 3 ^ 0 % 3 * 3 ^ 0 + c / 3 ^ 1 % 3 * 3 ^ 1 + c / 3 ^ 2 % 3 * 3 ^ 2 + c / 3 ^ 3 % 3 * 3 ^ 3 + c / 3 ^ 4 % 3 * 3 ^ 4 + c / 3 ^ 5 % 3 * 3 ^ 5 = c
  omega
theorem code_lt6 {f : Nat → Nat} (h : ∀ i, i < 6 → f i < 3) : code 6 f < 729 := code_lt h

/-- permutation of the pages -/
def pagA (w : List Bool) (t : Nat) : Nat := 729 * gap t + code 6 fun i => act w (uncode (cd t) i)
theorem act_append : ∀ (w w' : List Bool) (x : Nat), act (w ++ w') x = act w' (act w x)
  | [], _, _ => rfl
  | true :: w, w', x => act_append w w' (swA x)
  | false :: w, w', x => act_append w w' (swB x)
theorem swA_swA : ∀ x, x < 3 → swA (swA x) = x := by decide
theorem swB_swB : ∀ x, x < 3 → swB (swB x) = x := by decide
theorem act_reverse : ∀ (w : List Bool) (x : Nat), x < 3 → act w.reverse (act w x) = x
  | [], _, _ => rfl
  | true :: w, x, h => by
    rw [List.reverse_cons, act_append]
    show swA (act w.reverse (act w (swA x))) = x
    rw [act_reverse w _ (swA_lt h), swA_swA x h]
  | false :: w, x, h => by
    rw [List.reverse_cons, act_append]
    show swB (act w.reverse (act w (swB x))) = x
    rw [act_reverse w _ (swB_lt h), swB_swB x h]
theorem pag_lt (q : List Bool) (t i : Nat) : act q (uncode (cd t) i) < 3 := act_lt q (uncode_lt _ _)
theorem gap_pag (q : List Bool) (t : Nat) : gap (pagA q t) = gap t := gap_mk (gap_lt t) (code_lt6 fun i _ => pag_lt q t i)
theorem cd_pag (q : List Bool) (t : Nat) : cd (pagA q t) = code 6 fun i => act q (uncode (cd t) i) := cd_mk (code_lt6 fun i _ => pag_lt q t i)
theorem hom_pag (w : List Bool) : Hom (pagA w) := by
  have c2 : ∀ t s d, crel 6 d (uncode (cd (pagA w t))) (uncode (cd (pagA w s))) = crel 6 d (uncode (cd t)) (uncode (cd s)) := by
    intro t s d
    rw [cd_pag, cd_pag, crel_congr d (fun i hi => uncode_eq _ (fun i _ => pag_lt w t i) i hi) (fun i hi => uncode_eq _ (fun i _ => pag_lt w s i) i hi)]
    exact crel_act w d (fun i _ => uncode_lt _ _) (fun i _ => uncode_lt _ _)
  refine ⟨fun t _ => ?_, fun t _ s _ => ?_, .inl fun t _ s _ h => ?_⟩
  · have h1 := gap_lt t; have h2 := code_lt6 fun i _ => pag_lt w t i
    unfold pagA; omega
  · unfold D cst ordc; rw [gap_pag, gap_pag, c2, c2, c2]
  · unfold Bef ordc at *; rw [gap_pag, gap_pag, c2, c2]; exact h
theorem aut_pag (w : List Bool) : Aut (pagA w) (pagA w.reverse) := by
  have inv : ∀ q t, t < 4374 → pagA q.reverse (pagA q t) = t := by
    intro q t h
    show 729 * gap (pagA q t) + code 6 (fun i => act q.reverse (uncode (cd (pagA q t)) i)) = t
    rw [gap_pag, cd_pag, code_congr (f' := uncode (cd t)) fun i hi => by rw [uncode_eq _ (fun i _ => pag_lt q t i) i hi, act_reverse q _ (uncode_lt _ _)], code_uncode _ (cd_lt t), mk_gap_cd h]
  refine ⟨hom_pag w, hom_pag _, inv w, fun t h => ?_⟩
  have := inv w.reverse t h; rw [List.reverse_reverse] at this; exact this

/-- reflection of the line -/
def refA (t : Nat) : Nat := 729 * ((6 - gap t) % 6) + code 6 fun i => uncode (cd t) (5 - i)
theorem X_ref : ∀ e, e < 6 → e ≠ 0 → ∀ i, i < 6 → ∀ j, j < 6 → X 6 (6 - e) (5 - i) (5 - j) = X 6 e i j := by decide
theorem X_ref0 : ∀ i, i < 6 → ∀ j, j < 6 → X 6 0 (5 - i) (5 - j) = X 6 0 j i := by decide
theorem sumN_rev (G : Nat → Nat) : sumN 6 (fun i => G (5 - i)) = sumN 6 G := by
  show 0 + G 5 + G 4 + G 3 + G 2 + G 1 + G 0 = 0 + G 0 + G 1 + G 2 + G 3 + G 4 + G 5
  omega
theorem crel_ref {e : Nat} (he : e < 6) (h0 : e ≠ 0) (f f' : Nat → Nat) : crel 6 (6 - e) (fun i => f (5 - i)) (fun i => f' (5 - i)) = crel 6 e f f' := by
  have h1 : crel 6 (6 - e) (fun i => f (5 - i)) (fun i => f' (5 - i)) = sumN 6 fun i => sumN 6 fun j => bif (f (5 - i) == f' (5 - j)) && X 6 e (5 - i) (5 - j) then 1 else 0 := by
    apply sumN_congr; intro i hi
    apply sumN_congr; intro j hj
    have := X_ref e he h0 (5 - i) (by omega) (5 - j) (by omega)
    rw [show 5 - (5 - i) = i by omega, show 5 - (5 - j) = j by omega] at this
    rw [this]
  rw [h1, sumN_rev fun i => sumN 6 fun j => bif (f i == f' (5 - j)) && X 6 e i (5 - j) then 1 else 0]
  apply sumN_congr; intro i hi
  exact sumN_rev fun j => bif (f i == f' j) && X 6 e i j then 1 else 0
theorem crel_ref0 (f f' : Nat → Nat) : crel 6 0 (fun i => f (5 - i)) (fun i => f' (5 - i)) = crel 6 0 f' f := by
  have h1 : crel 6 0 (fun i => f (5 - i)) (fun i => f' (5 - i)) = sumN 6 fun i => sumN 6 fun j => bif (f' (5 - j) == f (5 - i)) && X 6 0 (5 - j) (5 - i) then 1 else 0 := by
    apply sumN_congr; intro i hi
    apply sumN_congr; intro j hj
    rw [X_ref0 j hj i hi, show (f (5 - i) == f' (5 - j)) = (f' (5 - j) == f (5 - i)) from BEq.comm]
  rw [h1, sumN_rev fun i => sumN 6 fun j => bif (f' (5 - j) == f i) && X 6 0 (5 - j) i then 1 else 0]
  unfold crel
  rw [sumN_comm]
  exact sumN_rev fun j => sumN 6 fun i => bif (f' j == f i) && X 6 0 j i then 1 else 0
theorem aut_ref : Aut refA refA := by
  have u : ∀ t i, uncode (cd t) i < 3 := fun t i => uncode_lt _ _
  have hf : ∀ t i, i < 6 → uncode (cd t) (5 - i) < 3 := fun t i _ => u t _
  have g1 : ∀ t, gap (refA t) = (6 - gap t) % 6 := fun t => gap_mk (Nat.mod_lt _ (by decide)) (code_lt6 (hf t))
  have c1 : ∀ t, cd (refA t) = code 6 fun i => uncode (cd t) (5 - i) := fun t => cd_mk (code_lt6 (hf t))
  have l : ∀ t, refA t < 4374 := fun t => by
    have h1 : (6 - gap t) % 6 < 6 := Nat.mod_lt _ (by decide)
    have h2 := code_lt6 (hf t)
    unfold refA; omega
  have c2 : ∀ t s d, crel 6 d (uncode (cd (refA t))) (uncode (cd (refA s))) = crel 6 d (fun i => uncode (cd t) (5 - i)) (fun i => uncode (cd s) (5 - i)) := by
    intro t s d
    rw [c1, c1, crel_congr d (fun i hi => uncode_eq _ (hf t) i hi) (fun i hi => uncode_eq _ (hf s) i hi)]
  have inv : ∀ t, t < 4374 → refA (refA t) = t := by
    intro t h
    have h1 := gap_lt t
    show 729 * ((6 - gap (refA t)) % 6) + code 6 (fun i => uncode (cd (refA t)) (5 - i)) = t
    rw [g1, c1, code_congr (f' := uncode (cd t)) fun i hi => by rw [uncode_eq _ (hf t) (5 - i) (by omega), show 5 - (5 - i) = i by omega], code_uncode _ (cd_lt t),
      show (6 - (6 - gap t) % 6) % 6 = gap t by omega, mk_gap_cd h]
  have hom : Hom refA := by
    refine ⟨fun t _ => l t, fun t _ s _ => ?_, .inr fun t _ s _ h => ?_⟩
    · have h1 := gap_lt t; have h2 := gap_lt s
      unfold D cst ordc; rw [g1, g1, c2, c2, c2, crel_ref0, crel_ref0]
      by_cases h : (gap s + 6 - gap t) % 6 = 0
      · rw [ite_eq_left h, ite_eq_left (by omega), Nat.min_comm]
      · rw [ite_eq_right h, ite_eq_right (by omega), ← crel_ref (Nat.mod_lt _ (by decide)) h]
        congr 1; omega
    · unfold Bef ordc at *; rw [g1, g1, c2, c2, crel_ref0, crel_ref0, h.1]; exact ⟨rfl, h.2⟩
  exact ⟨hom, hom, inv, inv⟩
end BookCrossing.K6.Exact
