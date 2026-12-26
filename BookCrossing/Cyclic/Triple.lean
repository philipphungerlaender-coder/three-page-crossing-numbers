import BookCrossing.Cyclic.Local
/-! Crossings of all types with the three types of a triple. -/
namespace BookCrossing.Cyclic
open BookCrossing BookCrossing.Check
open BookCrossing.Num (W pack ones pack_add pack_const pack_congr okN okN_one Local)

/-! ### Three elements of a list -/
theorem lsum_perm {ι : Type} (F : ι → Int) {L L' : List ι} (h : L.Perm L') : lsum F L = lsum F L' := by
  induction h with
  | nil => rfl
  | cons x _ ih => simp only [lsum, ih]
  | swap x y l => simp only [lsum]; omega
  | trans _ _ ih1 ih2 => rw [ih1, ih2]
theorem pairs_perm {ι : Type} (F : ι → ι → Int) (sym : ∀ x y, F x y = F y x) {L L' : List ι} (h : L.Perm L') : pairs F L = pairs F L' := by
  induction h with
  | nil => rfl
  | cons x h ih => simp only [pairs, ih, lsum_perm _ h]
  | swap x y l => simp only [pairs, lsum, sym x y]; omega
  | trans _ _ ih1 ih2 => rw [ih1, ih2]
theorem perm_cons {ι : Type} {T : List ι} {x : ι} (h : x ∈ T) : ∃ S, T.Perm (x :: S) := by
  obtain ⟨A, B, e⟩ := List.append_of_mem h
  exact ⟨A ++ B, by rw [e]; exact List.perm_middle⟩
/-- three different elements can be moved to the front -/
theorem perm_three {ι : Type} {T : List ι} {x y z : ι} (hx : x ∈ T) (hy : y ∈ T) (hz : z ∈ T) (hyx : y ≠ x) (hzx : z ≠ x) (hzy : z ≠ y) : ∃ S, T.Perm (x :: y :: z :: S) := by
  obtain ⟨T1, p1⟩ := perm_cons hx
  obtain ⟨T2, p2⟩ := perm_cons ((List.mem_cons.mp (p1.mem_iff.mp hy)).resolve_left hyx)
  obtain ⟨T3, p3⟩ := perm_cons ((List.mem_cons.mp (p2.mem_iff.mp ((List.mem_cons.mp (p1.mem_iff.mp hz)).resolve_left hzx))).resolve_left hzy)
  exact ⟨T3, p1.trans ((p2.trans (p3.cons y)).cons x)⟩

/-! ### Rows of crossings -/
variable {m : Nat}
/-- crossings of two types, written with the distance of their gaps; for the same gap the distance is 0 or `m` -/
theorem co_crel (hG : Geo m) (x y : Ty m) : ∃ d, d ≤ m ∧ d % m = dist x y ∧ Ty.co x y = crel m d (rel x) (rel y) := by
  have l := dist_lt x y
  by_cases h : dist x y = 0
  · rcases Nat.le_total (crel m 0 (rel x) (rel y)) (crel m 0 (rel y) (rel x)) with h3 | h3
    · exact ⟨0, Nat.zero_le _, by rw [Nat.zero_mod, h], by rw [co_rel0 hG x y h, Nat.min_eq_left h3]⟩
    · exact ⟨m, Nat.le_refl _, by rw [Nat.mod_self, h], by rw [co_rel0 hG x y h, Nat.min_eq_right h3, crel_rev]⟩
  · exact ⟨dist x y, Nat.le_of_lt l, Nat.mod_eq_of_lt l, co_rel hG x y h⟩

/-- the number whose digits are the crossings of the type `f` with all types at the distance `d` -/
noncomputable def rowC (b m d : Nat) (f : Nat → Nat) : Nat :=
  Nat.add (xp b m 0 (look m (addR (fun i => Nat.mul 1 (rowX b m d i m)) m 0) (part f 0)))
    (Nat.add (xp b m 1 (look m (addR (fun i => Nat.mul 1 (rowX b m d i m)) m 0) (part f 1))) (xp b m 2 (look m (addR (fun i => Nat.mul 1 (rowX b m d i m)) m 0) (part f 2))))
theorem rowC_eq {b : Nat} (hb : m * m < 2 ^ b) (d : Nat) (f : Nat → Nat) (hf : ∀ i, i < m → f i < 3) : rowC b m d f = pack b m fun f' => crel m d f f' := by
  have key : ∀ q, q < 3 → xp b m q (look m (addR (fun i => Nat.mul 1 (rowX b m d i m)) m 0) (part f q)) = pack b m fun f' => cX m d (part f q) (part f' q) := by
    intro q hq
    rw [tabX_eq 1 d (part f q)]
    have e : (fun s' => 1 * cX m d (part f q) s') = cX m d (part f q) := by funext s'; exact Nat.one_mul _
    rw [e]
    exact xp_packS b m _ (fun s => Nat.lt_of_le_of_lt (cX_le m d _ s) hb) (fun s s' h => cX_congr m d _ h) q hq
  unfold rowC
  rw [key 0 (by decide), key 1 (by decide), key 2 (by decide)]
  show (pack b m fun f' => cX m d (part f 0) (part f' 0)) + ((pack b m fun f' => cX m d (part f 1) (part f' 1)) + pack b m fun f' => cX m d (part f 2) (part f' 2)) = _
  rw [← pack_add, ← pack_add]
  exact pack_congr fun f' => crel_eq m d f f' hf

/-- packed indicator of the types of a list at the distance `d` -/
noncomputable def mark (b : Nat) (F : List Ent) (d : Nat) : Nat := List.rec (motive := fun _ => Nat) 0 (fun e _ ih => bif Nat.beq e.d d then Nat.add ih (Nat.pow 2 (Nat.mul b e.c)) else ih) F
/-- all digits of `x` that are not 0 belong to types of the list -/
noncomputable def okMark (b m : Nat) (F : List Ent) (d x : Nat) : Bool :=
  allC b (fun c v => or (Nat.beq v 0) (F.any fun e => and (Nat.beq e.c c) (Nat.beq e.d d))) m 0 x
/-- indicator with digits 0 and 1, plus `2 ^ c - (s + 1)` -/
noncomputable def shiftM (c m s : Nat) (F : List Ent) (d : Nat) : Nat :=
  Nat.add (packF (Nat.succ c) m (fun v => bif Nat.beq v 0 then 0 else 1) (untab (Nat.succ c) m (mark (Nat.succ c) F d))) (Nat.mul (Nat.sub (Nat.pow 2 c) (Nat.succ s)) (ones (Nat.succ c) m))
/-- the number of crossings with three types is at least `s`, and more than `s` for all types at the distance `d` that are not in the list -/
noncomputable def tri3 (c m s : Nat) (F : List Ent) (A B Z : List Nat) (d d0 d1 d2 : Nat) : Bool :=
  and (okMark (Nat.succ c) m F d (mark (Nat.succ c) F d)) (A.all fun a => B.all fun b => Z.all fun z =>
    okN (Nat.mul (Nat.pow 2 c) (ones (Nat.succ c) m)) (Nat.add (rowC (Nat.succ c) m d0 (uncode a)) (Nat.add (rowC (Nat.succ c) m d1 (uncode b)) (Nat.add (rowC (Nat.succ c) m d2 (uncode z)) (shiftM c m s F d)))))

theorem tri3_sound {c s : Nat} (hc : 3 * (m * m) + 1 < 2 ^ c) (hs : s + 1 ≤ 2 ^ c) {F : List Ent} {A B Z : List Nat} {d d0 d1 d2 : Nat} (h : tri3 c m s F A B Z d d0 d1 d2 = true)
    {a b z : Nat} (ha : a ∈ A) (hb : b ∈ B) (hz : z ∈ Z) (f' : Nat → Nat) (hf' : ∀ i, i < m → f' i < 3) :
    s + 1 ≤ crel m d0 (uncode a) f' + (crel m d1 (uncode b) f' + crel m d2 (uncode z) f') ∨
      (s ≤ crel m d0 (uncode a) f' + (crel m d1 (uncode b) f' + crel m d2 (uncode z) f') ∧ ∃ e, e ∈ F ∧ e.d = d ∧ e.c = code m f') := by
  have h' : (okMark (c + 1) m F d (mark (c + 1) F d) && (A.all fun a => B.all fun b => Z.all fun z =>
    okN (Nat.mul (Nat.pow 2 c) (ones (c + 1) m)) (rowC (c + 1) m d0 (uncode a) + (rowC (c + 1) m d1 (uncode b) + (rowC (c + 1) m d2 (uncode z) + shiftM c m s F d))))) = true := h
  rw [Bool.and_eq_true] at h'
  obtain ⟨h1, h2⟩ := h'
  have h3 := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp h2 a ha) b hb) z hz
  have two : 2 ^ (c + 1) = 2 * 2 ^ c := by rw [Nat.pow_succ]; omega
  have hm : m * m < 2 ^ (c + 1) := by omega
  have hu : ∀ a i, i < m → uncode a i < 3 := fun a i _ => uncode_lt a i
  have e4 : shiftM c m s F d = pack (c + 1) m fun f => (bif Nat.beq (dig (c + 1) m (mark (c + 1) F d) f) 0 then 0 else 1) + (2 ^ c - (s + 1)) := by
    unfold shiftM
    rw [packF_eq, pack_add, pack_const]; rfl
  rw [rowC_eq hm d0 _ (hu a), rowC_eq hm d1 _ (hu b), rowC_eq hm d2 _ (hu z), e4, ← pack_add, ← pack_add, ← pack_add] at h3
  have hi : ∀ f, (bif Nat.beq (dig (c + 1) m (mark (c + 1) F d) f) 0 then 0 else 1 : Nat) ≤ 1 := fun f => by cases Nat.beq (dig (c + 1) m (mark (c + 1) F d) f) 0 <;> decide
  have h4 := okN_one (c := c) (d := m) (fun f f2 e => by
      show _ + (_ + (_ + (_ + _))) = _ + (_ + (_ + (_ + _)))
      rw [crel_congr d0 (fun _ _ => rfl) e, crel_congr d1 (fun _ _ => rfl) e, crel_congr d2 (fun _ _ => rfl) e, dig_congr _ _ _ _ _ e]) (fun f => by
      have := crel_le m d0 (uncode a) f
      have := crel_le m d1 (uncode b) f
      have := crel_le m d2 (uncode z) f
      have := hi f
      show _ + (_ + (_ + (_ + _))) < _
      omega) h3 f' hf'
  have h4 : 2 ^ c ≤ crel m d0 (uncode a) f' + (crel m d1 (uncode b) f' + (crel m d2 (uncode z) f' + ((bif Nat.beq (dig (c + 1) m (mark (c + 1) F d) f') 0 then 0 else 1) + (2 ^ c - (s + 1))))) := h4
  have h5 := allC_sound (c + 1) _ m 0 _ h1 f' hf'
  rw [Nat.zero_add] at h5
  have h6 : (Nat.beq (dig (c + 1) m (mark (c + 1) F d) f') 0 || F.any fun e => Nat.beq e.c (code m f') && Nat.beq e.d d) = true := h5
  cases h7 : Nat.beq (dig (c + 1) m (mark (c + 1) F d) f') 0 with
  | true => rw [h7] at h4; left; simp only [Bool.cond_true] at h4; omega
  | false =>
    rw [h7, Bool.false_or, List.any_eq_true] at h6
    rw [h7] at h4
    simp only [Bool.cond_false] at h4
    obtain ⟨e, he, h8⟩ := h6
    rw [Bool.and_eq_true] at h8
    exact .inr ⟨by omega, e, he, Nat.eq_of_beq_eq_true h8.2, Nat.eq_of_beq_eq_true h8.1⟩
end BookCrossing.Cyclic
