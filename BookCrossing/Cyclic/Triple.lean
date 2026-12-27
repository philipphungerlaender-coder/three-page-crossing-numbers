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

end BookCrossing.Cyclic
