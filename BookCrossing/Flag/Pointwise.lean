import BookCrossing.Flag.Check0
import BookCrossing.Flag.Check1
import BookCrossing.Flag.Check2
import BookCrossing.Flag.Check3
/-! The inequality for six different positions and all choices of the pages. -/
namespace BookCrossing.Flag
open BookCrossing BookCrossing.Num

theorem mem_four {w : Nat} (h : w ∈ [0, 1, 2, 3]) : okW (ent (wa w)) (ent (wb w)) = true := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl
  · exact check0
  · exact check1
  · exact check2
  · exact check3

theorem eq3_spec {A : List Nat} {u v w : Nat} (h : eq3 A u v w = true) : ent A 0 = u ∧ ent A 1 = v ∧ ent A 2 = w := by
  unfold eq3 at h
  simp only [Bool.and_eq_true] at h
  exact ⟨(Nat.eq_of_beq_eq_true h.1).symm, (Nat.eq_of_beq_eq_true h.2.1).symm, (Nat.eq_of_beq_eq_true h.2.2).symm⟩

/-- the names of three vertices can be changed so that their positions are the elements of `A` in this order -/
theorem mt_spec {ι : Type} (A : List Nat) (p : ι → Nat) (i0 i1 i2 : ι) (h : mt A (p i0) (p i1) (p i2) = true) :
    ∃ k : Nat → ι, (∀ f : ι → ι → ι → Int, sym3 f i0 i1 i2 = sym3 f (k 0) (k 1) (k 2)) ∧ (∀ a, k a = i0 ∨ k a = i1 ∨ k a = i2) ∧ ent A 0 = p (k 0) ∧ ent A 1 = p (k 1) ∧ ent A 2 = p (k 2) := by
  have key : ∀ k0 k1 k2 : ι, (∀ f : ι → ι → ι → Int, sym3 f i0 i1 i2 = sym3 f k0 k1 k2) → (k0 = i0 ∨ k0 = i1 ∨ k0 = i2) → (k1 = i0 ∨ k1 = i1 ∨ k1 = i2) → (k2 = i0 ∨ k2 = i1 ∨ k2 = i2) →
      eq3 A (p k0) (p k1) (p k2) = true →
      ∃ k : Nat → ι, (∀ f : ι → ι → ι → Int, sym3 f i0 i1 i2 = sym3 f (k 0) (k 1) (k 2)) ∧ (∀ a, k a = i0 ∨ k a = i1 ∨ k a = i2) ∧ ent A 0 = p (k 0) ∧ ent A 1 = p (k 1) ∧ ent A 2 = p (k 2) := by
    intro k0 k1 k2 hs m0 m1 m2 he
    refine ⟨fun a => match a with | 0 => k0 | 1 => k1 | _ => k2, hs, ?_, (eq3_spec he).1, (eq3_spec he).2.1, (eq3_spec he).2.2⟩
    intro a
    match a with
    | 0 => exact m0
    | 1 => exact m1
    | n + 2 => exact m2
  unfold mt at h
  simp only [Bool.or_eq_true] at h
  have P := fun f : ι → ι → ι → Int => sym3_perm f i0 i1 i2
  rcases h with h | h | h | h | h | h
  · exact key i0 i1 i2 (fun _ => rfl) (by simp) (by simp) (by simp) h
  · exact key i0 i2 i1 (fun f => (P f).1.symm) (by simp) (by simp) (by simp) h
  · exact key i1 i0 i2 (fun f => (P f).2.1.symm) (by simp) (by simp) (by simp) h
  · exact key i1 i2 i0 (fun f => (P f).2.2.1.symm) (by simp) (by simp) (by simp) h
  · exact key i2 i0 i1 (fun f => (P f).2.2.2.1.symm) (by simp) (by simp) (by simp) h
  · exact key i2 i1 i0 (fun f => (P f).2.2.2.2.symm) (by simp) (by simp) (by simp) h

theorem allGood_spec {r0 r1 r2 s0 s1 s2 : Nat} (a0 : r0 < 6) (a1 : r1 < 6) (a2 : r2 < 6) (b0 : s0 < 6) (b1 : s1 < 6) (b2 : s2 < 6)
    (h1 : ne1 r1 [r0] = true) (h2 : ne1 r2 [r0, r1] = true) (h3 : ne1 s0 [r0, r1, r2] = true) (h4 : ne1 s1 [r0, r1, r2, s0] = true) (h5 : ne1 s2 [r0, r1, r2, s0, s1] = true) :
    good r0 r1 r2 s0 s1 s2 = true := by
  have k0 := List.all_eq_true.1 allGood_true r0 (mem_six a0)
  have k1 := List.all_eq_true.1 k0 r1 (mem_six a1)
  rw [h1, Bool.not_true, Bool.false_or] at k1
  have k2 := List.all_eq_true.1 k1 r2 (mem_six a2)
  rw [h2, Bool.not_true, Bool.false_or] at k2
  have k3 := List.all_eq_true.1 k2 s0 (mem_six b0)
  rw [h3, Bool.not_true, Bool.false_or] at k3
  have k4 := List.all_eq_true.1 k3 s1 (mem_six b1)
  rw [h4, Bool.not_true, Bool.false_or] at k4
  have k5 := List.all_eq_true.1 k4 s2 (mem_six b2)
  rw [h5, Bool.not_true, Bool.false_or] at k5
  exact k5

/-- The sum over all orders of three vertices with different positions in both parts is nonnegative. -/
theorem H_nonneg {ι κ : Type} (x : ι → Nat) (y : κ → Nat) (c : ι → κ → Nat) (hc : ∀ i j, c i j < 3) (i0 i1 i2 : ι) (j0 j1 j2 : κ)
    (h1 : x i1 ≠ x i0) (h2 : x i2 ≠ x i0 ∧ x i2 ≠ x i1) (h3 : y j0 ≠ x i0 ∧ y j0 ≠ x i1 ∧ y j0 ≠ x i2) (h4 : y j1 ≠ x i0 ∧ y j1 ≠ x i1 ∧ y j1 ≠ x i2 ∧ y j1 ≠ y j0)
    (h5 : y j2 ≠ x i0 ∧ y j2 ≠ x i1 ∧ y j2 ≠ x i2 ∧ y j2 ≠ y j0 ∧ y j2 ≠ y j1) : 0 ≤ H x y c i0 i1 i2 j0 j1 j2 := by
  let P : List Nat := [x i0, x i1, x i2, y j0, y j1, y j2]
  have m0 : x i0 ∈ P := by simp [P]
  have m1 : x i1 ∈ P := by simp [P]
  have m2 : x i2 ∈ P := by simp [P]
  have n0 : y j0 ∈ P := by simp [P]
  have n1 : y j1 ∈ P := by simp [P]
  have n2 : y j2 ∈ P := by simp [P]
  have lt : ∀ z, z ∈ P → rk P z < 6 := fun z hz => rk_lt_length z P hz
  have g := allGood_spec (lt _ m0) (lt _ m1) (lt _ m2) (lt _ n0) (lt _ n1) (lt _ n2)
    (ne1_of (by simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro v rfl; exact rk_ne m1 m0 h1))
    (ne1_of (by simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro v (rfl | rfl) <;> first | exact rk_ne m2 m0 h2.1 | exact rk_ne m2 m1 h2.2))
    (ne1_of (by simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro v (rfl | rfl | rfl) <;> first | exact rk_ne n0 m0 h3.1 | exact rk_ne n0 m1 h3.2.1 | exact rk_ne n0 m2 h3.2.2))
    (ne1_of (by simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro v (rfl | rfl | rfl | rfl) <;> first | exact rk_ne n1 m0 h4.1 | exact rk_ne n1 m1 h4.2.1 | exact rk_ne n1 m2 h4.2.2.1 | exact rk_ne n1 n0 h4.2.2.2))
    (ne1_of (by simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro v (rfl | rfl | rfl | rfl | rfl) <;> first | exact rk_ne n2 m0 h5.1 | exact rk_ne n2 m1 h5.2.1 | exact rk_ne n2 m2 h5.2.2.1 | exact rk_ne n2 n0 h5.2.2.2.1 | exact rk_ne n2 n1 h5.2.2.2.2))
  unfold good at g
  obtain ⟨r, hr, g⟩ := List.any_eq_true.1 g
  obtain ⟨w, hw, g⟩ := List.any_eq_true.1 g
  rw [Bool.and_eq_true] at g
  have hr6 : r < 6 := by
    simp only [six, List.mem_cons, List.not_mem_nil, or_false] at hr; omega
  let φ : Nat → Nat := fun z => rot r (rk P z)
  have hφ : ∀ u v w, u ∈ P → v ∈ P → w ∈ P → cyc (φ u) (φ v) (φ w) = cyc u v w := by
    intro u v w hu hv hw
    show cyc (rot r (rk P u)) (rot r (rk P v)) (rot r (rk P w)) = _
    rw [rot_cyc r _ _ _ hr6 (lt u hu) (lt v hv) (lt w hw), rk_cyc hu hv hw]
  obtain ⟨k, ks, km, k0, k1, k2⟩ := mt_spec (wa w) (fun i => φ (x i)) i0 i1 i2 g.1
  obtain ⟨l, ls, lm, l0, l1, l2⟩ := mt_spec (wb w) (fun j => φ (y j)) j0 j1 j2 g.2
  have e1 : H x y c i0 i1 i2 j0 j1 j2 = H x y c (k 0) (k 1) (k 2) (l 0) (l 1) (l 2) := by
    unfold H
    rw [ks]
    exact sym3_ext (fun a b d => ls _) _ _ _
  have e2 : H x y c (k 0) (k 1) (k 2) (l 0) (l 1) (l 2) = H (fun a => x (k a)) (fun b => y (l b)) (fun a b => c (k a) (l b)) 0 1 2 0 1 2 := rfl
  have kP : ∀ a, x (k a) ∈ P := by
    intro a
    rcases km a with e | e | e <;> rw [e] <;> assumption
  have lP : ∀ a, y (l a) ∈ P := by
    intro a
    rcases lm a with e | e | e <;> rw [e] <;> assumption
  have e3 := H_cyc (fun z => z ∈ P) φ hφ (fun a => x (k a)) (fun b => y (l b)) (fun a b => c (k a) (l b)) (ent (wa w)) (ent (wb w)) 0 1 2 0 1 2
    (kP 0) (kP 1) (kP 2) (lP 0) (lP 1) (lP 2) k0 k1 k2 l0 l1 l2
  have e4 : H (ent (wa w)) (ent (wb w)) (fun a b => c (k a) (l b)) 0 1 2 0 1 2 =
      H (ent (wa w)) (ent (wb w)) (cf fun n => c (k (ent [0, 0, 1, 1, 2, 2, 0, 1, 2] n)) (l (ent [1, 2, 0, 2, 0, 1, 0, 1, 2] n))) 0 1 2 0 1 2 := by
    apply H_pages
    intro a b ha hb
    rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;> rfl
  rw [e1, e2, ← e3, e4]
  exact word_nonneg _ _ (mem_four hw) _ fun n => hc _ _
end BookCrossing.Flag
