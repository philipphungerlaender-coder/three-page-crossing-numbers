import BookCrossing.Flag.Check0
import BookCrossing.Flag.Check1
import BookCrossing.Flag.Check2
import BookCrossing.Flag.Check3
import BookCrossing.Flag.Check4
import BookCrossing.Flag.Pages
import BookCrossing.Flag.Reduce
/-! The inequality for seven different positions and all choices of the pages. -/
namespace BookCrossing.Flag
open BookCrossing BookCrossing.Num

theorem refl_ok : (five.all fun w => rOK (ent (wa w)) (ent (wb w))) = true := by decide +kernel
theorem checks (w : Nat) (hw : w ∈ five) (b c d : Nat) (hb : b < 3) (hc : c < 3) (hd : d < 3) : okV (ent (wa w)) (ent (wb w)) b c d = true := by
  have hb' : b = 0 ∨ b = 1 ∨ b = 2 := by omega
  have hc' : c = 0 ∨ c = 1 ∨ c = 2 := by omega
  have hd' : d = 0 ∨ d = 1 ∨ d = 2 := by omega
  simp only [five, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl
  · rcases hb' with rfl | rfl | rfl
    · rcases hc' with rfl | rfl | rfl
      · rcases hd' with rfl | rfl | rfl
        · exact c0_000
        · exact c0_001
        · rfl
      · rcases hd' with rfl | rfl | rfl
        · exact c0_010
        · exact c0_011
        · exact c0_012
      · rcases hd' with rfl | rfl | rfl
        · rfl
        · rfl
        · rfl
    · rcases hc' with rfl | rfl | rfl
      · rcases hd' with rfl | rfl | rfl
        · exact c0_100
        · exact c0_101
        · exact c0_102
      · rcases hd' with rfl | rfl | rfl
        · exact c0_110
        · exact c0_111
        · exact c0_112
      · rcases hd' with rfl | rfl | rfl
        · exact c0_120
        · exact c0_121
        · exact c0_122
    · rcases hc' with rfl | rfl | rfl
      · rcases hd' with rfl | rfl | rfl
        · rfl
        · rfl
        · rfl
      · rcases hd' with rfl | rfl | rfl
        · rfl
        · rfl
        · rfl
      · rcases hd' with rfl | rfl | rfl
        · rfl
        · rfl
        · rfl
  · rcases hb' with rfl | rfl | rfl
    · rcases hc' with rfl | rfl | rfl
      · rcases hd' with rfl | rfl | rfl
        · exact c1_000
        · exact c1_001
        · rfl
      · rcases hd' with rfl | rfl | rfl
        · exact c1_010
        · exact c1_011
        · exact c1_012
      · rcases hd' with rfl | rfl | rfl
        · rfl
        · rfl
        · rfl
    · rcases hc' with rfl | rfl | rfl
      · rcases hd' with rfl | rfl | rfl
        · exact c1_100
        · exact c1_101
        · exact c1_102
      · rcases hd' with rfl | rfl | rfl
        · exact c1_110
        · exact c1_111
        · exact c1_112
      · rcases hd' with rfl | rfl | rfl
        · exact c1_120
        · exact c1_121
        · exact c1_122
    · rcases hc' with rfl | rfl | rfl
      · rcases hd' with rfl | rfl | rfl
        · rfl
        · rfl
        · rfl
      · rcases hd' with rfl | rfl | rfl
        · rfl
        · rfl
        · rfl
      · rcases hd' with rfl | rfl | rfl
        · rfl
        · rfl
        · rfl
  · rcases hb' with rfl | rfl | rfl
    · rcases hc' with rfl | rfl | rfl
      · rcases hd' with rfl | rfl | rfl
        · exact c2_000
        · exact c2_001
        · rfl
      · rcases hd' with rfl | rfl | rfl
        · exact c2_010
        · exact c2_011
        · exact c2_012
      · rcases hd' with rfl | rfl | rfl
        · rfl
        · rfl
        · rfl
    · rcases hc' with rfl | rfl | rfl
      · rcases hd' with rfl | rfl | rfl
        · exact c2_100
        · exact c2_101
        · exact c2_102
      · rcases hd' with rfl | rfl | rfl
        · exact c2_110
        · exact c2_111
        · exact c2_112
      · rcases hd' with rfl | rfl | rfl
        · exact c2_120
        · exact c2_121
        · exact c2_122
    · rcases hc' with rfl | rfl | rfl
      · rcases hd' with rfl | rfl | rfl
        · rfl
        · rfl
        · rfl
      · rcases hd' with rfl | rfl | rfl
        · rfl
        · rfl
        · rfl
      · rcases hd' with rfl | rfl | rfl
        · rfl
        · rfl
        · rfl
  · rcases hb' with rfl | rfl | rfl
    · rcases hc' with rfl | rfl | rfl
      · rcases hd' with rfl | rfl | rfl
        · exact c3_000
        · exact c3_001
        · rfl
      · rcases hd' with rfl | rfl | rfl
        · exact c3_010
        · exact c3_011
        · exact c3_012
      · rcases hd' with rfl | rfl | rfl
        · rfl
        · rfl
        · rfl
    · rcases hc' with rfl | rfl | rfl
      · rcases hd' with rfl | rfl | rfl
        · exact c3_100
        · exact c3_101
        · exact c3_102
      · rcases hd' with rfl | rfl | rfl
        · exact c3_110
        · exact c3_111
        · exact c3_112
      · rcases hd' with rfl | rfl | rfl
        · exact c3_120
        · exact c3_121
        · exact c3_122
    · rcases hc' with rfl | rfl | rfl
      · rcases hd' with rfl | rfl | rfl
        · rfl
        · rfl
        · rfl
      · rcases hd' with rfl | rfl | rfl
        · rfl
        · rfl
        · rfl
      · rcases hd' with rfl | rfl | rfl
        · rfl
        · rfl
        · rfl
  · rcases hb' with rfl | rfl | rfl
    · rcases hc' with rfl | rfl | rfl
      · rcases hd' with rfl | rfl | rfl
        · exact c4_000
        · exact c4_001
        · rfl
      · rcases hd' with rfl | rfl | rfl
        · exact c4_010
        · exact c4_011
        · exact c4_012
      · rcases hd' with rfl | rfl | rfl
        · rfl
        · rfl
        · rfl
    · rcases hc' with rfl | rfl | rfl
      · rcases hd' with rfl | rfl | rfl
        · exact c4_100
        · exact c4_101
        · exact c4_102
      · rcases hd' with rfl | rfl | rfl
        · exact c4_110
        · exact c4_111
        · exact c4_112
      · rcases hd' with rfl | rfl | rfl
        · exact c4_120
        · exact c4_121
        · exact c4_122
    · rcases hc' with rfl | rfl | rfl
      · rcases hd' with rfl | rfl | rfl
        · rfl
        · rfl
        · rfl
      · rcases hd' with rfl | rfl | rfl
        · rfl
        · rfl
        · rfl
      · rcases hd' with rfl | rfl | rfl
        · rfl
        · rfl
        · rfl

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
/-- the same for four vertices -/
theorem mt4_spec {κ : Type} (A : List Nat) (p : κ → Nat) (j0 j1 j2 j3 : κ) (h : mt4 A (p j0) (p j1) (p j2) (p j3) = true) :
    ∃ k : Nat → κ, (∀ f : κ → κ → κ → κ → Int, sym4 f j0 j1 j2 j3 = sym4 f (k 0) (k 1) (k 2) (k 3)) ∧ (∀ a, k a = j0 ∨ k a = j1 ∨ k a = j2 ∨ k a = j3) ∧
      ent A 0 = p (k 0) ∧ ent A 1 = p (k 1) ∧ ent A 2 = p (k 2) ∧ ent A 3 = p (k 3) := by
  have key : ∀ k0 k1 k2 k3 : κ, (∀ f : κ → κ → κ → κ → Int, sym4 f j0 j1 j2 j3 = sym4 f k0 k1 k2 k3) → (k0 = j0 ∨ k0 = j1 ∨ k0 = j2 ∨ k0 = j3) → (k1 = j0 ∨ k1 = j1 ∨ k1 = j2 ∨ k1 = j3) →
      (k2 = j0 ∨ k2 = j1 ∨ k2 = j2 ∨ k2 = j3) → (k3 = j0 ∨ k3 = j1 ∨ k3 = j2 ∨ k3 = j3) → eq4 A (p k0) (p k1) (p k2) (p k3) = true →
      ∃ k : Nat → κ, (∀ f : κ → κ → κ → κ → Int, sym4 f j0 j1 j2 j3 = sym4 f (k 0) (k 1) (k 2) (k 3)) ∧ (∀ a, k a = j0 ∨ k a = j1 ∨ k a = j2 ∨ k a = j3) ∧
        ent A 0 = p (k 0) ∧ ent A 1 = p (k 1) ∧ ent A 2 = p (k 2) ∧ ent A 3 = p (k 3) := by
    intro k0 k1 k2 k3 hs m0 m1 m2 m3 he
    unfold eq4 at he
    rw [Bool.and_eq_true] at he
    refine ⟨fun a => match a with | 0 => k0 | 1 => k1 | 2 => k2 | _ => k3, hs, ?_, (eq3_spec he.1).1, (eq3_spec he.1).2.1, (eq3_spec he.1).2.2, (Nat.eq_of_beq_eq_true he.2).symm⟩
    intro a
    match a with
    | 0 => exact m0
    | 1 => exact m1
    | 2 => exact m2
    | n + 3 => exact m3
  unfold mt4 at h
  simp only [Bool.or_eq_true] at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · exact key j0 j1 j2 j3 (fun _ => rfl) (by simp) (by simp) (by simp) (by simp) h
  · exact key j0 j1 j3 j2 (fun f => by simp only [sym4, sym3]; omega) (by simp) (by simp) (by simp) (by simp) h
  · exact key j0 j2 j1 j3 (fun f => by simp only [sym4, sym3]; omega) (by simp) (by simp) (by simp) (by simp) h
  · exact key j0 j2 j3 j1 (fun f => by simp only [sym4, sym3]; omega) (by simp) (by simp) (by simp) (by simp) h
  · exact key j0 j3 j1 j2 (fun f => by simp only [sym4, sym3]; omega) (by simp) (by simp) (by simp) (by simp) h
  · exact key j0 j3 j2 j1 (fun f => by simp only [sym4, sym3]; omega) (by simp) (by simp) (by simp) (by simp) h
  · exact key j1 j0 j2 j3 (fun f => by simp only [sym4, sym3]; omega) (by simp) (by simp) (by simp) (by simp) h
  · exact key j1 j0 j3 j2 (fun f => by simp only [sym4, sym3]; omega) (by simp) (by simp) (by simp) (by simp) h
  · exact key j1 j2 j0 j3 (fun f => by simp only [sym4, sym3]; omega) (by simp) (by simp) (by simp) (by simp) h
  · exact key j1 j2 j3 j0 (fun f => by simp only [sym4, sym3]; omega) (by simp) (by simp) (by simp) (by simp) h
  · exact key j1 j3 j0 j2 (fun f => by simp only [sym4, sym3]; omega) (by simp) (by simp) (by simp) (by simp) h
  · exact key j1 j3 j2 j0 (fun f => by simp only [sym4, sym3]; omega) (by simp) (by simp) (by simp) (by simp) h
  · exact key j2 j0 j1 j3 (fun f => by simp only [sym4, sym3]; omega) (by simp) (by simp) (by simp) (by simp) h
  · exact key j2 j0 j3 j1 (fun f => by simp only [sym4, sym3]; omega) (by simp) (by simp) (by simp) (by simp) h
  · exact key j2 j1 j0 j3 (fun f => by simp only [sym4, sym3]; omega) (by simp) (by simp) (by simp) (by simp) h
  · exact key j2 j1 j3 j0 (fun f => by simp only [sym4, sym3]; omega) (by simp) (by simp) (by simp) (by simp) h
  · exact key j2 j3 j0 j1 (fun f => by simp only [sym4, sym3]; omega) (by simp) (by simp) (by simp) (by simp) h
  · exact key j2 j3 j1 j0 (fun f => by simp only [sym4, sym3]; omega) (by simp) (by simp) (by simp) (by simp) h
  · exact key j3 j0 j1 j2 (fun f => by simp only [sym4, sym3]; omega) (by simp) (by simp) (by simp) (by simp) h
  · exact key j3 j0 j2 j1 (fun f => by simp only [sym4, sym3]; omega) (by simp) (by simp) (by simp) (by simp) h
  · exact key j3 j1 j0 j2 (fun f => by simp only [sym4, sym3]; omega) (by simp) (by simp) (by simp) (by simp) h
  · exact key j3 j1 j2 j0 (fun f => by simp only [sym4, sym3]; omega) (by simp) (by simp) (by simp) (by simp) h
  · exact key j3 j2 j0 j1 (fun f => by simp only [sym4, sym3]; omega) (by simp) (by simp) (by simp) (by simp) h
  · exact key j3 j2 j1 j0 (fun f => by simp only [sym4, sym3]; omega) (by simp) (by simp) (by simp) (by simp) h

/-- The sum over all orders of three and four vertices with different positions is nonnegative. -/
theorem H_nonneg {ι κ : Type} (x : ι → Nat) (y : κ → Nat) (c : ι → κ → Nat) (hc : ∀ i j, c i j < 3) (hxy : ∀ i j, x i ≠ y j) (i0 i1 i2 : ι) (j0 j1 j2 j3 : κ)
    (h1 : x i1 ≠ x i0) (h2 : x i2 ≠ x i0 ∧ x i2 ≠ x i1) (h3 : y j1 ≠ y j0) (h4 : y j2 ≠ y j0 ∧ y j2 ≠ y j1) (h5 : y j3 ≠ y j0 ∧ y j3 ≠ y j1 ∧ y j3 ≠ y j2) : 0 ≤ H x y c i0 i1 i2 j0 j1 j2 j3 := by
  let P : List Nat := [x i0, x i1, x i2, y j0, y j1, y j2, y j3]
  have m0 : x i0 ∈ P := by simp [P]
  have m1 : x i1 ∈ P := by simp [P]
  have m2 : x i2 ∈ P := by simp [P]
  have n0 : y j0 ∈ P := by simp [P]
  have n1 : y j1 ∈ P := by simp [P]
  have n2 : y j2 ∈ P := by simp [P]
  have n3 : y j3 ∈ P := by simp [P]
  have lt : ∀ z, z ∈ P → rk P z < 7 := fun z hz => rk_lt_length z P hz
  have g := allGood3_true
  unfold allGood3 at g
  have g0 := List.all_eq_true.1 g _ (mem_seven (lt _ m0))
  have g1 := List.all_eq_true.1 g0 _ (mem_seven (lt _ m1))
  rw [ne1_of (by simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro v rfl; exact rk_ne m1 m0 h1), Bool.not_true, Bool.false_or] at g1
  have g2 := List.all_eq_true.1 g1 _ (mem_seven (lt _ m2))
  rw [ne1_of (by simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro v (rfl | rfl) <;> first | exact rk_ne m2 m0 h2.1 | exact rk_ne m2 m1 h2.2), Bool.not_true, Bool.false_or] at g2
  obtain ⟨r, hr, g⟩ := List.any_eq_true.1 g2
  obtain ⟨w, hw, g⟩ := List.any_eq_true.1 g
  have hr7 : r < 7 := by
    simp only [seven, List.mem_cons, List.not_mem_nil, or_false] at hr; omega
  let φ : Nat → Nat := fun z => rot r (rk P z)
  have hφ : ∀ u v w, u ∈ P → v ∈ P → w ∈ P → cyc (φ u) (φ v) (φ w) = cyc u v w := by
    intro u v w hu hv hw
    show cyc (rot r (rk P u)) (rot r (rk P v)) (rot r (rk P w)) = _
    rw [rot_cyc r _ _ _ hr7 (lt u hu) (lt v hv) (lt w hw), rk_cyc hu hv hw]
  have hinj : ∀ u v, u ∈ P → v ∈ P → u ≠ v → φ u ≠ φ v := by
    intro u v hu hv huv
    have k := rk_ne hu hv huv
    have l1 := lt u hu
    have l2 := lt v hv
    show (rk P u + r) % 7 ≠ (rk P v + r) % 7
    omega
  have hlt : ∀ u, φ u < 7 := fun u => Nat.mod_lt _ (by decide)
  obtain ⟨k, ks, km, k0, k1, k2⟩ := mt_spec (wa w) (fun i => φ (x i)) i0 i1 i2 g
  have kP : ∀ a, x (k a) ∈ P := by
    intro a
    rcases km a with e | e | e <;> rw [e] <;> assumption
  have hwa : ∀ v, v ∈ wa w → ∃ a, v = φ (x (k a)) := by
    intro v hv
    have hl : wa w = [ent (wa w) 0, ent (wa w) 1, ent (wa w) 2] := by
      simp only [five, List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl | rfl | rfl | rfl <;> rfl
    rw [hl, k0, k1, k2] at hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩
  have hna : ∀ j, y j ∈ P → ∀ v, v ∈ wa w → φ (y j) ≠ v := by
    intro j hj v hv
    obtain ⟨a, rfl⟩ := hwa v hv
    exact hinj _ _ hj (kP a) (hxy _ _).symm
  have g4 := allGood4_true
  unfold allGood4 at g4
  have f0 := List.all_eq_true.1 g4 w hw
  have f1 := List.all_eq_true.1 f0 (φ (y j0)) (mem_seven (hlt _))
  rw [ne1_of (hna j0 n0), Bool.not_true, Bool.false_or] at f1
  have f2 := List.all_eq_true.1 f1 (φ (y j1)) (mem_seven (hlt _))
  rw [ne1_of (by
    intro v hv
    rcases List.mem_cons.1 hv with rfl | hv
    · exact hinj _ _ n1 n0 h3
    · exact hna j1 n1 v hv), Bool.not_true, Bool.false_or] at f2
  have f3 := List.all_eq_true.1 f2 (φ (y j2)) (mem_seven (hlt _))
  rw [ne1_of (by
    intro v hv
    rcases List.mem_cons.1 hv with rfl | hv
    · exact hinj _ _ n2 n1 h4.2
    · rcases List.mem_cons.1 hv with rfl | hv
      · exact hinj _ _ n2 n0 h4.1
      · exact hna j2 n2 v hv), Bool.not_true, Bool.false_or] at f3
  have f4 := List.all_eq_true.1 f3 (φ (y j3)) (mem_seven (hlt _))
  rw [ne1_of (by
    intro v hv
    rcases List.mem_cons.1 hv with rfl | hv
    · exact hinj _ _ n3 n2 h5.2.2
    · rcases List.mem_cons.1 hv with rfl | hv
      · exact hinj _ _ n3 n1 h5.2.1
      · rcases List.mem_cons.1 hv with rfl | hv
        · exact hinj _ _ n3 n0 h5.1
        · exact hna j3 n3 v hv), Bool.not_true, Bool.false_or] at f4
  obtain ⟨l, ls, lm, l0, l1, l2, l3⟩ := mt4_spec (wb w) (fun j => φ (y j)) j0 j1 j2 j3 f4
  have lP : ∀ a, y (l a) ∈ P := by
    intro a
    rcases lm a with e | e | e | e <;> rw [e] <;> assumption
  have e1 : H x y c i0 i1 i2 j0 j1 j2 j3 = H x y c (k 0) (k 1) (k 2) (l 0) (l 1) (l 2) (l 3) := by
    unfold H
    rw [ks]
    exact sym3_ext (fun a b d => ls _) _ _ _
  have e2 : H x y c (k 0) (k 1) (k 2) (l 0) (l 1) (l 2) (l 3) = H (fun a => x (k a)) (fun b => y (l b)) (fun a b => c (k a) (l b)) 0 1 2 0 1 2 3 := rfl
  have e3 := H_cyc (fun z => z ∈ P) φ hφ (fun a => x (k a)) (fun b => y (l b)) (fun a b => c (k a) (l b)) (ent (wa w)) (ent (wb w)) 0 1 2 0 1 2 3
    (kP 0) (kP 1) (kP 2) (lP 0) (lP 1) (lP 2) (lP 3) k0 k1 k2 l0 l1 l2 l3
  have e4 : H (ent (wa w)) (ent (wb w)) (fun a b => c (k a) (l b)) 0 1 2 0 1 2 3 =
      H (ent (wa w)) (ent (wb w)) (cf fun n => c (k (ent [0, 2, 1, 1, 2, 0, 1, 2, 0, 0, 1, 2] n)) (l (ent [3, 2, 1, 0, 0, 2, 3, 1, 0, 1, 2, 3] n))) 0 1 2 0 1 2 3 := by
    apply H_pages
    intro a b ha hb
    rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl <;> rfl
  rw [e1, e2, ← e3, e4]
  exact word_all _ _ (List.all_eq_true.1 refl_ok w hw) (checks w hw) _ fun n => hc _ _
end BookCrossing.Flag
