import BookCrossing.Stable.Every
import BookCrossing.Stable.Normal
/-!
# Almost all drawings of `K_{3,4}` in a good drawing are normal
-/
namespace BookCrossing.Stable
open BookCrossing BookCrossing.Num BookCrossing.Flag

def NormalC (C : Cf) : Bool := normal (fun s => C.x s.val) (fun t => C.y t.val) fun s t => C.c s.val t.val

/-! ## The definition with numbers for the vertices -/
/-- the slot of the vertex number `l` for the groups `u` and `v` -/
def so (u v : Nat → Nat) (l : Nat) : Nat := bif Nat.blt l 3 then 2 * u l + 1 else 2 * v (l - 3)
def mi (f : Nat → Nat) (l : Nat) : Nat := (6 - f l) % 6
/-- the slots never decrease, starting from some vertex -/
def Fits (z f : Nat → Nat) : Prop := ∃ a, a < 7 ∧ ∀ b d, b < 7 → d < 7 → before (z a) (z b) (z d) = true → (f b + 6 - f a) % 6 ≤ (f d + 6 - f a) % 6
theorem cyclic_iff (z f : Nat → Nat) : cyclic (seven.map fun l => (z l, f l)) = true ↔ Fits z f := by
  unfold cyclic Fits
  constructor
  · intro h
    obtain ⟨p, hp, h1⟩ := List.any_eq_true.1 h
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hp
    have ha7 : a < 7 := by simp only [seven, List.mem_cons, List.not_mem_nil, or_false] at ha; omega
    refine ⟨a, ha7, fun b d hb hd hbd => ?_⟩
    have h2 := List.all_eq_true.1 (List.all_eq_true.1 h1 _ (List.mem_map.2 ⟨b, mem_seven hb, rfl⟩)) _ (List.mem_map.2 ⟨d, mem_seven hd, rfl⟩)
    simp only [hbd, Bool.not_true, Bool.false_or, decide_eq_true_eq] at h2
    exact h2
  · rintro ⟨a, ha, h1⟩
    refine List.any_eq_true.2 ⟨_, List.mem_map.2 ⟨a, mem_seven ha, rfl⟩, List.all_eq_true.2 fun p hp => List.all_eq_true.2 fun q hq => ?_⟩
    obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hp
    obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hq
    have hb7 : b < 7 := by simp only [seven, List.mem_cons, List.not_mem_nil, or_false] at hb; omega
    have hd7 : d < 7 := by simp only [seven, List.mem_cons, List.not_mem_nil, or_false] at hd; omega
    show (!before (z a) (z b) (z d) || decide ((f b + 6 - f a) % 6 ≤ (f d + 6 - f a) % 6)) = true
    cases e : before (z a) (z b) (z d)
    · rfl
    · simp only [Bool.not_true, Bool.false_or, decide_eq_true_eq]; exact h1 b d hb7 hd7 e
/-- the groups for a given number `t` -/
def gu (c : Nat → Nat → Nat) (t i : Nat) : Nat := (c i 0 + t) % 3
def gv (c : Nat → Nat → Nat) (t j : Nat) : Nat := (c 0 j + 6 - c 0 0 - t) % 3
theorem ordered_iff (C : Cf) (t : Nat) : ordered (fun s : Fin 3 => C.x s.val) (fun s : Fin 4 => C.y s.val) (fun s t => C.c s.val t.val) t = true ↔
    Fits (zz C.x C.y) (so (gu C.c t) (gv C.c t)) ∨ Fits (zz C.x C.y) (mi (so (gu C.c t) (gv C.c t))) := by
  rw [← cyclic_iff, ← cyclic_iff]
  unfold ordered
  rw [Bool.or_eq_true]
  exact Iff.rfl
theorem additive_iff (c : Nat → Nat → Nat) : additive (fun (s : Fin 3) (t : Fin 4) => c s.val t.val) = true ↔ ∀ i j, i < 3 → j < 4 → (c i j + c 0 0) % 3 = (c i 0 + c 0 j) % 3 := by
  unfold additive
  constructor
  · intro h i j hi hj
    have h1 := List.all_eq_true.1 (List.all_eq_true.1 h ⟨i, hi⟩ (List.mem_finRange _)) ⟨j, hj⟩ (List.mem_finRange _)
    exact eq_of_beq h1
  · intro h
    exact List.all_eq_true.2 fun i _ => List.all_eq_true.2 fun j _ => beq_iff_eq.2 (h i.val j.val i.isLt j.isLt)
theorem distinct_iff (C : Cf) : distinct (fun s : Fin 3 => C.x s.val) (fun s : Fin 4 => C.y s.val) = true ↔ Dist C := by
  constructor
  · intro h
    unfold distinct at h
    rw [Bool.and_eq_true] at h
    have hx : ∀ i j : Fin 3, i ≠ j → C.x i.val ≠ C.x j.val := by
      intro i j hij
      have h1 := List.all_eq_true.1 (List.all_eq_true.1 h.1 i (List.mem_finRange _)) j (List.mem_finRange _)
      simpa [hij] using h1
    have hy : ∀ i j : Fin 4, i ≠ j → C.y i.val ≠ C.y j.val := by
      intro i j hij
      have h1 := List.all_eq_true.1 (List.all_eq_true.1 h.2 i (List.mem_finRange _)) j (List.mem_finRange _)
      simpa [hij] using h1
    exact ⟨⟨hx 0 1 (by decide), hx 0 2 (by decide), hx 1 2 (by decide)⟩, ⟨hy 0 1 (by decide), hy 0 2 (by decide), hy 1 2 (by decide)⟩, hy 0 3 (by decide), hy 1 3 (by decide), hy 2 3 (by decide)⟩
  · intro hd
    have h1 : C.x 0 ≠ C.x 1 := hd.1.1
    have h2 : C.x 0 ≠ C.x 2 := hd.1.2.1
    have h3 : C.x 1 ≠ C.x 2 := hd.1.2.2
    have g1 : C.y 0 ≠ C.y 1 := hd.2.1.1
    have g2 : C.y 0 ≠ C.y 2 := hd.2.1.2.1
    have g3 : C.y 1 ≠ C.y 2 := hd.2.1.2.2
    have g4 : C.y 0 ≠ C.y 3 := hd.2.2.1
    have g5 : C.y 1 ≠ C.y 3 := hd.2.2.2.1
    have g6 : C.y 2 ≠ C.y 3 := hd.2.2.2.2
    have hx : ∀ u v, u < 3 → v < 3 → u ≠ v → C.x u ≠ C.x v := by
      intro u v hu hv huv
      have a1 : u = 0 ∨ u = 1 ∨ u = 2 := by omega
      have a2 : v = 0 ∨ v = 1 ∨ v = 2 := by omega
      rcases a1 with rfl | rfl | rfl <;> rcases a2 with rfl | rfl | rfl <;> first | exact absurd rfl huv | assumption | (intro e; exact absurd e.symm (by assumption))
    have hy : ∀ u v, u < 4 → v < 4 → u ≠ v → C.y u ≠ C.y v := by
      intro u v hu hv huv
      have a1 : u = 0 ∨ u = 1 ∨ u = 2 ∨ u = 3 := by omega
      have a2 : v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 := by omega
      rcases a1 with rfl | rfl | rfl | rfl <;> rcases a2 with rfl | rfl | rfl | rfl <;> first | exact absurd rfl huv | assumption | (intro e; exact absurd e.symm (by assumption))
    unfold distinct
    rw [Bool.and_eq_true]
    constructor
    · refine List.all_eq_true.2 fun i _ => List.all_eq_true.2 fun j _ => ?_
      by_cases e : i = j
      · simp [e]
      · have := hx i.val j.val i.isLt j.isLt fun h => e (Fin.ext h)
        simp [this]
    · refine List.all_eq_true.2 fun i _ => List.all_eq_true.2 fun j _ => ?_
      by_cases e : i = j
      · simp [e]
      · have := hy i.val j.val i.isLt j.isLt fun h => e (Fin.ext h)
        simp [this]
theorem normal_iff (C : Cf) : NormalC C = true ↔ Dist C ∧ (∀ i j, i < 3 → j < 4 → (C.c i j + C.c 0 0) % 3 = (C.c i 0 + C.c 0 j) % 3) ∧
    ∃ t, t < 3 ∧ (Fits (zz C.x C.y) (so (gu C.c t) (gv C.c t)) ∨ Fits (zz C.x C.y) (mi (so (gu C.c t) (gv C.c t)))) := by
  unfold NormalC normal
  rw [Bool.and_eq_true, Bool.and_eq_true, Bool.or_eq_true, Bool.or_eq_true, distinct_iff, additive_iff, ordered_iff, ordered_iff, ordered_iff]
  constructor
  · rintro ⟨⟨h1, h2⟩, (h | h) | h⟩
    · exact ⟨h1, h2, 0, by decide, h⟩
    · exact ⟨h1, h2, 1, by decide, h⟩
    · exact ⟨h1, h2, 2, by decide, h⟩
  · rintro ⟨h1, h2, t, ht, h⟩
    refine ⟨⟨h1, h2⟩, ?_⟩
    have : t = 0 ∨ t = 1 ∨ t = 2 := by omega
    rcases this with rfl | rfl | rfl
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr h)
    · exact Or.inr h

/-! ## Only the cyclic order matters -/
theorem before_iff (z p q : Nat) : before z p q = true ↔ (p < z ∧ q < z ∧ p < q) ∨ (z ≤ p ∧ z ≤ q ∧ p < q) ∨ (z ≤ p ∧ q < z) := by
  unfold before
  by_cases h1 : p < z <;> by_cases h2 : q < z
  · have e : decide (p < z) = decide (q < z) := by rw [decide_eq_true h1, decide_eq_true h2]
    rw [ite_eq_left e, decide_eq_true_eq]; omega
  · have e : decide (p < z) ≠ decide (q < z) := by rw [decide_eq_true h1, decide_eq_false h2]; decide
    rw [ite_eq_right e, decide_eq_true_eq]; omega
  · have e : decide (p < z) ≠ decide (q < z) := by rw [decide_eq_false h1, decide_eq_true h2]; decide
    rw [ite_eq_right e, decide_eq_true_eq]; omega
  · have e : decide (p < z) = decide (q < z) := by rw [decide_eq_false h1, decide_eq_false h2]
    rw [ite_eq_left e, decide_eq_true_eq]; omega
theorem before_same {z z' : Nat → Nat} (h : Same z z') (hz : Inj7 z) (hz' : Inj7 z') {a b d : Nat} (ha : a < 7) (hb : b < 7) (hd : d < 7) (e : before (z' a) (z' b) (z' d) = true) : before (z a) (z b) (z d) = true := by
  rw [before_iff] at e ⊢
  by_cases e1 : a = b
  · subst e1
    by_cases e2 : a = d
    · subst e2; omega
    · have := hz a d ha hd e2
      omega
  · by_cases e2 : b = d
    · subst e2; omega
    · by_cases e3 : a = d
      · subst e3; omega
      · have k := cyc_eq (h a b d ha hb hd)
        have k1 := hz a b ha hb e1
        have k2 := hz b d hb hd e2
        have k3 := hz a d ha hd e3
        have k4 := hz' a b ha hb e1
        have k5 := hz' b d hb hd e2
        have k6 := hz' a d ha hd e3
        omega
theorem same_symm {z z' : Nat → Nat} (h : Same z z') : Same z' z := fun u v w hu hv hw => (h u v w hu hv hw).symm
theorem fits_same {z z' f : Nat → Nat} (h : Same z z') (hz : Inj7 z) (hz' : Inj7 z') (hf : Fits z' f) : Fits z f := by
  obtain ⟨a, ha, h1⟩ := hf
  exact ⟨a, ha, fun b d hb hd e => h1 b d hb hd (before_same (same_symm h) hz' hz ha hb hd e)⟩

/-! ## Other names for the vertices -/
/-- the names can be changed back -/
theorem inv3 {s0 s1 s2 : Nat} (hs : P3 s0 s1 s2) {i : Nat} (hi : i < 3) : ∃ i', i' < 3 ∧ e3 s0 s1 s2 i' = i := by
  have h := hs
  unfold P3 at h
  by_cases h0 : s0 = i
  · exact ⟨0, by decide, h0⟩
  · by_cases h1 : s1 = i
    · exact ⟨1, by decide, h1⟩
    · exact ⟨2, by decide, by show s2 = i; omega⟩
theorem inv4 {t0 t1 t2 t3 : Nat} (ht : P4 t0 t1 t2 t3) {j : Nat} (hj : j < 4) : ∃ j', j' < 4 ∧ e4 t0 t1 t2 t3 j' = j := by
  have h := ht
  unfold P4 at h
  by_cases h0 : t0 = j
  · exact ⟨0, by decide, h0⟩
  · by_cases h1 : t1 = j
    · exact ⟨1, by decide, h1⟩
    · by_cases h2 : t2 = j
      · exact ⟨2, by decide, h2⟩
      · exact ⟨3, by decide, by show t3 = j; omega⟩
theorem inv7 {s0 s1 s2 t0 t1 t2 t3 : Nat} (hs : P3 s0 s1 s2) (ht : P4 t0 t1 t2 t3) {l : Nat} (hl : l < 7) : ∃ l', l' < 7 ∧ lab (e3 s0 s1 s2) (e4 t0 t1 t2 t3) l' = l := by
  by_cases h : l < 3
  · obtain ⟨i, hi, e⟩ := inv3 hs h
    refine ⟨i, by omega, ?_⟩
    unfold lab
    rw [show Nat.blt i 3 = true from Nat.ble_eq_true_of_le hi]; exact e
  · obtain ⟨j, hj, e⟩ := inv4 ht (show l - 3 < 4 by omega)
    refine ⟨j + 3, by omega, ?_⟩
    unfold lab
    have : Nat.blt (j + 3) 3 = false := by rw [blt_eq]; exact decide_eq_false (by omega)
    rw [this, Bool.cond_false]
    show e4 t0 t1 t2 t3 (j + 3 - 3) + 3 = l
    rw [Nat.add_sub_cancel, e]; omega
theorem so_lab {s0 s1 s2 t0 t1 t2 t3 : Nat} (hs : P3 s0 s1 s2) {u v u' v' : Nat → Nat} (hu : ∀ i, i < 3 → u i = u' (e3 s0 s1 s2 i)) (hv : ∀ j, j < 4 → v j = v' (e4 t0 t1 t2 t3 j)) {l : Nat} (hl : l < 7) :
    so u v l = so u' v' (lab (e3 s0 s1 s2) (e4 t0 t1 t2 t3) l) := by
  unfold so lab
  by_cases h : l < 3
  · rw [show Nat.blt l 3 = true from Nat.ble_eq_true_of_le h, Bool.cond_true, Bool.cond_true, show Nat.blt (e3 s0 s1 s2 l) 3 = true from Nat.ble_eq_true_of_le (e3_lt hs l), Bool.cond_true, hu l h]
  · have h1 : Nat.blt l 3 = false := by rw [blt_eq]; exact decide_eq_false h
    have h2 : Nat.blt (Nat.add (e4 t0 t1 t2 t3 (Nat.sub l 3)) 3) 3 = false := by rw [blt_eq]; exact decide_eq_false (by show ¬ _ + 3 < 3; omega)
    rw [h1, Bool.cond_false, Bool.cond_false, h2, Bool.cond_false, hv (l - 3) (by omega)]
    rfl
theorem fits_lab {s0 s1 s2 t0 t1 t2 t3 : Nat} (hs : P3 s0 s1 s2) (ht : P4 t0 t1 t2 t3) {z z' f f' : Nat → Nat} (hz : ∀ l, l < 7 → z' l = z (lab (e3 s0 s1 s2) (e4 t0 t1 t2 t3) l))
    (hf : ∀ l, l < 7 → f' l = f (lab (e3 s0 s1 s2) (e4 t0 t1 t2 t3) l)) (h : Fits z' f') : Fits z f := by
  obtain ⟨a, ha, h1⟩ := h
  refine ⟨lab (e3 s0 s1 s2) (e4 t0 t1 t2 t3) a, lab_lt hs ht a, fun b d hb hd e => ?_⟩
  obtain ⟨b', hb', rfl⟩ := inv7 hs ht hb
  obtain ⟨d', hd', rfl⟩ := inv7 hs ht hd
  have h2 := h1 b' d' hb' hd' (by rw [hz a ha, hz b' hb', hz d' hd']; exact e)
  rw [hf a ha, hf b' hb', hf d' hd'] at h2
  exact h2
/-- the definition does not depend on the names of the vertices -/
theorem normal_re {C : Cf} (hg : Good C) (hd : Dist C) {s0 s1 s2 t0 t1 t2 t3 : Nat} (hs : P3 s0 s1 s2) (ht : P4 t0 t1 t2 t3) (h : NormalC (C.re (e3 s0 s1 s2) (e4 t0 t1 t2 t3)) = true) : NormalC C = true := by
  obtain ⟨-, h2, t, ht3, h3⟩ := (normal_iff _).1 h
  have a : ∀ i j, i < 3 → j < 4 → (C.c (e3 s0 s1 s2 i) (e4 t0 t1 t2 t3 j) + C.c s0 t0) % 3 = (C.c (e3 s0 s1 s2 i) t0 + C.c s0 (e4 t0 t1 t2 t3 j)) % 3 := h2
  -- additivity for all pairs of edges
  have a2 : ∀ i j i' j', i < 3 → j < 4 → i' < 3 → j' < 4 → (C.c i j + C.c i' j') % 3 = (C.c i j' + C.c i' j) % 3 := by
    intro i j i' j' hi hj hi' hj'
    obtain ⟨i1, hi1, rfl⟩ := inv3 hs hi
    obtain ⟨i2, hi2, rfl⟩ := inv3 hs hi'
    obtain ⟨j1, hj1, rfl⟩ := inv4 ht hj
    obtain ⟨j2, hj2, rfl⟩ := inv4 ht hj'
    have b1 := a i1 j1 hi1 hj1
    have b2 := a i2 j2 hi2 hj2
    have b3 := a i1 j2 hi1 hj2
    have b4 := a i2 j1 hi2 hj1
    omega
  have hs0 := hs.1
  have ht0 := ht.1
  refine (normal_iff C).2 ⟨hd, fun i j hi hj => a2 i j 0 0 hi hj (by decide) (by decide), (t + C.c 0 t0 + 3 - C.c 0 0) % 3, Nat.mod_lt _ (by decide), ?_⟩
  have c00 := hg.1 0 0
  have c0t := hg.1 0 t0
  have cst := hg.1 s0 t0
  have eu : ∀ i, i < 3 → gu (C.re (e3 s0 s1 s2) (e4 t0 t1 t2 t3)).c t i = gu C.c ((t + C.c 0 t0 + 3 - C.c 0 0) % 3) (e3 s0 s1 s2 i) := by
    intro i hi
    show (C.c (e3 s0 s1 s2 i) t0 + t) % 3 = (C.c (e3 s0 s1 s2 i) 0 + (t + C.c 0 t0 + 3 - C.c 0 0) % 3) % 3
    have b := a2 (e3 s0 s1 s2 i) 0 0 t0 (e3_lt hs i) (by decide) (by decide) ht0
    omega
  have ev : ∀ j, j < 4 → gv (C.re (e3 s0 s1 s2) (e4 t0 t1 t2 t3)).c t j = gv C.c ((t + C.c 0 t0 + 3 - C.c 0 0) % 3) (e4 t0 t1 t2 t3 j) := by
    intro j hj
    show (C.c s0 (e4 t0 t1 t2 t3 j) + 6 - C.c s0 t0 - t) % 3 = (C.c 0 (e4 t0 t1 t2 t3 j) + 6 - C.c 0 0 - (t + C.c 0 t0 + 3 - C.c 0 0) % 3) % 3
    have b := a2 0 (e4 t0 t1 t2 t3 j) s0 t0 (by decide) (e4_lt ht j) hs0 ht0
    omega
  have ez : ∀ l, l < 7 → zz (C.re (e3 s0 s1 s2) (e4 t0 t1 t2 t3)).x (C.re (e3 s0 s1 s2) (e4 t0 t1 t2 t3)).y l = zz C.x C.y (lab (e3 s0 s1 s2) (e4 t0 t1 t2 t3) l) := fun l _ => zz_re hs C.x C.y l
  rcases h3 with h3 | h3
  · exact Or.inl (fits_lab hs ht ez (fun l hl => so_lab hs eu ev hl) h3)
  · exact Or.inr (fits_lab hs ht ez (fun l hl => by unfold mi; rw [so_lab hs eu ev hl]) h3)

/-! ## The patterns in `D4` -/
/-- a drawing with the pattern `k, I` -/
def cC (k I : Nat) : Cf := ⟨ent (wa k), ent (wb k), fun a b => up I (ed a b)⟩
theorem zz_cC (k I : Nat) : zz (cC k I).x (cC k I).y = can k := rfl
theorem fits_congr {z f f' : Nat → Nat} (h : ∀ l, l < 7 → f l = f' l) (hf : Fits z f) : Fits z f' := by
  obtain ⟨a, ha, h1⟩ := hf
  refine ⟨a, ha, fun b d hb hd e => ?_⟩
  rw [← h a ha, ← h b hb, ← h d hd]; exact h1 b d hb hd e
theorem normal_pat {k I : Nat} (hk : k < 5) {C : Cf} (hC : cpat k I C) (h : NormalC (cC k I) = true) : NormalC C = true := by
  obtain ⟨-, h2, t, ht, h3⟩ := (normal_iff _).1 h
  have hz' : Inj7 (can k) := can_inj hk
  have hz : Inj7 (zz C.x C.y) := hC.1.inj hz'
  have e : ∀ a b, a < 3 → b < 4 → C.c a b = up I (ed a b) := hC.2
  have eu : ∀ i, i < 3 → gu (cC k I).c t i = gu C.c t i := fun i hi => by
    show (up I (ed i 0) + t) % 3 = (C.c i 0 + t) % 3
    rw [e i 0 hi (by decide)]
  have ev : ∀ j, j < 4 → gv (cC k I).c t j = gv C.c t j := fun j hj => by
    show (up I (ed 0 j) + 6 - up I (ed 0 0) - t) % 3 = (C.c 0 j + 6 - C.c 0 0 - t) % 3
    rw [e 0 j (by decide) hj, e 0 0 (by decide) (by decide)]
  have es : ∀ l, l < 7 → so (gu (cC k I).c t) (gv (cC k I).c t) l = so (gu C.c t) (gv C.c t) l := by
    intro l hl
    unfold so
    by_cases h : l < 3
    · rw [show Nat.blt l 3 = true from Nat.ble_eq_true_of_le h, Bool.cond_true, Bool.cond_true, eu l h]
    · have h1 : Nat.blt l 3 = false := by rw [blt_eq]; exact decide_eq_false h
      rw [h1, Bool.cond_false, Bool.cond_false, ev (l - 3) (by omega)]
  refine (normal_iff C).2 ⟨pat_dist hk hC.1, fun i j hi hj => ?_, t, ht, ?_⟩
  · rw [e i j hi hj, e 0 0 (by decide) (by decide), e i 0 hi (by decide), e 0 j (by decide) hj]; exact h2 i j hi hj
  · rcases h3 with h3 | h3
    · exact Or.inl (fits_congr es (fits_same hC.1 hz hz' h3))
    · exact Or.inr (fits_congr (fun l hl => by unfold mi; rw [es l hl]) (fits_same hC.1 hz hz' h3))
/-- all patterns in `D4` are normal, with all names of the pages -/
noncomputable def nor (k : Nat) : Bool :=
  (down 81).all fun pr => (row D4 k pr).all fun z => pairs.all fun L => NormalC (cC k (rpg (ent L 0) (ent L 1) (Nat.add (Nat.mod z 6561) (Nat.mul 6561 pr))))
theorem nor_all : (five.all fun k => nor k) = true := by decide +kernel
theorem inv_names : ∀ p, p < 3 → ∀ q, q < 3 → p ≠ q → ∃ L, L ∈ pairs ∧ ∀ y, y < 3 → rn (ent L 0) (ent L 1) (rn p q y) = y := by decide +kernel
theorem normal_D4 {k I p q : Nat} (hk : k < 5) (hp : p < 3) (hq : q < 3) (hpq : p ≠ q) (hI : rpg p q I / 6561 < 81) (h : hit (row D4 k (Nat.div (rpg p q I) 6561)) (Nat.mod (rpg p q I) 6561) = true)
    {C : Cf} (hC : cpat k I C) : NormalC C = true := by
  obtain ⟨z, hz, e1⟩ := hit_spec h
  obtain ⟨L, hL, hi⟩ := inv_names p hp q hq hpq
  have h1 := List.all_eq_true.1 (List.all_eq_true.1 (List.all_eq_true.1 (List.all_eq_true.1 nor_all k (mem_five hk)) (rpg p q I / 6561) (mem_down_of hI)) z hz) L hL
  have h2 : Nat.add (Nat.mod z 6561) (Nat.mul 6561 (rpg p q I / 6561)) = rpg p q I := by
    show z % 6561 + 6561 * (rpg p q I / 6561) = rpg p q I
    rw [show z % 6561 = rpg p q I % 6561 from e1]; exact Nat.mod_add_div _ 6561
  rw [h2] at h1
  refine normal_pat hk ⟨hC.1, fun a b ha hb => ?_⟩ h1
  obtain ⟨e, -, -⟩ := ed_spec ha hb
  have u1 : up (rpg (ent L 0) (ent L 1) (rpg p q I)) (ed a b) = rn (ent L 0) (ent L 1) (up (rpg p q I) (ed a b)) :=
    up_pk12 (fun e => rn (ent L 0) (ent L 1) (up (rpg p q I) e)) (fun e => rn_lt _ _ _) e
  have u2 : up (rpg p q I) (ed a b) = rn p q (up I (ed a b)) := up_pk12 (fun e => rn p q (up I e)) (fun e => rn_lt _ _ _) e
  show C.c a b = up (rpg (ent L 0) (ent L 1) (rpg p q I)) (ed a b)
  rw [u1, u2, hi _ (up_lt _ _)]
  exact hC.2 a b ha hb

/-! ## The main statement -/
theorem rare_abnormal : Rare fun C => Dist C ∧ NormalC C = false := by
  refine rare_all (fun C s0 s1 s2 t0 t1 t2 t3 hs ht hg hd h => ?_) ?_
  · cases e : NormalC (C.re (e3 s0 s1 s2) (e4 t0 t1 t2 t3))
    · rfl
    · rw [normal_re hg hd hs ht e] at h; exact h
  · rintro k I hk - ⟨C, _, hC, hn⟩
    obtain ⟨p, q, hp, hq, hpq, hI⟩ := exists_names I
    refine rare_names hp hq hpq ?_
    rcases known_cases (k := k) hI with h | h | h
    · exact rare2 hk h
    · exact rare_pos.mono fun C' _ hC' => ⟨pat_dist hk hC'.1, by rw [Hv_pat hk hC']; exact val_D3 hk (nrmI_lt hI) h⟩
    · rw [normal_D4 hk hp hq hpq (nrmI_lt hI) h hC] at hn; exact Bool.noConfusion hn
theorem rare_not_normal : Rare fun C => NormalC C = false := by
  refine (rare_abnormal.or rare_equal).mono fun C _ h => ?_
  by_cases hd : Dist C
  · exact Or.inl ⟨hd, h⟩
  · exact Or.inr hd

theorem sel3_eq {α : Type} (a b c : α) (s : Fin 3) : sel3 a b c s = e3 a b c s.val := by
  match s with
  | 0 => rfl
  | 1 => rfl
  | 2 => rfl
theorem sel4_eq {α : Type} (a b c d : α) (s : Fin 4) : sel4 a b c d s = e4 a b c d s.val := by
  match s with
  | 0 => rfl
  | 1 => rfl
  | 2 => rfl
  | 3 => rfl
theorem abnormal_eq {m n : Nat} (D : BookDrawing m n 3) : (abnormal D : Int) = cnt D fun C => NormalC C = false := by
  have h : ∀ i0 i1 i2 j0 j1 j2 j3, (((if normalAt D (sel3 i0 i1 i2) (sel4 j0 j1 j2 j3) then 0 else 1 : Nat)) : Int) = ind (NormalC (pull D (e3 i0 i1 i2) (e4 j0 j1 j2 j3)) = false) := by
    intro i0 i1 i2 j0 j1 j2 j3
    have e : normalAt D (sel3 i0 i1 i2) (sel4 j0 j1 j2 j3) = NormalC (pull D (e3 i0 i1 i2) (e4 j0 j1 j2 j3)) := by
      unfold normalAt NormalC pull
      simp only [sel3_eq, sel4_eq]
    rw [e]
    cases NormalC (pull D (e3 i0 i1 i2) (e4 j0 j1 j2 j3))
    · rw [ind_true rfl]; rfl
    · rw [ind_false (fun k => Bool.noConfusion k)]; rfl
  unfold abnormal cnt SS S4 S3
  simp only [sumFin, sum_eq_lsum, h]

/-- If a drawing of `K_{m,n}` has at most as many crossings as the construction and `m`, `n` are large, then almost all parts `K_{3,4}` are normal. -/
theorem almost_all_normal (K : Nat) : ∃ N : Nat, ∀ m n : Nat, N ≤ m → N ≤ n → ∀ D : BookDrawing m n 3,
    crossings D ≤ (m - 1) * (m - 2) / 6 * ((n - 1) * (n - 2) / 6) → K * abnormal D ≤ m ^ 3 * n ^ 4 := by
  obtain ⟨N, hN⟩ := rare_not_normal K
  refine ⟨N, fun m n hm hn D hD => ?_⟩
  have h := hN m n hm hn D hD
  rw [← abnormal_eq] at h
  have e : tot m n = ((m ^ 3 * n ^ 4 : Nat) : Int) := by
    unfold tot
    rw [Int.natCast_mul, Int.natCast_pow, Int.natCast_pow]; grind
  rw [e] at h
  exact_mod_cast h
end BookCrossing.Stable
