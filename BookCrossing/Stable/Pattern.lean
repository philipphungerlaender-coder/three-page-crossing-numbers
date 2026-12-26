import BookCrossing.Stable.Twin
/-!
# Patterns

A pattern consists of the positions `Q u` of seven vertices, of which only the cyclic order matters, and of the pages `F a b` of the edges between them.
-/
namespace BookCrossing.Stable
open BookCrossing BookCrossing.Num BookCrossing.Flag

/-- position of the vertex with the number `u`: the numbers 0, 1, 2 belong to the first part and 3, …, 6 to the second part -/
def zz (x y : Nat → Nat) (u : Nat) : Nat := bif Nat.blt u 3 then x u else y (u - 3)
/-- the same cyclic order of seven vertices -/
def Same (z q : Nat → Nat) : Prop := ∀ u v w, u < 7 → v < 7 → w < 7 → cyc (z u) (z v) (z w) = cyc (q u) (q v) (q w)
def Pat (Q : Nat → Nat) (F : Nat → Nat → Nat) (C : Cf) : Prop := Same (zz C.x C.y) Q ∧ ∀ a b, a < 3 → b < 4 → C.c a b = F a b
/-- different positions -/
def Inj7 (q : Nat → Nat) : Prop := ∀ u v, u < 7 → v < 7 → u ≠ v → q u ≠ q v

theorem cyc_or {x y z : Nat} (h1 : x ≠ y) (h2 : y ≠ z) (h3 : x ≠ z) : cyc x y z = true ∨ cyc y x z = true := by
  rw [cyc_iff, cyc_iff]; omega
theorem cyc_eq {x y z x' y' z' : Nat} (h : cyc x y z = cyc x' y' z') : (x < y ∧ y < z ∨ y < z ∧ z < x ∨ z < x ∧ x < y) ↔ (x' < y' ∧ y' < z' ∨ y' < z' ∧ z' < x' ∨ z' < x' ∧ x' < y') := by
  rw [← cyc_iff, ← cyc_iff, h]
theorem cyc_of {x y z x' y' z' : Nat} (h : (x < y ∧ y < z ∨ y < z ∧ z < x ∨ z < x ∧ x < y) ↔ (x' < y' ∧ y' < z' ∨ y' < z' ∧ z' < x' ∨ z' < x' ∧ x' < y')) : cyc x y z = cyc x' y' z' := by
  rw [Bool.eq_iff_iff, cyc_iff, cyc_iff]; exact h
/-- a number below 3 that is different from `u` and `v` -/
theorem third (u v : Nat) : ∃ w, w < 3 ∧ w ≠ u ∧ w ≠ v := by
  by_cases h0 : 0 ≠ u ∧ 0 ≠ v
  · exact ⟨0, by omega, h0⟩
  · by_cases h1 : 1 ≠ u ∧ 1 ≠ v
    · exact ⟨1, by omega, h1⟩
    · exact ⟨2, by omega, by omega, by omega⟩
theorem Same.inj {z q : Nat → Nat} (h : Same z q) (hq : Inj7 q) : Inj7 z := by
  intro u v hu hv huv e
  obtain ⟨w, hw, h1, h2⟩ := third u v
  have a1 := cyc_eq (h u v w hu hv (by omega))
  have a2 := cyc_eq (h v u w hv hu (by omega))
  have b1 := hq u v hu hv huv
  have b2 := hq u w hu (by omega) h1.symm
  have b3 := hq v w hv (by omega) h2.symm
  omega

/-! ## Two copies of a vertex -/
/-- the vertex `β` is replaced by the vertex `α` -/
def rt (α β u : Nat) : Nat := if u = β then α else u
/-- the vertex `β` lies directly behind the vertex `α` -/
def tw (α β : Nat) (q : Nat → Nat) (u : Nat) : Nat := if u = β then 2 * q α + 1 else 2 * q u

theorem tw_same {z q : Nat → Nat} {α β : Nat} (hα : α < 7) (hq : Inj7 q)
    (h1 : ∀ u v w, u < 7 → v < 7 → w < 7 → u ≠ β → v ≠ β → w ≠ β → cyc (z u) (z v) (z w) = cyc (q u) (q v) (q w))
    (h2 : ∀ u v w, u < 7 → v < 7 → w < 7 → u ≠ α → v ≠ α → w ≠ α → cyc (z u) (z v) (z w) = cyc (q (rt α β u)) (q (rt α β v)) (q (rt α β w)))
    (h3 : ∀ w, w < 7 → w ≠ α → w ≠ β → cyc (z α) (z β) (z w) = true) (hab : α ≠ β) : Same z (tw α β q) := by
  have r1 : rt α β β = α := ite_eq_left rfl
  have r2 : ∀ u, u ≠ β → rt α β u = u := fun u h => ite_eq_right h
  have t1 : tw α β q β = 2 * q α + 1 := ite_eq_left rfl
  have t2 : ∀ u, u ≠ β → tw α β q u = 2 * q u := fun u h => ite_eq_right h
  intro u v w hu hv hw
  apply cyc_of
  by_cases eu : u = β <;> by_cases ev : v = β <;> by_cases ew : w = β
  · subst eu; subst ev; subst ew; omega
  · subst eu; subst ev; rw [t1, t2 w ew]; omega
  · subst eu; subst ew; rw [t1, t2 v ev]; omega
  · subst eu
    rw [t1, t2 v ev, t2 w ew]
    by_cases av : v = α <;> by_cases aw : w = α
    · subst av; subst aw; omega
    · subst av
      have k := (cyc_iff _ _ _).1 (h3 w hw aw ew)
      have k1 := hq v w hv hw (fun e => aw e.symm)
      omega
    · subst aw
      have k := (cyc_iff _ _ _).1 (h3 v hv av ev)
      have k1 := hq v w hv hw av
      omega
    · have k := cyc_eq (h2 u v w hu hv hw (fun e => hab e.symm) av aw)
      rw [r1, r2 v ev, r2 w ew] at k
      have k1 := hq v α hv hα av
      have k2 := hq w α hw hα aw
      omega
  · subst ev; subst ew; rw [t1, t2 u eu]; omega
  · subst ev
    rw [t1, t2 u eu, t2 w ew]
    by_cases au : u = α <;> by_cases aw : w = α
    · subst au; subst aw; omega
    · subst au
      have k := (cyc_iff _ _ _).1 (h3 w hw aw ew)
      have k1 := hq u w hu hw (fun e => aw e.symm)
      omega
    · subst aw
      have k := (cyc_iff _ _ _).1 (h3 u hu au eu)
      have k1 := hq u w hu hw au
      omega
    · have k := cyc_eq (h2 u v w hu hv hw au (fun e => hab e.symm) aw)
      rw [r1, r2 u eu, r2 w ew] at k
      have k1 := hq u α hu hα au
      have k2 := hq w α hw hα aw
      omega
  · subst ew
    rw [t1, t2 u eu, t2 v ev]
    by_cases au : u = α <;> by_cases av : v = α
    · subst au; subst av; omega
    · subst au
      have k := (cyc_iff _ _ _).1 (h3 v hv av ev)
      have k1 := hq u v hu hv (fun e => av e.symm)
      omega
    · subst av
      have k := (cyc_iff _ _ _).1 (h3 u hu au eu)
      have k1 := hq u v hu hv au
      omega
    · have k := cyc_eq (h2 u v w hu hv hw au av (fun e => hab e.symm))
      rw [r1, r2 u eu, r2 v ev] at k
      have k1 := hq u α hu hα au
      have k2 := hq v α hv hα av
      omega
  · have k := cyc_eq (h1 u v w hu hv hw eu ev ew)
    rw [t2 u eu, t2 v ev, t2 w ew]
    omega

/-- the vertices `α` and `β` exchanged -/
def sw (α β u : Nat) : Nat := if u = α then β else if u = β then α else u
/-- Two vertices with the same position with respect to all others lie behind each other in one of the two orders. -/
theorem tw_dich {z q : Nat → Nat} {α β : Nat} (hα : α < 7) (hβ : β < 7) (hab : α ≠ β) (hq : Inj7 q) (hz : z α ≠ z β)
    (h1 : ∀ u v w, u < 7 → v < 7 → w < 7 → u ≠ β → v ≠ β → w ≠ β → cyc (z u) (z v) (z w) = cyc (q u) (q v) (q w))
    (h2 : ∀ u v w, u < 7 → v < 7 → w < 7 → u ≠ α → v ≠ α → w ≠ α → cyc (z u) (z v) (z w) = cyc (q (rt α β u)) (q (rt α β v)) (q (rt α β w))) :
    Same z (tw α β q) ∨ Same (fun u => z (sw α β u)) (tw α β q) := by
  have r1 : rt α β β = α := ite_eq_left rfl
  have r2 : ∀ u, u ≠ β → rt α β u = u := fun u h => ite_eq_right h
  have s1 : sw α β α = β := ite_eq_left rfl
  have s2 : sw α β β = α := by unfold sw; rw [ite_eq_right (fun e => hab e.symm)]; exact ite_eq_left rfl
  have s3 : ∀ u, u ≠ α → u ≠ β → sw α β u = u := fun u h h' => by unfold sw; rw [ite_eq_right h]; exact ite_eq_right h'
  -- two of the other vertices
  have key : ∀ w w', w < 7 → w' < 7 → w ≠ α → w ≠ β → w' ≠ α → w' ≠ β → w ≠ w' → cyc (z α) (z β) (z w) = true → cyc (z α) (z β) (z w') = true := by
    intro w w' hw hw' a1 a2 a3 a4 hne h
    have q1 := hq α w hα hw (fun e => a1 e.symm)
    have q2 := hq α w' hα hw' (fun e => a3 e.symm)
    have q3 := hq w w' hw hw' hne
    rcases cyc_or q1 q3 q2 with c | c
    · have k1 := (cyc_iff _ _ _).1 ((h1 α w w' hα hw hw' hab a2 a4).trans c)
      have k2 := h2 β w w' hβ hw hw' (fun e => hab e.symm) a1 a3
      rw [r1, r2 w a2, r2 w' a4, c, cyc_iff] at k2
      rw [cyc_iff] at h ⊢
      omega
    · have k1 := (cyc_iff _ _ _).1 ((h1 w α w' hw hα hw' a2 hab a4).trans c)
      have k2 := h2 w β w' hw hβ hw' a1 (fun e => hab e.symm) a3
      rw [r1, r2 w a2, r2 w' a4, c, cyc_iff] at k2
      rw [cyc_iff] at h ⊢
      omega
  obtain ⟨w0, hw0, a1, a2⟩ := third α β
  have hw0' : w0 < 7 := by omega
  by_cases h : cyc (z α) (z β) (z w0) = true
  · refine Or.inl (tw_same hα hq h1 h2 (fun w hw b1 b2 => ?_) hab)
    by_cases e : w0 = w
    · rw [← e]; exact h
    · exact key w0 w hw0' hw a1 a2 b1 b2 e h
  · refine Or.inr (tw_same hα hq ?_ ?_ ?_ hab)
    · intro u v w hu hv hw b1 b2 b3
      have c : ∀ u, u < 7 → u ≠ β → sw α β u < 7 ∧ sw α β u ≠ α ∧ rt α β (sw α β u) = u := by
        intro u hu hb
        by_cases e : u = α
        · rw [e, s1]; exact ⟨hβ, fun e => hab e.symm, r1⟩
        · rw [s3 u e hb]; exact ⟨hu, e, r2 u hb⟩
      have k := h2 _ _ _ (c u hu b1).1 (c v hv b2).1 (c w hw b3).1 (c u hu b1).2.1 (c v hv b2).2.1 (c w hw b3).2.1
      rw [(c u hu b1).2.2, (c v hv b2).2.2, (c w hw b3).2.2] at k
      exact k
    · intro u v w hu hv hw b1 b2 b3
      have c : ∀ u, u < 7 → u ≠ α → sw α β u < 7 ∧ sw α β u ≠ β ∧ rt α β u = sw α β u := by
        intro u hu ha
        by_cases e : u = β
        · rw [e, s2]; exact ⟨hα, hab, r1⟩
        · rw [s3 u ha e]; exact ⟨hu, e, r2 u e⟩
      have k := h1 _ _ _ (c u hu b1).1 (c v hv b2).1 (c w hw b3).1 (c u hu b1).2.1 (c v hv b2).2.1 (c w hw b3).2.1
      rw [(c u hu b1).2.2, (c v hv b2).2.2, (c w hw b3).2.2]
      exact k
    · intro w hw b1 b2
      show cyc (z (sw α β α)) (z (sw α β β)) (z (sw α β w)) = true
      rw [s1, s2, s3 w b1 b2]
      have hf : ¬ cyc (z α) (z β) (z w) = true := by
        intro ht
        by_cases e : w = w0
        · rw [e] at ht; exact h ht
        · exact h (key w w0 hw hw0' b1 b2 a1 a2 e ht)
      -- the vertex `w` has a position different from the two others
      obtain ⟨w', hw', d1, d2⟩ := third α β
      have m1 : z α ≠ z w := by
        obtain ⟨t, ht, g1, g2⟩ : ∃ t, t < 7 ∧ (t ≠ α ∧ t ≠ w) ∧ t ≠ β := by
          by_cases i0 : (0 ≠ α ∧ 0 ≠ w) ∧ 0 ≠ β
          · exact ⟨0, by omega, i0⟩
          · by_cases i1 : (1 ≠ α ∧ 1 ≠ w) ∧ 1 ≠ β
            · exact ⟨1, by omega, i1⟩
            · by_cases i2 : (2 ≠ α ∧ 2 ≠ w) ∧ 2 ≠ β
              · exact ⟨2, by omega, i2⟩
              · exact ⟨3, by omega, by omega, by omega⟩
        have k1 := cyc_eq (h1 α w t hα hw ht hab b2 g2)
        have k2 := cyc_eq (h1 w α t hw hα ht b2 hab g2)
        have q1 := hq α w hα hw (fun e => b1 e.symm)
        have q2 := hq α t hα ht (fun e => g1.1 e.symm)
        have q3 := hq w t hw ht (fun e => g1.2 e.symm)
        omega
      have m2 : z β ≠ z w := by
        obtain ⟨t, ht, g1, g2⟩ : ∃ t, t < 7 ∧ (t ≠ α ∧ t ≠ w) ∧ t ≠ β := by
          by_cases i0 : (0 ≠ α ∧ 0 ≠ w) ∧ 0 ≠ β
          · exact ⟨0, by omega, i0⟩
          · by_cases i1 : (1 ≠ α ∧ 1 ≠ w) ∧ 1 ≠ β
            · exact ⟨1, by omega, i1⟩
            · by_cases i2 : (2 ≠ α ∧ 2 ≠ w) ∧ 2 ≠ β
              · exact ⟨2, by omega, i2⟩
              · exact ⟨3, by omega, by omega, by omega⟩
        have k1 := cyc_eq (h2 β w t hβ hw ht (fun e => hab e.symm) b1 g1.1)
        have k2 := cyc_eq (h2 w β t hw hβ ht b1 (fun e => hab e.symm) g1.1)
        rw [r1, r2 w b2, r2 t g2] at k1 k2
        have q1 := hq α w hα hw (fun e => b1 e.symm)
        have q2 := hq α t hα ht (fun e => g1.1 e.symm)
        have q3 := hq w t hw ht (fun e => g1.2 e.symm)
        omega
      rw [cyc_iff] at hf ⊢
      omega

theorem Same.congr {z z' q : Nat → Nat} (h : Same z q) (e : ∀ u, u < 7 → z' u = z u) : Same z' q := by
  intro u v w hu hv hw
  rw [e u hu, e v hv, e w hw]; exact h u v w hu hv hw
theorem lt7 {u : Nat} (h : u < 7) : u = 0 ∨ u = 1 ∨ u = 2 ∨ u = 3 ∨ u = 4 ∨ u = 5 ∨ u = 6 := by omega

/-- If the pattern with two copies of the vertex 1 instead of the vertices 1 and 2 of the first part is rare, then the pattern itself is rare. -/
theorem Rare.patA {Q : Nat → Nat} {F : Nat → Nat → Nat} (hQ : Inj7 Q) (h : Rare (Pat (tw 1 2 Q) fun a b => F (rt 1 2 a) b)) : Rare (Pat Q F) := by
  refine h.twinA fun m n D i0 u w u' w' j huu hP hP' => ?_
  have e1 : ∀ l, l < 7 → l ≠ 2 → zz (pull D (e3 i0 u u') j).x (pull D (e3 i0 u u') j).y l = zz (pull D (e3 i0 u w) j).x (pull D (e3 i0 u w) j).y l := by
    intro l hl h2
    rcases lt7 hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | rfl | exact absurd rfl h2
  have e2 : ∀ l, l < 7 → l ≠ 1 → zz (pull D (e3 i0 u u') j).x (pull D (e3 i0 u u') j).y l = zz (pull D (e3 i0 u' w') j).x (pull D (e3 i0 u' w') j).y (rt 1 2 l) := by
    intro l hl h2
    rcases lt7 hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | rfl | exact absurd rfl h2
  have r7 : ∀ l, l < 7 → rt 1 2 l < 7 := by intro l hl; unfold rt; split <;> omega
  have hz : zz (pull D (e3 i0 u u') j).x (pull D (e3 i0 u u') j).y 1 ≠ zz (pull D (e3 i0 u u') j).x (pull D (e3 i0 u u') j).y 2 := fun e => huu (D.a_inj _ _ e)
  have three : ∀ a, a < 3 → a = 0 ∨ a = 1 ∨ a = 2 := fun a h => by omega
  rcases tw_dich (by decide) (by decide) (by decide) hQ hz
    (fun a b d ha hb hd h1 h2 h3 => by rw [e1 a ha h1, e1 b hb h2, e1 d hd h3]; exact hP.1 a b d ha hb hd)
    (fun a b d ha hb hd h1 h2 h3 => by rw [e2 a ha h1, e2 b hb h2, e2 d hd h3]; exact hP'.1 _ _ _ (r7 a ha) (r7 b hb) (r7 d hd)) with k | k
  · refine Or.inl ⟨k, fun a b ha hb => ?_⟩
    rcases three a ha with rfl | rfl | rfl
    · exact hP.2 0 b (by decide) hb
    · exact hP.2 1 b (by decide) hb
    · exact hP'.2 1 b (by decide) hb
  · refine Or.inr ⟨k.congr fun l hl => ?_, fun a b ha hb => ?_⟩
    · rcases lt7 hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    · rcases three a ha with rfl | rfl | rfl
      · exact hP.2 0 b (by decide) hb
      · exact hP'.2 1 b (by decide) hb
      · exact hP.2 1 b (by decide) hb
/-- the same for the vertices 2 and 3 of the second part -/
theorem Rare.patB {Q : Nat → Nat} {F : Nat → Nat → Nat} (hQ : Inj7 Q) (h : Rare (Pat (tw 5 6 Q) fun a b => F a (rt 2 3 b))) : Rare (Pat Q F) := by
  refine h.twinB fun m n D i j0 j1 u w u' w' huu hP hP' => ?_
  have e1 : ∀ l, l < 7 → l ≠ 6 → zz (pull D i (e4 j0 j1 u u')).x (pull D i (e4 j0 j1 u u')).y l = zz (pull D i (e4 j0 j1 u w)).x (pull D i (e4 j0 j1 u w)).y l := by
    intro l hl h2
    rcases lt7 hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | rfl | exact absurd rfl h2
  have e2 : ∀ l, l < 7 → l ≠ 5 → zz (pull D i (e4 j0 j1 u u')).x (pull D i (e4 j0 j1 u u')).y l = zz (pull D i (e4 j0 j1 u' w')).x (pull D i (e4 j0 j1 u' w')).y (rt 5 6 l) := by
    intro l hl h2
    rcases lt7 hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | rfl | exact absurd rfl h2
  have r7 : ∀ l, l < 7 → rt 5 6 l < 7 := by intro l hl; unfold rt; split <;> omega
  have hz : zz (pull D i (e4 j0 j1 u u')).x (pull D i (e4 j0 j1 u u')).y 5 ≠ zz (pull D i (e4 j0 j1 u u')).x (pull D i (e4 j0 j1 u u')).y 6 := fun e => huu (D.b_inj _ _ e)
  have fours : ∀ b, b < 4 → b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3 := fun b h => by omega
  rcases tw_dich (by decide) (by decide) (by decide) hQ hz
    (fun a b d ha hb hd h1 h2 h3 => by rw [e1 a ha h1, e1 b hb h2, e1 d hd h3]; exact hP.1 a b d ha hb hd)
    (fun a b d ha hb hd h1 h2 h3 => by rw [e2 a ha h1, e2 b hb h2, e2 d hd h3]; exact hP'.1 _ _ _ (r7 a ha) (r7 b hb) (r7 d hd)) with k | k
  · refine Or.inl ⟨k, fun a b ha hb => ?_⟩
    rcases fours b hb with rfl | rfl | rfl | rfl
    · exact hP.2 a 0 ha (by decide)
    · exact hP.2 a 1 ha (by decide)
    · exact hP.2 a 2 ha (by decide)
    · exact hP'.2 a 2 ha (by decide)
  · refine Or.inr ⟨k.congr fun l hl => ?_, fun a b ha hb => ?_⟩
    · rcases lt7 hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    · rcases fours b hb with rfl | rfl | rfl | rfl
      · exact hP.2 a 0 ha (by decide)
      · exact hP.2 a 1 ha (by decide)
      · exact hP'.2 a 2 ha (by decide)
      · exact hP.2 a 2 ha (by decide)
end BookCrossing.Stable
