import BookCrossing.Near.Cyc
import BookCrossing.Stable.Almost
/-!
# What a normal drawing of `K_{3,4}` says about the order of its vertices
-/
namespace BookCrossing.Struct
open BookCrossing BookCrossing.Num BookCrossing.Flag BookCrossing.Stable

/-- order and slots for three vertices, seen from a fourth point `A`; `t1, t2, t3` are the slots counted from the slot of `A` -/
theorem cyc_of_before {A x y z t1 t2 t3 : Nat} (hxy : x ≠ y) (hyz : y ≠ z) (hxz : x ≠ z) (h12 : t1 ≠ t2) (h23 : t2 ≠ t3) (h13 : t1 ≠ t3)
    (h1 : before A x y = true → t1 ≤ t2) (h2 : before A y x = true → t2 ≤ t1) (h3 : before A y z = true → t2 ≤ t3) (h4 : before A z y = true → t3 ≤ t2)
    (h5 : before A x z = true → t1 ≤ t3) (h6 : before A z x = true → t3 ≤ t1) : Cyc x y z ↔ Cyc t1 t2 t3 := by
  let Z := A + x + y + z + 1
  have hA : A < Z := by show A < A + x + y + z + 1; omega
  have hx : x < Z := by show x < A + x + y + z + 1; omega
  have hy : y < Z := by show y < A + x + y + z + 1; omega
  have hz : z < Z := by show z < A + x + y + z + 1; omega
  have e : ∀ {p q}, p < Z → q < Z → turn Z A p < turn Z A q → before A p q = true := by
    intro p q hp hq h
    rw [before_iff]
    unfold turn at h
    split at h <;> split at h <;> omega
  have i : ∀ {p q}, p < Z → q < Z → p ≠ q → turn Z A p ≠ turn Z A q := fun hp hq h k => h (turn_inj hA hp hq k)
  rw [← turn_cyc hA hx hy hz]
  have a1 := fun h => h1 (e hx hy h)
  have a2 := fun h => h2 (e hy hx h)
  have a3 := fun h => h3 (e hy hz h)
  have a4 := fun h => h4 (e hz hy h)
  have a5 := fun h => h5 (e hx hz h)
  have a6 := fun h => h6 (e hz hx h)
  have b1 := i hx hy hxy
  have b2 := i hy hz hyz
  have b3 := i hx hz hxz
  generalize turn Z A x = X at *
  generalize turn Z A y = Y at *
  generalize turn Z A z = W at *
  have c1 : X < Y ↔ t1 < t2 := by omega
  have c2 : Y < W ↔ t2 < t3 := by omega
  have c3 : X < W ↔ t1 < t3 := by omega
  unfold Cyc
  omega
/-- In a normal drawing, three vertices in different slots have the same cyclic order as their slots. -/
theorem fits_cyc {z f : Nat → Nat} (h : Fits z f) (hz : Inj7 z) (hf : ∀ l, l < 7 → f l < 6) {b d e : Nat} (hb : b < 7) (hd : d < 7) (he : e < 7) (h1 : f b ≠ f d) (h2 : f d ≠ f e) (h3 : f b ≠ f e) :
    Cyc (z b) (z d) (z e) ↔ Cyc (f b) (f d) (f e) := by
  obtain ⟨a, ha, h⟩ := h
  have fa := hf a ha
  have fb := hf b hb
  have fd := hf d hd
  have fe := hf e he
  rw [← slot_cyc (f a) fa (f b) fb (f d) fd (f e) fe]
  exact cyc_of_before (A := z a) (hz b d hb hd fun k => h1 (k ▸ rfl)) (hz d e hd he fun k => h2 (k ▸ rfl)) (hz b e hb he fun k => h3 (k ▸ rfl))
    (by omega) (by omega) (by omega) (h b d hb hd) (h d b hd hb) (h d e hd he) (h e d he hd) (h b e hb he) (h e b he hb)

/-- the slots of the seven vertices for the groups `i`, `j` and `q` (for the last vertex) -/
def sl (q l : Nat) : Nat := if l < 3 then 2 * l + 1 else if l < 6 then 2 * (l - 3) else 2 * q
/-- the facts that follow for a tuple in standard position; `q` is the group of the last vertex -/
structure Std (C : Cf) (q : Nat) : Prop where
  hq : q < 3
  page : ∀ i j, i < 3 → j < 3 → C.c i j = (i + j) % 3
  page3 : ∀ i, i < 3 → C.c i 3 = (i + q) % 3
  cyc : ∀ b d e, b < 7 → d < 7 → e < 7 → sl q b ≠ sl q d → sl q d ≠ sl q e → sl q b ≠ sl q e → (Cyc (zz C.x C.y b) (zz C.x C.y d) (zz C.x C.y e) ↔ Cyc (sl q b) (sl q d) (sl q e))

theorem inj_of {C : Cf} (hg : Good C) (hd : Dist C) : Inj7 (zz C.x C.y) := by
  obtain ⟨⟨a1, a2, a3⟩, ⟨b1, b2, b3⟩, b4, b5, b6⟩ := hd
  have a1 : C.x 0 ≠ C.x 1 := a1
  have a2 : C.x 0 ≠ C.x 2 := a2
  have a3 : C.x 1 ≠ C.x 2 := a3
  have b1 : C.y 0 ≠ C.y 1 := b1
  have b2 : C.y 0 ≠ C.y 2 := b2
  have b3 : C.y 1 ≠ C.y 2 := b3
  have b4 : C.y 0 ≠ C.y 3 := b4
  have b5 : C.y 1 ≠ C.y 3 := b5
  have b6 : C.y 2 ≠ C.y 3 := b6
  have key : ∀ u v, u < 7 → v < 7 → u < v → zz C.x C.y u ≠ zz C.x C.y v := by
    intro u v hu hv huv
    have h2 := hg.2
    have hu' : u = 0 ∨ u = 1 ∨ u = 2 ∨ u = 3 ∨ u = 4 ∨ u = 5 := by omega
    have hv' : v = 1 ∨ v = 2 ∨ v = 3 ∨ v = 4 ∨ v = 5 ∨ v = 6 := by omega
    rcases hu' with rfl | rfl | rfl | rfl | rfl | rfl <;> rcases hv' with rfl | rfl | rfl | rfl | rfl | rfl <;> first | (exfalso; omega) | assumption | exact h2 _ _
  intro u v hu hv huv
  rcases Nat.lt_or_gt_of_ne huv with h | h
  · exact key u v hu hv h
  · exact (key v u hv hu h).symm
theorem so_lt {u v : Nat → Nat} (hu : ∀ i, u i < 3) (hv : ∀ i, v i < 3) (l : Nat) : so u v l < 6 := by
  unfold so
  have h1 := hu l
  have h2 := hv (l - 3)
  cases Nat.blt l 3
  · show 2 * v (l - 3) < 6; omega
  · show 2 * u l + 1 < 6; omega
theorem mi_lt (f : Nat → Nat) (l : Nat) : mi f l < 6 := Nat.mod_lt _ (by decide)
theorem gu_lt (c : Nat → Nat → Nat) (t i : Nat) : gu c t i < 3 := Nat.mod_lt _ (by decide)
theorem gv_lt (c : Nat → Nat → Nat) (t i : Nat) : gv c t i < 3 := Nat.mod_lt _ (by decide)
/-- the slots if the pages at the first vertex of each part are known -/
theorem so_val {c : Nat → Nat → Nat} (h0 : ∀ i, i < 3 → c i 0 = i) (t : Nat) (ht : t < 3) :
    so (gu c t) (gv c t) 0 = 2 * ((0 + t) % 3) + 1 ∧ so (gu c t) (gv c t) 1 = 2 * ((1 + t) % 3) + 1 ∧ so (gu c t) (gv c t) 2 = 2 * ((2 + t) % 3) + 1 ∧
    so (gu c t) (gv c t) 3 = 2 * ((3 - t) % 3) ∧ so (gu c t) (gv c t) 4 = 2 * ((c 0 1 + 6 - t) % 3) ∧ so (gu c t) (gv c t) 5 = 2 * ((c 0 2 + 6 - t) % 3) ∧
    so (gu c t) (gv c t) 6 = 2 * ((c 0 3 + 6 - t) % 3) := by
  have e0 := h0 0 (by decide)
  have e1 := h0 1 (by decide)
  have e2 := h0 2 (by decide)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · show 2 * ((c 0 0 + t) % 3) + 1 = _; rw [e0]
  · show 2 * ((c 1 0 + t) % 3) + 1 = _; rw [e1]
  · show 2 * ((c 2 0 + t) % 3) + 1 = _; rw [e2]
  · show 2 * ((c 0 0 + 6 - c 0 0 - t) % 3) = _; rw [e0]; omega
  · show 2 * ((c 0 1 + 6 - c 0 0 - t) % 3) = _; rw [e0]; omega
  · show 2 * ((c 0 2 + 6 - c 0 0 - t) % 3) = _; rw [e0]; omega
  · show 2 * ((c 0 3 + 6 - c 0 0 - t) % 3) = _; rw [e0]; omega
theorem lt7' {l : Nat} (h : l < 7) : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 ∨ l = 4 ∨ l = 5 ∨ l = 6 := by omega
/-- the last step: everything follows from `t = 0` in the direct case -/
theorem std_of_fits {C : Cf} (hg : Good C) (hd : Dist C) (hadd : ∀ i j, i < 3 → j < 4 → (C.c i j + C.c 0 0) % 3 = (C.c i 0 + C.c 0 j) % 3) (h0 : ∀ i, i < 3 → C.c i 0 = i)
    (h1 : C.c 0 1 = 1) (h2 : C.c 0 2 = 2) (hf : Fits (zz C.x C.y) (so (gu C.c 0) (gv C.c 0))) : Std C (C.c 0 3) := by
  have e0 := h0 0 (by decide)
  have hq := hg.1 0 3
  obtain ⟨s0, s1, s2, s3, s4, s5, s6⟩ := so_val h0 0 (by decide)
  rw [h1] at s4
  rw [h2] at s5
  have es : ∀ l, l < 7 → so (gu C.c 0) (gv C.c 0) l = sl (C.c 0 3) l := by
    intro l hl
    rcases lt7' hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [s0]; rfl
    · rw [s1]; rfl
    · rw [s2]; rfl
    · rw [s3]; rfl
    · rw [s4]; rfl
    · rw [s5]; rfl
    · rw [s6]; show _ = 2 * C.c 0 3; omega
  refine ⟨hq, fun i j hi hj => ?_, fun i hi => ?_, fun b d e hb hd' he n1 n2 n3 => ?_⟩
  · have a := hadd i j hi (by omega)
    have b := hg.1 i j
    rw [e0, h0 i hi] at a
    have hj' : j = 0 ∨ j = 1 ∨ j = 2 := by omega
    rcases hj' with rfl | rfl | rfl
    · rw [h0 i hi]; omega
    · rw [h1] at a; omega
    · rw [h2] at a; omega
  · have a := hadd i 3 hi (by decide)
    have b := hg.1 i 3
    rw [e0, h0 i hi] at a
    omega
  · rw [← es b hb, ← es d hd', ← es e he] at *
    exact fits_cyc hf (inj_of hg hd) (fun l _ => so_lt (gu_lt _ _) (gv_lt _ _) l) hb hd' he n1 n2 n3

/-- A normal tuple with the pages `0, 1, 2` at the first vertex of the second part is in standard position if this holds for one of the first three vertices together with
the first three vertices of the second part. -/
theorem std_of_anchor {C : Cf} (hg : Good C) (h : NormalC C = true) (h0 : ∀ i, i < 3 → C.c i 0 = i) {r : Nat} (hr : r < 3) (h1 : C.c r 1 = (r + 1) % 3) (h2 : C.c r 2 = (r + 2) % 3)
    (hc : Cyc (C.y 0) (C.y 1) (C.y 2)) (hr2 : Cyc (C.y r) (C.x r) (C.y ((r + 1) % 3))) : Std C (C.c 0 3) := by
  obtain ⟨hd, hadd, t, ht, hf⟩ := (normal_iff C).1 h
  have e0 := h0 0 (by decide)
  have c1 : C.c 0 1 = 1 := by
    have a := hadd r 1 hr (by decide)
    have b := hg.1 0 1
    rw [e0, h0 r hr, h1] at a; omega
  have c2 : C.c 0 2 = 2 := by
    have a := hadd r 2 hr (by decide)
    have b := hg.1 0 2
    rw [e0, h0 r hr, h2] at a; omega
  obtain ⟨s0, s1, s2, s3, s4, s5, s6⟩ := so_val h0 t ht
  rw [c1] at s4
  rw [c2] at s5
  have inj := inj_of hg hd
  have hc' : Cyc (zz C.x C.y 3) (zz C.x C.y 4) (zz C.x C.y 5) := hc
  rcases hf with hf | hf
  · have key := fun {b d e : Nat} (hb : b < 7) (hd : d < 7) (he : e < 7) => fits_cyc hf inj (fun l _ => so_lt (gu_lt _ _) (gv_lt _ _) l) hb hd he
    have t0 : t = 0 := by
      have ht' : t = 0 ∨ t = 1 ∨ t = 2 := by omega
      have hr' : r = 0 ∨ r = 1 ∨ r = 2 := by omega
      rcases hr' with rfl | rfl | rfl
      · have k := key (b := 3) (d := 0) (e := 4) (by decide) (by decide) (by decide)
        rw [s0, s3, s4] at k
        have k := (k (by omega) (by omega) (by omega)).1 hr2
        unfold Cyc at k; omega
      · have k := key (b := 4) (d := 1) (e := 5) (by decide) (by decide) (by decide)
        rw [s1, s4, s5] at k
        have k := (k (by omega) (by omega) (by omega)).1 hr2
        unfold Cyc at k; omega
      · have k := key (b := 5) (d := 2) (e := 3) (by decide) (by decide) (by decide)
        rw [s2, s5, s3] at k
        have k := (k (by omega) (by omega) (by omega)).1 hr2
        unfold Cyc at k; omega
    subst t0
    exact std_of_fits hg hd hadd h0 c1 c2 hf
  · exfalso
    have k := fits_cyc hf inj (fun l _ => mi_lt _ l) (b := 3) (d := 4) (e := 5) (by decide) (by decide) (by decide)
    unfold mi at k
    rw [s3, s4, s5] at k
    have k := (k (by omega) (by omega) (by omega)).1 hc'
    unfold Cyc at k; omega

/-- A normal tuple is in standard position if its vertices are sorted. -/
theorem std_of_sorted {C : Cf} (hg : Good C) (h : NormalC C = true) (h0 : ∀ i, i < 3 → C.c i 0 = i) (h1 : C.c 0 1 ≠ 0) (h2 : C.c 0 2 ≠ 0) (h12 : C.c 0 1 ≠ C.c 0 2)
    (k1 : Cyc (C.y 0) (C.x 0) (C.x 1)) (k2 : Cyc (C.y 0) (C.x 1) (C.x 2)) (k3 : Cyc (C.y 0) (C.y 1) (C.y 2)) : Std C (C.c 0 3) := by
  obtain ⟨hd, hadd, t, ht, hf⟩ := (normal_iff C).1 h
  obtain ⟨s0, s1, s2, s3, s4, s5, s6⟩ := so_val h0 t ht
  have b1 := hg.1 0 1
  have b2 := hg.1 0 2
  have inj := inj_of hg hd
  have k1' : Cyc (zz C.x C.y 3) (zz C.x C.y 0) (zz C.x C.y 1) := k1
  have k2' : Cyc (zz C.x C.y 3) (zz C.x C.y 1) (zz C.x C.y 2) := k2
  have k3' : Cyc (zz C.x C.y 3) (zz C.x C.y 4) (zz C.x C.y 5) := k3
  rcases hf with hf | hf
  · have key := fun {b d e : Nat} (hb : b < 7) (hd : d < 7) (he : e < 7) => fits_cyc hf inj (fun l _ => so_lt (gu_lt _ _) (gv_lt _ _) l) hb hd he
    have a1 := key (b := 3) (d := 0) (e := 1) (by decide) (by decide) (by decide)
    have a2 := key (b := 3) (d := 1) (e := 2) (by decide) (by decide) (by decide)
    have a3 := key (b := 3) (d := 4) (e := 5) (by decide) (by decide) (by decide)
    rw [s3, s0, s1] at a1
    rw [s3, s1, s2] at a2
    rw [s3, s4, s5] at a3
    have a1 := (a1 (by omega) (by omega) (by omega)).1 k1'
    have a2 := (a2 (by omega) (by omega) (by omega)).1 k2'
    have t0 : t = 0 := by unfold Cyc at a1 a2; omega
    subst t0
    have a3 := (a3 (by omega) (by omega) (by omega)).1 k3'
    exact std_of_fits hg hd hadd h0 (by unfold Cyc at a3; omega) (by unfold Cyc at a3; omega) hf
  · exfalso
    have key := fun {b d e : Nat} (hb : b < 7) (hd : d < 7) (he : e < 7) => fits_cyc hf inj (fun l _ => mi_lt _ l) hb hd he
    have a1 := key (b := 3) (d := 0) (e := 1) (by decide) (by decide) (by decide)
    have a2 := key (b := 3) (d := 1) (e := 2) (by decide) (by decide) (by decide)
    unfold mi at a1 a2
    rw [s3, s0, s1] at a1
    rw [s3, s1, s2] at a2
    have a1 := (a1 (by omega) (by omega) (by omega)).1 k1'
    have a2 := (a2 (by omega) (by omega) (by omega)).1 k2'
    unfold Cyc at a1 a2; omega
end BookCrossing.Struct
