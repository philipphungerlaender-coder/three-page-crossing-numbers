import BookCrossing.K9.Cert
import BookCrossing.K9.Triples
import BookCrossing.K9.Lists
/-!
Triples of types in the three parts of a cluster. After a rotation and a permutation of the pages they belong to the base cluster, and every part can be the first one (`Tri.bases`).
Every type has at least 9 crossings with a triple; the types with 9, 10 and 11 crossings are in the lists `F0`, `XA` and `YA` (`Tri.frame`, `classes`).
-/
namespace BookCrossing.K9
open BookCrossing BookCrossing.Check BookCrossing.Cyclic

/-- crossings of a type with three types -/
def S3 (x : Nat → Ty 9) (y : Ty 9) : Nat := Ty.co (x 0) y + (Ty.co (x 1) y + Ty.co (x 2) y)
/-- `x 0`, `x 1`, `x 2` are in the three parts of the cluster `c` -/
def Tri (c : Nat) (x : Nat → Ty 9) : Prop := c < 54 ∧ ∀ p, p < 3 → cno opt (x p) = c ∧ par opt (x p) = p
/-- index of a type after the permutation `w` of the pages -/
def cd (w : List Bool) (y : Ty 9) : Nat := code 9 fun i => act w (rel y i)
theorem dist_self {m : Nat} (x : Ty m) : dist x x = 0 := by unfold dist; rw [ite_eq_left (Nat.le_refl _)]; omega

/-- a type of a cluster: its gap, and its index after the permutations of the pages -/
theorem mem_cluster (x : Ty 9) {c p : Nat} (hc : c < 54) (h1 : cno opt x = c) (h2 : par opt x = p) :
    (x.g.val + 9 - 3 * p) % 9 = c / 6 ∧ c % 6 < 2 ∧ ∀ j, j < 3 → cd (fwd (c % 6) j) x ∈ base.getD ((p + 3 - j) % 3) [] := by
  cases h3 : get opt (code 9 (rel x)) with
  | none => rw [cno_none h3] at h1; omega
  | some e =>
    obtain ⟨k1, k2⟩ := cno_some h3
    obtain ⟨m1, m2⟩ := get_some h3
    obtain ⟨g1, g2, g3, g4⟩ := opt_base e m1
    have hk : c % 6 = e.k := by omega
    have hp : e.p = p := by omega
    refine ⟨by omega, by omega, fun j hj => ?_⟩
    rw [hk, ← hp]
    have e1 : cd (fwd e.k j) x = code 9 (fun i => act (fwd e.k j) (uncode e.c i)) := code_congr fun i hi => by rw [m2, uncode_code (rel_lt x) i hi]
    rw [e1]; exact g4 j hj

/-- three types that belong to the base cluster after the permutation `w` of the pages, counted from the first gap -/
structure Base (w : List Bool) (y0 y1 y2 : Ty 9) : Prop where
  d1 : dist y0 y1 = 3
  d2 : dist y0 y2 = 6
  b0 : cd w y0 ∈ base.getD 0 []
  b1 : cd w y1 ∈ base.getD 1 []
  b2 : cd w y2 ∈ base.getD 2 []
/-- every part of a cluster can be the first one -/
theorem Tri.bases {c : Nat} {x : Nat → Ty 9} (h : Tri c x) : c % 6 < 2 ∧
    Base (fwd (c % 6) 0) (x 0) (x 1) (x 2) ∧ Base (fwd (c % 6) 1) (x 1) (x 2) (x 0) ∧ Base (fwd (c % 6) 2) (x 2) (x 0) (x 1) := by
  obtain ⟨hc, h⟩ := h
  obtain ⟨a0, k, b0⟩ := mem_cluster (x 0) hc (h 0 (by decide)).1 (h 0 (by decide)).2
  obtain ⟨a1, -, b1⟩ := mem_cluster (x 1) hc (h 1 (by decide)).1 (h 1 (by decide)).2
  obtain ⟨a2, -, b2⟩ := mem_cluster (x 2) hc (h 2 (by decide)).1 (h 2 (by decide)).2
  have g0 := (x 0).g.isLt; have g1 := (x 1).g.isLt; have g2 := (x 2).g.isLt
  refine ⟨k, ⟨?_, ?_, b0 0 (by decide), b1 0 (by decide), b2 0 (by decide)⟩, ⟨?_, ?_, b1 1 (by decide), b2 1 (by decide), b0 1 (by decide)⟩, ⟨?_, ?_, b2 2 (by decide), b0 2 (by decide), b1 2 (by decide)⟩⟩ <;> (unfold dist; split <;> omega)
/-- the first part of the base cluster comes from the part `j` of the cluster -/
theorem Tri.part {c j : Nat} {x : Nat → Ty 9} (h : Tri c x) (hj : j < 3) {y : Ty 9} (h1 : dist (x j) y = 0) (h2 : cd (fwd (c % 6) j) y ∈ base.getD 0 []) : cno opt y = c ∧ par opt y = j := by
  obtain ⟨k, -⟩ := h.bases
  obtain ⟨hc, h⟩ := h
  obtain ⟨a, -, -⟩ := mem_cluster (x j) hc (h j hj).1 (h j hj).2
  have gx := (x j).g.isLt; have gy := y.g.isLt
  have g : y.g.val = (x j).g.val := by unfold dist at h1; split at h1 <;> omega
  obtain ⟨e, e1, e2, e3, e4⟩ := isPart_some (base_part _ k j hj _ h2)
  have e5 : (code 9 fun i => act (bwd (c % 6) j) (uncode (cd (fwd (c % 6) j) y) i)) = code 9 (rel y) := code_congr fun i hi => by
    rw [show uncode (cd (fwd (c % 6) j) y) i = act (fwd (c % 6) j) (rel y i) from uncode_code (fun i hi => act_lt _ (rel_lt y i hi)) i hi]
    exact bwd_fwd _ k j hj _ (rel_lt y i hi)
  rw [e5] at e1
  obtain ⟨k1, p1⟩ := cno_some e1
  exact ⟨by rw [k1, e2, e3, g]; omega, by rw [p1, e4]⟩

/-- the number of crossings with three types of the base cluster plus the value in the list `near` is at least 12 -/
theorem Base.frame {w : List Bool} {y0 y1 y2 : Ty 9} (h : Base w y0 y1 y2) (y : Ty 9) :
    ∃ v, 12 ≤ Ty.co y0 y + (Ty.co y1 y + Ty.co y2 y) + v ∧ (v = 0 ∨ (cd w y, v) ∈ near.getD (dist y0 y) []) := by
  obtain ⟨g1, g2, b0, b1, b2⟩ := h
  have h0 := y0.g.isLt; have h1 := y1.g.isLt; have h2 := y2.g.isLt; have hy := y.g.isLt
  obtain ⟨d0, l0, m0, c0⟩ := co_crel geo y0 y
  obtain ⟨d1, l1, m1, c1⟩ := co_crel geo y1 y
  obtain ⟨d2, l2, m2, c2⟩ := co_crel geo y2 y
  have ht := tri_all (dist y0 y) (dist_lt y0 y) d0 l0 d1 l1 d2 l2 m0 (by rw [m1]; unfold dist at *; (repeat' split at *) <;> omega) (by rw [m2]; unfold dist at *; (repeat' split at *) <;> omega)
  have hv : ∀ i, i < 9 → act w (rel y i) < 3 := fun i hi => act_lt w (rel_lt y i hi)
  have h := tri3V_sound (by decide) (by decide) ht b0 b1 b2 (fun i => act w (rel y i)) hv
  have key : ∀ (x : Ty 9) (d : Nat), crel 9 d (uncode (cd w x)) (fun i => act w (rel y i)) = crel 9 d (rel x) (rel y) := fun x d => by
    unfold cd
    rw [crel_congr d (uncode_code fun i hi => act_lt w (rel_lt x i hi)) fun _ _ => rfl]
    exact crel_act w d (rel_lt x) (rel_lt y)
  rw [key, key, key, ← c0, ← c1, ← c2] at h
  exact h
theorem Tri.frame {c j : Nat} {x : Nat → Ty 9} (h : Tri c x) (hj : j < 3) (y : Ty 9) :
    ∃ v, 12 ≤ S3 x y + v ∧ (v = 0 ∨ (cd (fwd (c % 6) j) y, v) ∈ near.getD (dist (x j) y) []) := by
  obtain ⟨-, b0, b1, b2⟩ := h.bases
  match j, hj with
  | 0, _ => exact b0.frame y
  | 1, _ => obtain ⟨v, h1, h2⟩ := b1.frame y; exact ⟨v, by unfold S3; omega, h2⟩
  | 2, _ => obtain ⟨v, h1, h2⟩ := b2.frame y; exact ⟨v, by unfold S3; omega, h2⟩

/-- a type relative to the first type of a triple -/
def ent9 (w : List Bool) (y0 y : Ty 9) : Ent := ⟨dist y0 y, cd w y, []⟩
theorem co_ent9 (w : List Bool) (y0 y z : Ty 9) : Ty.co y z = (ent9 w y0 y).cr 9 (ent9 w y0 z) := co_ent geo w y0 y z _ _ rfl rfl rfl rfl
/-- the types with 9, 10 and 11 crossings with a triple -/
theorem Tri.classes {c j : Nat} {x : Nat → Ty 9} (h : Tri c x) (hj : j < 3) (y : Ty 9) :
    (9 ≤ S3 x y ∧ ∃ i, (ent9 (fwd (c % 6) j) (x j) y, i) ∈ F0) ∨ (10 ≤ S3 x y ∧ ∃ u, u ∈ XA.getD (dist (x j) y) [] ∧ u.c = cd (fwd (c % 6) j) y) ∨
      (11 ≤ S3 x y ∧ ∃ u, u ∈ YA.getD (dist (x j) y) [] ∧ u.c = cd (fwd (c % 6) j) y) ∨ 12 ≤ S3 x y := by
  obtain ⟨v, h1, h2⟩ := h.frame hj y
  rcases h2 with h2 | h2
  · exact .inr (.inr (.inr (by omega)))
  · have h3 := List.all_eq_true.mp (near_lists _ (dist_lt (x j) y)) _ h2
    match v, h1, h3 with
    | 3, h1, h3 =>
      left
      have h3 : (F0.any fun f => Nat.beq f.1.d (dist (x j) y) && (Nat.beq f.1.c (cd (fwd (c % 6) j) y) && f.1.v.isEmpty)) = true := h3
      rw [List.any_eq_true] at h3
      obtain ⟨⟨⟨d, c', v'⟩, i⟩, h4, h5⟩ := h3
      rw [Bool.and_eq_true, Bool.and_eq_true, List.isEmpty_iff] at h5
      obtain ⟨a1, a2, a3⟩ := h5
      have e1 : d = _ := Nat.eq_of_beq_eq_true a1
      have e2 : c' = _ := Nat.eq_of_beq_eq_true a2
      have e3 : v' = [] := a3
      rw [e1, e2, e3] at h4
      exact ⟨by omega, i, h4⟩
    | 2, h1, h3 =>
      right; left
      have h3 : ((XA.getD (dist (x j) y) []).any fun u => Nat.beq u.c (cd (fwd (c % 6) j) y)) = true := h3
      rw [List.any_eq_true] at h3
      obtain ⟨u, h4, h5⟩ := h3
      exact ⟨by omega, u, h4, Nat.eq_of_beq_eq_true h5⟩
    | 1, h1, h3 =>
      right; right; left
      have h3 : ((YA.getD (dist (x j) y) []).any fun u => Nat.beq u.c (cd (fwd (c % 6) j) y)) = true := h3
      rw [List.any_eq_true] at h3
      obtain ⟨u, h4, h5⟩ := h3
      exact ⟨by omega, u, h4, Nat.eq_of_beq_eq_true h5⟩
    | 0, h1, _ => exact .inr (.inr (.inr (by omega)))
    | v + 4, _, h3 => exact absurd (show false = true from h3) (by decide)
theorem Tri.nine {c : Nat} {x : Nat → Ty 9} (h : Tri c x) (y : Ty 9) : 9 ≤ S3 x y := by
  rcases h.classes (j := 0) (by decide) y with h | h | h | h <;> omega
/-- the function `qf` is a lower bound for the number of crossings with a triple, minus 9 -/
theorem Tri.value {c : Nat} {x : Nat → Ty 9} (h : Tri c x) (y : Ty 9) : 9 + qf (code 9 (rel y)) ≤ S3 x y := by
  obtain ⟨v, h1, h2⟩ := h.frame (j := 0) (by decide) y
  have k := h.bases.1
  have lt : K9.qf (code 9 (rel y)) < 4 := Nat.mod_lt _ (by decide)
  rcases h2 with h2 | h2
  · omega
  · have h3 := List.all_eq_true.mp (List.all_eq_true.mp (near_q _ (dist_lt (x 0) y)) _ h2) (c % 6) (List.mem_range.mpr k)
    have h4 : K9.qf (code 9 fun i => act (bwd (c % 6) 0) (uncode (cd (fwd (c % 6) 0) y) i)) + v ≤ 3 := Nat.le_of_ble_eq_true h3
    have e5 : (code 9 fun i => act (bwd (c % 6) 0) (uncode (cd (fwd (c % 6) 0) y) i)) = code 9 (rel y) := code_congr fun i hi => by
      rw [show uncode (cd (fwd (c % 6) 0) y) i = act (fwd (c % 6) 0) (rel y i) from uncode_code (fun i hi => act_lt _ (rel_lt y i hi)) i hi]
      exact bwd_fwd _ k 0 (by decide) _ (rel_lt y i hi)
    rw [e5] at h4; omega
end BookCrossing.K9
