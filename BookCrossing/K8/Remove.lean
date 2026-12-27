import BookCrossing.K8.Triples
import BookCrossing.K8.Near
import BookCrossing.K8.Exact
/-!
Lists of types that contain good triples, that is, three types in the three parts of a cluster. All good triples are removed one after the other (`remove`). What remains is a list `T0` that misses a part of every cluster.
Every type has at least 7 crossings with a good triple. If all types of `T0` have exactly 7 crossings with some triple, or are in the short list, then the exact bound holds (`bound_short`).
If the types of `T0` together have only one crossing more, then all types of `T0` except for one belong to the short list, and the vectors of `Vectors.lean` give a bound (`bound_one`).
-/
namespace BookCrossing.K8
open BookCrossing BookCrossing.Check BookCrossing.Cyclic
open BookCrossing.Finite (B8)

/-- a list that misses a part of every cluster -/
def Miss (T : List (Ty 8)) : Prop := ∀ c, c < 48 → ∃ p, p < 3 ∧ ∀ x, x ∈ T → cno opt x = c → par opt x ≠ p
/-- number of crossings of a list of types -/
def co (T : List (Ty 8)) : Int := pairs (fun x y => (Ty.co x y : Int)) T
/-- crossings of a type with three types -/
def S3 (x : Nat → Ty 8) (y : Ty 8) : Nat := Ty.co (x 0) y + (Ty.co (x 1) y + Ty.co (x 2) y)
/-- `x 0`, `x 1`, `x 2` are in the three parts of the cluster `c` -/
def Tri (c : Nat) (x : Nat → Ty 8) : Prop := c < 48 ∧ ∀ p, p < 3 → cno opt (x p) = c ∧ par opt (x p) = p
/-- index of a type after the permutation `w` of the pages -/
def cd (w : List Bool) (y : Ty 8) : Nat := code 8 fun i => act w (rel y i)
/-- a type relative to the first type of a triple -/
def ent8 (w : List Bool) (y0 y : Ty 8) : Ent := ⟨dist y0 y, cd w y, []⟩
theorem geo : Geo 8 := by decide +kernel
theorem co_ent8 (w : List Bool) (y0 y z : Ty 8) : Ty.co y z = (ent8 w y0 y).cr 8 (ent8 w y0 z) := co_ent geo w y0 y z _ _ rfl rfl rfl rfl
theorem dist_self {m : Nat} (x : Ty m) : dist x x = 0 := by unfold dist; rw [ite_eq_left (Nat.le_refl _)]; omega
theorem pairs_nonneg {ι : Type} {G : ι → ι → Int} (h : ∀ x y, 0 ≤ G x y) : ∀ T : List ι, 0 ≤ pairs G T
  | [] => Int.le_refl _
  | a :: T => Int.add_nonneg (lsum_nonneg fun b _ => h a b) (pairs_nonneg h T)

/-- the part `p` of a cluster has the distance `3 p` from the first part, and the permutation of the pages maps it to the base cluster -/
theorem opt_base : ∀ e, e ∈ opt → e.g = 3 * e.p ∧ e.k < 6 ∧ e.p < 3 ∧ code 8 (fun i => act (words.getD e.k []) (uncode e.c i)) ∈ base.getD e.p [] := by decide +kernel
/-- a type of a cluster: its gap and its page function after a permutation of the pages -/
theorem mem_cluster (x : Ty 8) {c p : Nat} (hc : c < 48) (h1 : cno opt x = c) (h2 : par opt x = p) : (x.g.val + 8 - 3 * p) % 8 = c / 6 ∧ cd (words.getD (c % 6) []) x ∈ base.getD p [] := by
  cases h3 : get opt (code 8 (rel x)) with
  | none => rw [cno_none h3] at h1; omega
  | some e =>
    obtain ⟨k1, k2⟩ := cno_some h3
    obtain ⟨m1, m2⟩ := get_some h3
    obtain ⟨g1, g2, g3, g4⟩ := opt_base e m1
    have hk : c % 6 = e.k := by omega
    have hp : e.p = p := by omega
    refine ⟨by omega, ?_⟩
    rw [hk, ← hp]
    have e1 : cd (words.getD e.k []) x = code 8 (fun i => act (words.getD e.k []) (uncode e.c i)) := code_congr fun i hi => by rw [m2, uncode_code (rel_lt x) i hi]
    rw [e1]; exact g4
/-- three types that belong to the base cluster after the permutation `w` of the pages -/
structure Base (w : List Bool) (x : Nat → Ty 8) : Prop where
  d1 : dist (x 0) (x 1) = 3
  d2 : dist (x 0) (x 2) = 6
  b0 : cd w (x 0) ∈ base.getD 0 []
  b1 : cd w (x 1) ∈ base.getD 1 []
  b2 : cd w (x 2) ∈ base.getD 2 []
theorem Tri.base {c : Nat} {x : Nat → Ty 8} (h : Tri c x) : Base (words.getD (c % 6) []) x := by
  obtain ⟨hc, h⟩ := h
  obtain ⟨a0, b0⟩ := mem_cluster (x 0) hc (h 0 (by decide)).1 (h 0 (by decide)).2
  obtain ⟨a1, b1⟩ := mem_cluster (x 1) hc (h 1 (by decide)).1 (h 1 (by decide)).2
  obtain ⟨a2, b2⟩ := mem_cluster (x 2) hc (h 2 (by decide)).1 (h 2 (by decide)).2
  have g0 := (x 0).g.isLt; have g1 := (x 1).g.isLt; have g2 := (x 2).g.isLt
  exact ⟨by unfold dist; split <;> omega, by unfold dist; split <;> omega, b0, b1, b2⟩
/-- a type of the base cluster belongs to the cluster of the triple -/
theorem Tri.part {c p : Nat} {x : Nat → Ty 8} (h : Tri c x) (hp : p < 3) {y : Ty 8} (h1 : dist (x 0) y = 3 * p) (h2 : cd (words.getD (c % 6) []) y ∈ K8.base.getD p []) : cno opt y = c ∧ par opt y = p := by
  obtain ⟨hc, h⟩ := h
  obtain ⟨a, -⟩ := mem_cluster (x 0) hc (h 0 (by decide)).1 (h 0 (by decide)).2
  have k : c % 6 < 6 := Nat.mod_lt _ (by decide)
  have gx := (x 0).g.isLt; have gy := y.g.isLt
  have e0 := base_part _ k p hp _ h2
  have e5 : (code 8 fun i => act (words.getD (c % 6) []).reverse (uncode (cd (words.getD (c % 6) []) y) i)) = code 8 (rel y) := code_congr fun i hi => by
    rw [show uncode (cd (words.getD (c % 6) []) y) i = act (words.getD (c % 6) []) (rel y i) from uncode_code (fun i hi => act_lt _ (rel_lt y i hi)) i hi]
    exact word_rev _ k _ (rel_lt y i hi)
  rw [e5] at e0
  cases h3 : get opt (code 8 (rel y)) with
  | none => rw [h3] at e0; exact absurd (show false = true from e0) (by decide)
  | some e =>
    rw [h3] at e0
    have e0 : (Nat.beq e.g (3 * p) && (Nat.beq e.k (c % 6) && Nat.beq e.p p)) = true := e0
    rw [Bool.and_eq_true, Bool.and_eq_true] at e0
    obtain ⟨k1, p1⟩ := cno_some h3
    have e1 : e.g = 3 * p := Nat.eq_of_beq_eq_true e0.1
    have e2 : e.k = c % 6 := Nat.eq_of_beq_eq_true e0.2.1
    have e3 : e.p = p := Nat.eq_of_beq_eq_true e0.2.2
    refine ⟨?_, by rw [p1, e3]⟩
    rw [k1, e1, e2]
    unfold dist at h1; split at h1 <;> omega

/-- the number of crossings with a triple plus the value in the list `near` is at least 9 -/
theorem Tri.frame {c : Nat} {x : Nat → Ty 8} (h : Tri c x) (y : Ty 8) : ∃ v, 9 ≤ S3 x y + v ∧ (v = 0 ∨ (cd (words.getD (c % 6) []) y, v) ∈ near.getD (dist (x 0) y) []) := by
  obtain ⟨g1, g2, b0, b1, b2⟩ := h.base
  generalize words.getD (c % 6) [] = w at *
  have h0 := (x 0).g.isLt; have h1 := (x 1).g.isLt; have h2 := (x 2).g.isLt; have hy := y.g.isLt
  obtain ⟨d0, l0, m0, c0⟩ := co_crel geo (x 0) y
  obtain ⟨d1, l1, m1, c1⟩ := co_crel geo (x 1) y
  obtain ⟨d2, l2, m2, c2⟩ := co_crel geo (x 2) y
  have ht := tri_all (dist (x 0) y) (dist_lt (x 0) y) d0 l0 d1 l1 d2 l2 m0 (by rw [m1]; unfold dist at *; (repeat' split at *) <;> omega) (by rw [m2]; unfold dist at *; (repeat' split at *) <;> omega)
  have hv : ∀ i, i < 8 → act w (rel y i) < 3 := fun i hi => act_lt w (rel_lt y i hi)
  have h := tri3V_sound (by decide) (by decide) ht b0 b1 b2 (fun i => act w (rel y i)) hv
  have key : ∀ (x : Ty 8) (d : Nat), crel 8 d (uncode (cd w x)) (fun i => act w (rel y i)) = crel 8 d (rel x) (rel y) := fun x d => by
    unfold cd
    rw [crel_congr d (uncode_code fun i hi => act_lt w (rel_lt x i hi)) fun _ _ => rfl]
    exact crel_act w d (rel_lt x) (rel_lt y)
  rw [key, key, key, ← c0, ← c1, ← c2] at h
  exact h
/-- the type `y` is in the short list -/
def Short (w : List Bool) (x : Nat → Ty 8) (y : Ty 8) : Prop := (∃ f, f ∈ F ∧ f.d = dist (x 0) y ∧ f.c = cd w y) ∧
  ∀ p, p < 3 → (dist (x 0) y = 3 * p ∧ cd w y ∈ base.getD p []) ∨ ∃ u, u ∈ (VA p).getD (dist (x 0) y) [] ∧ u.c = cd w y
/-- the types with 7 or 8 crossings with a triple -/
theorem Tri.classes {c : Nat} {x : Nat → Ty 8} (h : Tri c x) (y : Ty 8) : (7 ≤ S3 x y ∧ Short (words.getD (c % 6) []) x y) ∨
    (8 ≤ S3 x y ∧ ∀ p, p < 3 → ∃ u, u ∈ (XA p).getD (dist (x 0) y) [] ∧ u.c = cd (words.getD (c % 6) []) y) ∨ 9 ≤ S3 x y := by
  obtain ⟨v, h1, h2⟩ := h.frame y
  rcases h2 with h2 | h2
  · exact .inr (.inr (by omega))
  · have h3 := List.all_eq_true.mp (near_lists _ (dist_lt (x 0) y)) _ h2
    match v, h1, h3 with
    | 2, h1, h3 =>
      left
      have h3 : ((F.any fun f => Nat.beq f.d (dist (x 0) y) && Nat.beq f.c (cd (words.getD (c % 6) []) y)) && ((List.range 3).all fun p =>
        (Nat.beq (dist (x 0) y) (3 * p) && ((K8.base.getD p []).any fun b => Nat.beq b (cd (words.getD (c % 6) []) y))) || (((VA p).getD (dist (x 0) y) []).any fun u => Nat.beq u.c (cd (words.getD (c % 6) []) y)))) = true := h3
      rw [Bool.and_eq_true, List.any_eq_true, List.all_eq_true] at h3
      obtain ⟨⟨f, h4, h5⟩, h6⟩ := h3
      rw [Bool.and_eq_true] at h5
      refine ⟨by omega, ⟨f, h4, Nat.eq_of_beq_eq_true h5.1, Nat.eq_of_beq_eq_true h5.2⟩, fun p hp => ?_⟩
      have h7 := h6 p (List.mem_range.mpr hp)
      rw [Bool.or_eq_true, Bool.and_eq_true, List.any_eq_true, List.any_eq_true] at h7
      rcases h7 with ⟨a1, b, a2, a3⟩ | ⟨u, a1, a2⟩
      · left; exact ⟨Nat.eq_of_beq_eq_true a1, by rw [← Nat.eq_of_beq_eq_true a3]; exact a2⟩
      · right; exact ⟨u, a1, Nat.eq_of_beq_eq_true a2⟩
    | 1, h1, h3 =>
      right; left
      have h3 : ((List.range 3).all fun p => ((XA p).getD (dist (x 0) y) []).any fun u => Nat.beq u.c (cd (words.getD (c % 6) []) y)) = true := h3
      rw [List.all_eq_true] at h3
      refine ⟨by omega, fun p hp => ?_⟩
      have h7 := h3 p (List.mem_range.mpr hp)
      rw [List.any_eq_true] at h7
      obtain ⟨u, a1, a2⟩ := h7
      exact ⟨u, a1, Nat.eq_of_beq_eq_true a2⟩
    | 0, h1, _ => exact .inr (.inr (by omega))
    | v + 3, _, h3 => exact absurd (show false = true from h3) (by decide)
theorem Tri.seven {c : Nat} {x : Nat → Ty 8} (h : Tri c x) (y : Ty 8) : 7 ≤ S3 x y := by
  rcases h.classes y with h | h | h <;> omega

/-! ### Removing triples -/
theorem lsum_S3 (x : Nat → Ty 8) (T : List (Ty 8)) : lsum (fun y => (S3 x y : Int)) T = lsum (fun y => (Ty.co (x 0) y : Int)) T + (lsum (fun y => (Ty.co (x 1) y : Int)) T + lsum (fun y => (Ty.co (x 2) y : Int)) T) := by
  rw [← lsum_add, ← lsum_add]; exact lsum_ext (fun y => by unfold S3; simp only [Int.natCast_add]) T
/-- After removing `k` triples a list remains that misses a part of every cluster. If all triples have at least `7 n₀ + g` crossings with the remaining `n₀` types, every triple costs `7 n₀ + g` crossings with them and 21 crossings with every other triple. -/
theorem remove : ∀ (n : Nat) (T : List (Ty 8)), T.length = n → ∃ (T0 : List (Ty 8)) (R : List (Ty 8)) (k : Nat), T.Perm (T0 ++ R) ∧ R.length = 3 * k ∧ Miss T0 ∧
    ∀ g : Nat, (∀ c x, Tri c x → 7 * (T0.length : Int) + g ≤ lsum (fun y => (S3 x y : Int)) T0) → 2 * co T0 + 14 * ((k : Int) * T0.length) + 21 * ((k : Int) * k) + 2 * ((k : Int) * g) ≤ 2 * co T + 21 * k := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro T hn
    by_cases ht : Miss T
    · exact ⟨T, [], 0, by simp, rfl, ht, fun g _ => by simp⟩
    -- a triple
    obtain ⟨c, hc, hp⟩ : ∃ c, c < 48 ∧ ∀ p, p < 3 → ∃ x, x ∈ T ∧ cno opt x = c ∧ par opt x = p := by
      apply Classical.byContradiction
      intro h1
      apply ht
      intro c hc
      apply Classical.byContradiction
      intro h2
      apply h1
      refine ⟨c, hc, fun p hp => ?_⟩
      apply Classical.byContradiction
      intro h3
      exact h2 ⟨p, hp, fun x hx e e' => h3 ⟨x, hx, e, e'⟩⟩
    obtain ⟨x0, t0, u0⟩ := hp 0 (by decide)
    obtain ⟨x1, t1, u1⟩ := hp 1 (by decide)
    obtain ⟨x2, t2, u2⟩ := hp 2 (by decide)
    let x : Nat → Ty 8 := fun p => match p with | 0 => x0 | 1 => x1 | _ => x2
    have hx : Tri c x := ⟨hc, fun p hp => match p, hp with | 0, _ => u0 | 1, _ => u1 | 2, _ => u2⟩
    have n01 : x1 ≠ x0 := fun e => by have a := u0.2; have b := u1.2; rw [e] at b; omega
    have n02 : x2 ≠ x0 := fun e => by have a := u0.2; have b := u2.2; rw [e] at b; omega
    have n12 : x2 ≠ x1 := fun e => by have a := u1.2; have b := u2.2; rw [e] at b; omega
    obtain ⟨T3, p⟩ := perm_three t0 t1 t2 n01 n02 n12
    have len : T.length = T3.length + 3 := by have := p.length_eq; simpa using this
    obtain ⟨T0, R, k, p1, h1, h2, h3⟩ := ih T3.length (by omega) T3 rfl
    refine ⟨T0, x0 :: x1 :: x2 :: R, k + 1, ?_, by simp only [List.length_cons]; omega, h2, fun g hg => ?_⟩
    · refine p.trans ?_
      have a1 : (x0 :: x1 :: x2 :: T3).Perm (x0 :: x1 :: x2 :: (T0 ++ R)) := ((p1.cons x2).cons x1).cons x0
      have a2 : ([x0, x1, x2] ++ (T0 ++ R)).Perm (T0 ++ ([x0, x1, x2] ++ R)) := by
        rw [← List.append_assoc, ← List.append_assoc]; exact List.perm_append_comm.append_right R
      exact a1.trans a2
    · have h4 := h3 g hg
      have e1 : co T = co (x0 :: x1 :: x2 :: T3) := pairs_perm _ (fun x y => by rw [Ty.co_symm]) p
      have e2 : lsum (fun y => (S3 x y : Int)) T3 = lsum (fun y => (Ty.co x0 y : Int)) T3 + (lsum (fun y => (Ty.co x1 y : Int)) T3 + lsum (fun y => (Ty.co x2 y : Int)) T3) := lsum_S3 x T3
      have e3 : lsum (fun y => (S3 x y : Int)) T3 = lsum (fun y => (S3 x y : Int)) T0 + lsum (fun y => (S3 x y : Int)) R := by rw [lsum_perm _ p1, lsum_append]
      have h5 := hg c x hx
      have h6 : 7 * (R.length : Int) ≤ lsum (fun y => (S3 x y : Int)) R := by
        rw [← lsum_const]; exact lsum_mono fun y _ => by have := hx.seven y; omega
      rw [h1] at h6
      have h7 : (0 : Int) ≤ Ty.co x0 x1 := Int.natCast_nonneg _
      have h8 : (0 : Int) ≤ Ty.co x0 x2 := Int.natCast_nonneg _
      have h9 : (0 : Int) ≤ Ty.co x1 x2 := Int.natCast_nonneg _
      rw [e1]
      unfold co at h4 ⊢
      simp only [pairs, lsum]
      simp only [Int.natCast_add, Int.natCast_mul, Int.cast_ofNat_Int, Int.add_mul, Int.mul_add, Int.one_mul, Int.mul_one] at h6 ⊢
      omega

/-! ### Triples with few crossings with the remaining types -/
theorem base_F : ∀ p, p < 3 → ∀ a, a ∈ base.getD p [] → ∃ e, e ∈ F ∧ e.d = 3 * p ∧ e.c = a := by decide +kernel
theorem F_vec : ∀ f, f ∈ F → f = ⟨f.d, f.c, []⟩ := fun f hf => by
  have h : F.all (fun f => f.v.isEmpty) = true := by decide +kernel
  have h1 := List.isEmpty_iff.mp (List.all_eq_true.mp h f hf)
  cases f with | mk d c v => rw [show v = [] from h1]
theorem mem_F {d c : Nat} (h : ∃ f, f ∈ F ∧ f.d = d ∧ f.c = c) : (⟨d, c, []⟩ : Ent) ∈ F := by
  obtain ⟨f, h1, h2, h3⟩ := h
  rw [← h2, ← h3, ← F_vec f h1]; exact h1
theorem base_cr {p p' : Nat} (hp : p < 3) (h : p' < p) {a b : Nat} (ha : a ∈ base.getD p' []) (hb : b ∈ base.getD p []) : (⟨3 * p', a, []⟩ : Ent).cr 8 ⟨3 * p, b, []⟩ = 0 := by
  have h1 := Nat.eq_of_beq_eq_true (List.all_eq_true.mp (List.all_eq_true.mp (base_zero p hp p' h) a ha) b hb)
  have h2 := crD_eq (m := 8) (d := 3 * p') (d' := 3 * p) (by decide) (by omega) (uncode a) (uncode b) (fun i _ => uncode_lt _ i) (fun i _ => uncode_lt _ i)
  show crT 8 (3 * p') (uncode a) (3 * p) (uncode b) = 0
  rw [← h2]; exact h1

/-- the case in which all types are in the short list -/
theorem bound_short {c : Nat} {x : Nat → Ty 8} (h : Tri c x) (T : List (Ty 8)) (hT : ∀ y, y ∈ T → Short (words.getD (c % 6) []) x y) (h1 : 1 ≤ T.length) {g : Int} (hg : lsum (fun y => (S3 x y : Int)) T = 7 * T.length + g) :
    7 * ((T.length : Int) * T.length) + Finite.r8 T.length ≤ 6 * co T + 21 * T.length + 6 + 6 * g := by
  have B := h.base
  generalize words.getD (c % 6) [] = w at *
  have hco := co_ent8 w (x 0)
  have e0 : ent8 w (x 0) (x 0) = ⟨3 * 0, cd w (x 0), []⟩ := by unfold ent8; rw [dist_self]
  have e1 : ent8 w (x 0) (x 1) = ⟨3 * 1, cd w (x 1), []⟩ := by unfold ent8; rw [B.d1]
  have e2 : ent8 w (x 0) (x 2) = ⟨3 * 2, cd w (x 2), []⟩ := by unfold ent8; rw [B.d2]
  have z1 : Ty.co (x 0) (x 1) = 0 := by rw [hco, e0, e1]; exact base_cr (by decide) (by decide) B.b0 B.b1
  have z2 : Ty.co (x 0) (x 2) = 0 := by rw [hco, e0, e2]; exact base_cr (by decide) (by decide) B.b0 B.b2
  have z3 : Ty.co (x 1) (x 2) = 0 := by rw [hco, e1, e2]; exact base_cr (by decide) (by decide) B.b1 B.b2
  obtain ⟨c', h2, h3⟩ := Exact.bound (x 0 :: x 1 :: x 2 :: T) (fun x y => (Ty.co x y : Int)) (ent8 w (x 0)) (fun y hy => by
    simp only [List.mem_cons] at hy
    rcases hy with rfl | rfl | rfl | hy
    · rw [e0]; exact mem_F (base_F 0 (by decide) _ B.b0)
    · rw [e1]; exact mem_F (base_F 1 (by decide) _ B.b1)
    · rw [e2]; exact mem_F (base_F 2 (by decide) _ B.b2)
    · exact mem_F (hT y hy).1) (fun y _ z _ => congrArg Nat.cast (hco y z)) (by simp only [List.length_cons]; omega)
  have h4 : (x 0 :: x 1 :: x 2 :: T).length = T.length + 3 := rfl
  rw [h4] at h3
  unfold B8 at h3
  have h5 := lsum_S3 x T
  simp only [pairs, lsum, z1, z2, z3] at h2
  have e3 : (T.length + 3) * (T.length + 3) = T.length * T.length + 6 * T.length + 9 := by grind
  have e4 : Finite.r8 (T.length + 3) = Finite.r8 T.length := by unfold Finite.r8; rw [Nat.add_mod_right]
  rw [e3, e4] at h3
  have h6 : ((7 * (T.length * T.length + 6 * T.length + 9) + Finite.r8 T.length : Nat) : Int) ≤ ((6 * c' + 21 * (T.length + 3) + 6 : Nat) : Int) := Int.ofNat_le.mpr h3
  simp only [Int.natCast_add, Int.natCast_mul, Int.cast_ofNat_Int] at h6
  unfold co
  omega

/-- the case in which one type is not in the short list -/
theorem bound_one {c : Nat} {x : Nat → Ty 8} (h : Tri c x) (z : Ty 8) (A : List (Ty 8)) (hM : Miss (z :: A)) (hA : ∀ y, y ∈ A → Short (words.getD (c % 6) []) x y)
    (hz : ∀ p, p < 3 → ∃ u, u ∈ (XA p).getD (dist (x 0) z) [] ∧ u.c = cd (words.getD (c % 6) []) z) :
    (7 * (NK.E : Int) - NK.b1) * ((A.length : Int) * A.length - A.length) ≤ 6 * NK.E * co (z :: A) + NK.b2 * A.length + NK.K1 := by
  obtain ⟨p, hp, miss⟩ := hM c h.1
  have hco := co_ent8 (words.getD (c % 6) []) (x 0)
  -- the vectors
  have hv : ∀ y, ∃ u : NX, y ∈ A → u ∈ (VA p).getD (dist (x 0) y) [] ∧ u.c = cd (words.getD (c % 6) []) y := fun y => by
    by_cases hy : y ∈ A
    · rcases (hA y hy).2 p hp with ⟨a1, a2⟩ | ⟨u, a1, a2⟩
      · obtain ⟨b1, b2⟩ := h.part hp a1 a2
        exact absurd b2 (miss y (List.mem_cons_of_mem _ hy) b1)
      · exact ⟨u, fun _ => ⟨a1, a2⟩⟩
    · exact ⟨⟨0, 0, 0, []⟩, fun h' => absurd h' hy⟩
  let v : Ty 8 → NX := fun y => Classical.choose (hv y)
  have hv : ∀ y, y ∈ A → v y ∈ (VA p).getD (dist (x 0) y) [] ∧ (v y).c = cd (words.getD (c % 6) []) y := fun y => Classical.choose_spec (hv y)
  obtain ⟨u, hu, hu'⟩ := hz p hp
  have ou := okList_sound (okU p hp) hu
  have ov : ∀ y, y ∈ A → okVec NK (v y).X (v y).s (v y).n = true := fun y hy => (okList_sound (okA p hp) (hv y hy).1).1
  have h1 := one_sum (one NK.r) A (fun x y => (Ty.co x y : Int)) (fun y => low NK.o (v y).X) (low NK.o u.X) (fun y => (Ty.co z y : Int)) NK.E NK.b1 NK.b2 (fun a ha b hb => ?_) (fun a ha => ?_)
  · have h2 : dot (one NK.r) (low NK.o u.X) (low NK.o u.X) = u.n := (okVec_sound ou.1).2.2
    have h3 : (u.n : Int) ≤ NK.K1 := Int.ofNat_le.mpr ou.2
    have h4 : co (z :: A) = pairs (fun x y => (Ty.co x y : Int)) A + lsum (fun y => (Ty.co z y : Int)) A := by unfold co; simp only [pairs]; omega
    rw [h4]; rw [h2] at h1; omega
  · have h2 := checkL_half (by decide) flip8 (by decide) (check_a p hp) (dist_lt (x 0) a) (dist_lt (x 0) b) (hv a ha).1 (hv b hb).1
    rw [(hv a ha).2, (hv b hb).2] at h2
    have h3 : (⟨dist (x 0) a, cd (words.getD (c % 6) []) a, []⟩ : Ent).cr 8 ⟨dist (x 0) b, cd (words.getD (c % 6) []) b, []⟩ = Ty.co a b := (hco a b).symm
    rw [h3] at h2
    rcases h2 with h2 | h2
    · exact testA_sound (ov a ha) (ov b hb) h2
    · have h4 := testA_sound (ov b hb) (ov a ha) h2
      rw [dot_symm] at h4; exact h4
  · have h2 := checkL_sound (by decide) flip8 (check_u p hp) (dist_lt (x 0) a) (dist_lt (x 0) z) (hv a ha).1 hu
    rw [(hv a ha).2, hu'] at h2
    have h3 : (⟨dist (x 0) a, cd (words.getD (c % 6) []) a, []⟩ : Ent).cr 8 ⟨dist (x 0) z, cd (words.getD (c % 6) []) z, []⟩ = Ty.co z a := by rw [Ty.co_symm z a]; exact (hco a z).symm
    rw [h3] at h2
    exact testU_sound (ov a ha) ou.1 h2
end BookCrossing.K8
