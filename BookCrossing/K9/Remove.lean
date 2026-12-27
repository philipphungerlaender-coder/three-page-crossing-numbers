import BookCrossing.K9.Frame
import BookCrossing.K9.NearA
import BookCrossing.K9.NearB
import BookCrossing.K9.Exact.Facts1
import BookCrossing.K9.Exact.Parts1
/-!
Lists of types that contain triples: all triples are removed one after the other (`remove`). What remains is a list that misses a part of every cluster.
If some triple has few crossings with this list, then all types of the list, except for at most two, belong to the short list `F0`. In this case there are three bounds (`bound_F0`, `bound_X`, `bound_XX`, `bound_Y`).
-/
namespace BookCrossing.K9
open BookCrossing BookCrossing.Check BookCrossing.Cyclic

theorem pairs_nonneg {ι : Type} {G : ι → ι → Int} (h : ∀ x y, 0 ≤ G x y) : ∀ T : List ι, 0 ≤ pairs G T
  | [] => Int.le_refl _
  | a :: T => Int.add_nonneg (lsum_nonneg fun b _ => h a b) (pairs_nonneg h T)
/-- the sum of the crossings with a triple -/
theorem lsum_S3 (x : Nat → Ty 9) (T : List (Ty 9)) : lsum (fun y => (S3 x y : Int)) T = lsum (fun y => (Ty.co (x 0) y : Int)) T + (lsum (fun y => (Ty.co (x 1) y : Int)) T + lsum (fun y => (Ty.co (x 2) y : Int)) T) := by
  rw [← lsum_add, ← lsum_add]; exact lsum_ext (fun y => by unfold S3; simp only [Int.natCast_add]) T

/-- After removing `k` triples a list remains that misses a part of every cluster. If all triples have at least `9 n₀ + g` crossings with the remaining `n₀` types, every triple costs `9 n₀ + g` crossings with them and 27 crossings with every other triple. -/
theorem remove : ∀ (n : Nat) (T : List (Ty 9)), T.length = n → ∃ (T0 R : List (Ty 9)) (k : Nat), T.Perm (T0 ++ R) ∧ R.length = 3 * k ∧ Irr T0 ∧
    ∀ g : Nat, (∀ c x, Tri c x → 9 * (T0.length : Int) + g ≤ lsum (fun y => (S3 x y : Int)) T0) →
      2 * pairs (fun x y => (Ty.co x y : Int)) T0 + 18 * ((k : Int) * T0.length) + 27 * ((k : Int) * k) + 2 * ((k : Int) * g) ≤ 2 * pairs (fun x y => (Ty.co x y : Int)) T + 27 * k := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro T hn
    by_cases ht : Irr T
    · exact ⟨T, [], 0, by simp, rfl, ht, fun g _ => by simp⟩
    -- a triple
    obtain ⟨c, hc, hp⟩ : ∃ c, c < 54 ∧ ∀ p, p < 3 → ∃ x, x ∈ T ∧ cno opt x = c ∧ par opt x = p := by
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
    let x : Nat → Ty 9 := fun p => match p with | 0 => x0 | 1 => x1 | _ => x2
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
      have e1 : pairs (fun x y : Ty 9 => (Ty.co x y : Int)) T = pairs (fun x y : Ty 9 => (Ty.co x y : Int)) (x0 :: x1 :: x2 :: T3) := pairs_perm _ (fun x y => by rw [Ty.co_symm]) p
      have e2 := lsum_S3 x T3
      have e3 : lsum (fun y => (S3 x y : Int)) T3 = lsum (fun y => (S3 x y : Int)) T0 + lsum (fun y => (S3 x y : Int)) R := by rw [lsum_perm _ p1, lsum_append]
      have h5 := hg c x hx
      have h6 : 9 * (R.length : Int) ≤ lsum (fun y => (S3 x y : Int)) R := by
        rw [← lsum_const]; exact lsum_mono fun y _ => by have := hx.nine y; omega
      rw [h1] at h6
      have h7 : (0 : Int) ≤ Ty.co x0 x1 := Int.natCast_nonneg _
      have h8 : (0 : Int) ≤ Ty.co x0 x2 := Int.natCast_nonneg _
      have h9 : (0 : Int) ≤ Ty.co x1 x2 := Int.natCast_nonneg _
      rw [e1]
      simp only [pairs, lsum]
      have e2 : lsum (fun y => (S3 x y : Int)) T3 = lsum (fun y => (Ty.co x0 y : Int)) T3 + (lsum (fun y => (Ty.co x1 y : Int)) T3 + lsum (fun y => (Ty.co x2 y : Int)) T3) := e2
      simp only [Int.natCast_add, Int.natCast_mul, Int.cast_ofNat_Int, Int.add_mul, Int.mul_add, Int.one_mul, Int.mul_one] at h6 ⊢
      omega

/-! ### Lists of types from the short list -/
theorem cover1 : Finite.cover Exact.A1.N Exact.list1 = true := by decide +kernel
/-- the bound for types from the list `F0` -/
theorem bound_F0 (T : List (Ty 9)) (e : Ty 9 → Ent) (he : ∀ y, y ∈ T → ∃ i, (e y, i) ∈ F0) (hco : ∀ y z : Ty 9, Ty.co y z = (e y).cr 9 (e z)) (h7 : 7 ≤ T.length) :
    3 * ((T.length : Int) * T.length) + ((if T.length % 3 = 0 then 0 else 6 : Nat) : Int) ≤ 2 * pairs (fun x y => (Ty.co x y : Int)) T + 9 * T.length := by
  obtain ⟨m7, m8⟩ := Finite.min_costs Exact.par1 (fun x hx => Finite.parts_mem Exact.all1 x hx) cover1
  obtain ⟨S, s1, s2, s3⟩ := Finite.reduce Exact.par1.sym red0 T (fun x y => (Ty.co x y : Int)) e (fun y hy => by obtain ⟨i, h⟩ := he y hy; exact List.mem_map.mpr ⟨_, h, rfl⟩) fun y _ z _ => congrArg Nat.cast (hco y z)
  have h := Finite.bound_all Exact.par1.sym m7 m8 Exact.good1 Exact.cov1a Exact.cov1b Exact.cov1c Exact.q1a Exact.q1b Exact.q1c T.length S s1 h7 s2
  generalize (if T.length % 3 = 0 then 0 else 6 : Nat) = r at *
  have h' : ((3 * (T.length * T.length) + r : Nat) : Int) ≤ ((2 * Finite.cost Exact.A1.D S + 9 * T.length : Nat) : Int) := Int.ofNat_le.mpr h
  simp only [Int.natCast_add, Int.natCast_mul, Int.cast_ofNat_Int] at h'
  omega

/-! ### Lists with one or two other types -/
/-- the costs of the remaining types are lower bounds for the crossings -/
theorem cost_le {a b : Ent × Nat} (ha : a ∈ F0) (hb : b ∈ F0) : Exact.A1.D a.2 b.2 ≤ a.1.cr 9 b.1 := by
  have h := red0
  unfold Finite.red at h
  rw [Bool.and_eq_true, Bool.and_eq_true] at h
  refine allP_sound' (Finite.redP Exact.A1 9) (fun a b => Exact.A1.D a.2 b.2 ≤ a.1.cr 9 b.1) (fun a b h => ?_) (fun a b h => ?_) F0 h.2.2 a ha b hb
  · unfold Finite.redP at h
    rw [Bool.and_eq_true] at h
    have h4 := Nat.le_of_ble_eq_true h.2
    have h5 := crD_eq (m := 9) (by decide) (Nat.le_of_ble_eq_true h.1) (uncode a.1.c) (uncode b.1.c) (fun i _ => uncode_lt _ i) (fun i _ => uncode_lt _ i)
    show _ ≤ crT 9 a.1.d (uncode a.1.c) b.1.d (uncode b.1.c)
    rw [← h5]; exact h4
  · show _ ≤ crT 9 b.1.d (uncode b.1.c) a.1.d (uncode a.1.c)
    rw [Exact.par1.sym, crT_symm]; exact h

/-- a type from the short list outside the first part of the base cluster -/
def Short (e : Ty 9 → Ent) (y : Ty 9) : Prop := ∃ i, (e y, i) ∈ F0 ∧ ¬((e y).d = 0 ∧ (e y).c ∈ base.getD 0 [])
/-- a type from the list `L` -/
def InL (L : List (List NX)) (e : Ty 9 → Ent) (y : Ty 9) (u : NX) : Prop := u ∈ L.getD (e y).d [] ∧ e y = ⟨(e y).d, u.c, []⟩
theorem Short.vec {e : Ty 9 → Ent} {y : Ty 9} (h : Short e y) : ∃ f a, f ∈ F0 ∧ f.1 = e y ∧ a ∈ VA ∧ f.2 = a.i := by
  obtain ⟨i, h1, h2⟩ := h
  have h3 := List.all_eq_true.mp F0_vec _ h1
  rw [Bool.or_eq_true, Bool.and_eq_true, List.any_eq_true, List.any_eq_true] at h3
  rcases h3 with ⟨h3, b, h4, h5⟩ | ⟨a, h3, h4⟩
  · exact absurd ⟨Nat.eq_of_beq_eq_true h3, by rw [← Nat.eq_of_beq_eq_true h5]; exact h4⟩ h2
  · exact ⟨_, a, h1, rfl, h3, Nat.eq_of_beq_eq_true h4⟩

/-- the vectors of the types of a list -/
theorem vectors (e : Ty 9 → Ent) (A : List (Ty 9)) (hA : ∀ y, y ∈ A → Short e y) : ∃ v : Ty 9 → NA, ∀ y, y ∈ A → ∃ f, f ∈ F0 ∧ f.1 = e y ∧ v y ∈ VA ∧ f.2 = (v y).i := by
  have h : ∀ y, ∃ a : NA, y ∈ A → ∃ f, f ∈ F0 ∧ f.1 = e y ∧ a ∈ VA ∧ f.2 = a.i := fun y => by
    by_cases h : y ∈ A
    · obtain ⟨f, a, h1, h2, h3, h4⟩ := (hA y h).vec
      exact ⟨a, fun _ => ⟨f, h1, h2, h3, h4⟩⟩
    · exact ⟨⟨0, 0, 0, 0, []⟩, fun h' => absurd h' h⟩
  exact ⟨fun y => Classical.choose (h y), fun y => Classical.choose_spec (h y)⟩
/-- the quadratic form for the types of a list and further vectors `U` -/
theorem form (e : Ty 9 → Ent) (hco : ∀ y z : Ty 9, Ty.co y z = (e y).cr 9 (e z)) (A : List (Ty 9)) (v : Ty 9 → NA) (hv : ∀ y, y ∈ A → ∃ f, f ∈ F0 ∧ f.1 = e y ∧ v y ∈ VA ∧ f.2 = (v y).i)
    (g : Ty 9 → Int) (U : List (List Int)) (b t : Int) (ht : t + 1 ≤ A.length)
    (hg : ∀ a, a ∈ A → b + dot (one 8) (low 640 (v a).X) (low 640 (v a).X) + 2 * lsum (fun u => dot (one 8) u (low 640 (v a).X)) U ≤ 6 * 65536 + t * ((v a).w : Int) + g a) :
    3 * (65536 * ((A.length : Int) * A.length)) + b * A.length ≤ 2 * (65536 * pairs (fun x y => (Ty.co x y : Int)) A) + lsum g A + 9 * (65536 * A.length) + dsum (dot (one 8)) U := by
  refine near_sum (one 8) A (fun x y => (Ty.co x y : Int)) (fun y => low 640 (v y).X) (fun y => ((v y).w : Int)) g U 65536 b t (fun _ _ => Int.natCast_nonneg _) ht (fun x hx y hy => ?_) hg
  obtain ⟨f, f1, f2, f3, f4⟩ := hv x hx
  obtain ⟨f', g1, g2, g3, g4⟩ := hv y hy
  have h1 := pairA_sound Exact.par1.sym ok_V pairs_V f3 g3
  have h2 := cost_le f1 g1
  rw [f2, g2, ← hco, f4, g4] at h2
  have h1 : 2 * dot (one 8) (low 640 (v x).X) (low 640 (v y).X) + (((v x).w : Int) + ((v y).w + 6 * 65536)) ≤ 2 * 65536 * (Exact.A1.D (v x).i (v y).i : Int) := h1
  have h2 : (Exact.A1.D (v x).i (v y).i : Int) ≤ Ty.co x y := Int.ofNat_le.mpr h2
  omega

/-- crossings of a type of the list `L` with a type of the short list -/
theorem cr_short {e : Ty 9 → Ent} (hco : ∀ y z : Ty 9, Ty.co y z = (e y).cr 9 (e z)) (he : ∀ y, (e y).d < 9) {t : NA → NX → Nat → Nat → Bool} {L : List (List NX)} (h : checkA 9 t VA F0 L = true)
    {x y : Ty 9} {u : NX} (hu : InL L e x u) {a : NA} (hy : ∃ f, f ∈ F0 ∧ f.1 = e y ∧ a ∈ VA ∧ f.2 = a.i) : t a u (dotN a.X u.X) (Ty.co x y) = true := by
  obtain ⟨f, f1, f2, f3, f4⟩ := hy
  have h1 := checkA_sound (by decide) flip9 h f3 f1 f4 (F0_lt f f1) (he x) hu.1
  rw [f2, ← hu.2, ← hco, Ty.co_symm] at h1; exact h1

theorem bound_X (e : Ty 9 → Ent) (hco : ∀ y z : Ty 9, Ty.co y z = (e y).cr 9 (e z)) (he : ∀ y, (e y).d < 9) (x : Ty 9) (A : List (Ty 9)) (hA : ∀ y, y ∈ A → Short e y) {u : NX} (hu : InL XA e x u) (h3 : 3 ≤ A.length) :
    196608 * ((A.length : Int) * A.length) + 32729 * A.length ≤ 131072 * pairs (fun x y => (Ty.co x y : Int)) (x :: A) + 196608 * A.length + 573647 := by
  obtain ⟨v, hv⟩ := vectors e A hA
  have o := okList_sound ok_X hu.1
  have h1 := form e hco A v hv (fun y => 131072 * (Ty.co x y : Int) - 393216) [low 640 u.X] 32729 2 (by omega) fun a ha => by
    obtain ⟨f, f1, f2, f3, f4⟩ := hv a ha
    have h2 := (testX_sound (ok_V _ f3) o.1 (cr_short hco he near_X hu (hv a ha))).1
    have h2 : (32729 : Int) + dot (one 8) (low 640 (v a).X) (low 640 (v a).X) + 2 * dot (one 8) (low 640 u.X) (low 640 (v a).X) ≤ 2 * (v a).w + 2 * 65536 * (Ty.co x a : Int) := h2
    simp only [lsum]; omega
  have h4 : dot (one 8) (low 640 u.X) (low 640 u.X) = (u.n : Int) := (okVec_sound o.1).2.2
  have h5 : (u.n : Int) ≤ 573647 := Int.ofNat_le.mpr o.2
  rw [lsum_sub, lsum_smul, lsum_const] at h1
  simp only [dsum, lsum, h4] at h1
  simp only [pairs]
  omega
theorem bound_Y (e : Ty 9 → Ent) (hco : ∀ y z : Ty 9, Ty.co y z = (e y).cr 9 (e z)) (he : ∀ y, (e y).d < 9) (x : Ty 9) (A : List (Ty 9)) (hA : ∀ y, y ∈ A → Short e y) {u : NX} (hu : InL YA e x u) (h3 : 3 ≤ A.length) :
    196608 * ((A.length : Int) * A.length) + 11045 * A.length ≤ 131072 * pairs (fun x y => (Ty.co x y : Int)) (x :: A) + 196608 * A.length + 434543 := by
  obtain ⟨v, hv⟩ := vectors e A hA
  have o := okList_sound ok_Y hu.1
  have h1 := form e hco A v hv (fun y => 131072 * (Ty.co x y : Int) - 393216) [low 640 u.X] 11045 2 (by omega) fun a ha => by
    obtain ⟨f, f1, f2, f3, f4⟩ := hv a ha
    have h2 := testY_sound (ok_V _ f3) o.1 (cr_short hco he near_Y hu (hv a ha))
    have h2 : (11045 : Int) + dot (one 8) (low 640 (v a).X) (low 640 (v a).X) + 2 * dot (one 8) (low 640 u.X) (low 640 (v a).X) ≤ 2 * (v a).w + 2 * 65536 * (Ty.co x a : Int) := h2
    simp only [lsum]; omega
  have h4 : dot (one 8) (low 640 u.X) (low 640 u.X) = (u.n : Int) := (okVec_sound o.1).2.2
  have h5 : (u.n : Int) ≤ 434543 := Int.ofNat_le.mpr o.2
  rw [lsum_sub, lsum_smul, lsum_const] at h1
  simp only [dsum, lsum, h4] at h1
  simp only [pairs]
  omega
theorem bound_XX (e : Ty 9 → Ent) (hco : ∀ y z : Ty 9, Ty.co y z = (e y).cr 9 (e z)) (he : ∀ y, (e y).d < 9) (x x' : Ty 9) (A : List (Ty 9)) (hA : ∀ y, y ∈ A → Short e y) {u u' : NX} (hu : InL XA e x u) (hu' : InL XA e x' u') (h2 : 2 ≤ A.length) :
    196608 * ((A.length : Int) * A.length) + 196608 * A.length + 76600 * A.length ≤ 131072 * pairs (fun x y => (Ty.co x y : Int)) (x :: x' :: A) + 1162814 := by
  obtain ⟨v, hv⟩ := vectors e A hA
  have o := okList_sound ok_X hu.1
  have o' := okList_sound ok_X hu'.1
  have h1 := form e hco A v hv (fun y => (131072 * (Ty.co x y : Int) - 393216) + (131072 * (Ty.co x' y : Int) - 393216)) [low 640 u.X, low 640 u'.X] 76600 1 (by omega) fun a ha => by
    obtain ⟨f, f1, f2, f3, f4⟩ := hv a ha
    have h2 := (testX_sound (ok_V _ f3) o.1 (cr_short hco he near_X hu (hv a ha))).2
    have h3 := (testX_sound (ok_V _ f3) o'.1 (cr_short hco he near_X hu' (hv a ha))).2
    have h2 : (76600 : Int) + 6 * 65536 + dot (one 8) (low 640 (v a).X) (low 640 (v a).X) + 4 * dot (one 8) (low 640 u.X) (low 640 (v a).X) ≤ (v a).w + 4 * 65536 * (Ty.co x a : Int) := h2
    have h3 : (76600 : Int) + 6 * 65536 + dot (one 8) (low 640 (v a).X) (low 640 (v a).X) + 4 * dot (one 8) (low 640 u'.X) (low 640 (v a).X) ≤ (v a).w + 4 * 65536 * (Ty.co x' a : Int) := h3
    simp only [lsum]; omega
  have h4 := checkXX_sound (by decide) flip9 ok_X near_XX (he x) (he x') hu.1 hu'.1
  rw [← hu.2, ← hu'.2, ← hco] at h4
  have h4 : dot (one 8) (low 640 u.X) (low 640 u.X) + dot (one 8) (low 640 u'.X) (low 640 u'.X) + 2 * dot (one 8) (low 640 u.X) (low 640 u'.X) ≤ 1162814 + 2 * 65536 * (Ty.co x x' : Int) := h4
  rw [lsum_add, lsum_sub, lsum_sub, lsum_smul, lsum_smul, lsum_const] at h1
  simp only [dsum, lsum] at h1
  rw [dot_symm (one 8) (low 640 u'.X) (low 640 u.X)] at h1
  simp only [pairs, lsum]
  omega
end BookCrossing.K9
