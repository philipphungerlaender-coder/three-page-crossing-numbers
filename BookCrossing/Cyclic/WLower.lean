import BookCrossing.Cyclic.WRows
import BookCrossing.Check.Second
/-! The lower bound for drawings that follows from a certificate with weights. -/
namespace BookCrossing.Cyclic
open BookCrossing BookCrossing.Check
open BookCrossing.Num (W upd pack ones pack_add okN sumN sumN_congr)
namespace WC
variable {Q : WC}

/-- the inequality for a pair of page functions -/
def Ineq (Q : WC) (d : Nat) (f f' : Nat → Nat) : Prop := 1 ≤ Q.wp f f' ∧ Q.C.P0 d f f' ≤ Q.M * (Q.wp f f' * (Q.a * (crel Q.C.m d f f' : Int) - Q.l))

/-- general conditions -/
structure Ok (Q : WC) : Prop where
  ho : Q.C.Ok
  hw : Q.OkW

theorem rowOk_congr (d : Nat) {f g : Nat → Nat} (h : ∀ i, i < Q.C.m → f i = g i) (xs : List Nat) (n : Nat) : Q.rowOk d f xs n = Q.rowOk d g xs n := by
  unfold rowOk; rw [crW_congr d (Q.rowR xs) Q.C.m h]
theorem lo3_four (b k : Nat) (f : Nat → Nat) {x1 x2 x3 x4 : Nat} (y1 : f (k + 3) = x1) (y2 : f (k + 2) = x2) (y3 : f (k + 1) = x3) (y4 : f k = x4) (L : List Nat) :
    (lo3 b k x4 (lo3 b (k + 1) x3 (lo3 b (k + 2) x2 (lo3 b (k + 3) x1 L)))).map (fun t => fld3 b k t f) = L.map fun t => fld3 b (k + 4) t f := by
  subst y1; subst y2; subst y3; subst y4
  rw [lo3_eq, lo3_eq, lo3_eq, lo3_eq, List.map_map, List.map_map, List.map_map, List.map_map]
  apply List.map_congr_left; intro t _; rfl
theorem mix_top4 (k : Nat) (f : Nat → Nat) {x1 x2 x3 x4 : Nat} (y1 : f (k + 3) = x1) (y2 : f (k + 2) = x2) (y3 : f (k + 1) = x3) (y4 : f k = x4) (i : Nat) (hi : i < k + 4) :
    mix k f (top4 k x1 x2 x3 x4) i = f i := by
  subst y1; subst y2; subst y3; subst y4
  unfold mix top4 upd
  by_cases h : i < k
  · rw [ite_eq_left h]
  · rw [ite_eq_right h]
    by_cases h0 : i = k
    · rw [ite_eq_left h0, h0]
    rw [ite_eq_right h0]
    by_cases h1 : i = k + 1
    · rw [ite_eq_left h1, h1]
    rw [ite_eq_right h1]
    by_cases h2 : i = k + 2
    · rw [ite_eq_left h2, h2]
    rw [ite_eq_right h2]
    have h3 : i = k + 3 := by omega
    rw [ite_eq_left h3, h3]

theorem look_sub4 {α : Type} {k : Nat} (t : T α (k + 4)) (f : Nat → Nat) {q x1 x2 x3 x4 : Nat} (h1 : f (k + 3) = x1) (h2 : f (k + 2) = x2) (h3 : f (k + 1) = x3) (h4 : f k = x4) :
    look k (sub4 q x1 x2 x3 x4 t) (part f q) = look (k + 4) t (part f q) := by
  subst h1; subst h2; subst h3; subst h4
  unfold sub4
  simp only [← beq_nat]; rfl

/-- soundness of the check -/
theorem check_sound (hQ : Q.Ok) {d x1 x2 x3 x4 : Nat} (hc : Q.cap d = true) (hk : Q.check d x1 x2 x3 x4 = true) (f f' : Nat → Nat)
    (hf : ∀ i, i < Q.C.m → f i < 3) (hf' : ∀ i, i < Q.C.m → f' i < 3) (y1 : f (Q.k + 3) = x1) (y2 : f (Q.k + 2) = x2) (y3 : f (Q.k + 1) = x3) (y4 : f Q.k = x4) : Q.Ineq d f f' := by
  have hc' := cap_sound hc
  have ho := hQ.ho
  have h0 := all3g_sound _ Q.C.b Q.k _ _ _ _ _ hk f fun i hi => hf i (by show i < Q.k + 4; omega)
  have e0 : look Q.k (sub4 0 x1 x2 x3 x4 (Q.C.leaf d 0 1 2)) (part f 0) = look Q.C.m (Q.C.leaf d 0 1 2) (part f 0) := look_sub4 (α := Nat) (k := Q.k) (Q.C.leaf d 0 1 2) f y1 y2 y3 y4
  have e1 : look Q.k (sub4 1 x1 x2 x3 x4 (Q.C.leaf d 1 0 2)) (part f 1) = look Q.C.m (Q.C.leaf d 1 0 2) (part f 1) := look_sub4 (α := Nat) (k := Q.k) (Q.C.leaf d 1 0 2) f y1 y2 y3 y4
  have e2 : look Q.k (sub4 2 x1 x2 x3 x4 (Q.C.leaf d 2 0 1)) (part f 2) = look Q.C.m (Q.C.leaf d 2 0 1) (part f 2) := look_sub4 (α := Nat) (k := Q.k) (Q.C.leaf d 2 0 1) f y1 y2 y3 y4
  have h1 : Q.rowOk d (mix Q.k f (top4 Q.k x1 x2 x3 x4)) ((lo3 Q.C.b Q.k x4 (lo3 Q.C.b (Q.k + 1) x3 (lo3 Q.C.b (Q.k + 2) x2 (lo3 Q.C.b (Q.k + 3) x1 (Q.wt :: Q.gs.map Prod.snd))))).map fun t => fld3 Q.C.b Q.k t f)
      (Nat.add (look Q.k (sub4 0 x1 x2 x3 x4 (Q.C.leaf d 0 1 2)) (part f 0)) (Nat.add (look Q.k (sub4 1 x1 x2 x3 x4 (Q.C.leaf d 1 0 2)) (part f 1))
        (Nat.add (look Q.k (sub4 2 x1 x2 x3 x4 (Q.C.leaf d 2 0 1)) (part f 2)) (Q.C.stat d)))) = true := h0
  rw [lo3_four _ _ f y1 y2 y3 y4, rowOk_congr d (mix_top4 Q.k f y1 y2 y3 y4), e0, e1, e2] at h1
  rw [CC.leaf_eq ho hc'.c0 _ (by decide) (by decide) (by decide), CC.leaf_eq ho hc'.c0 _ (by decide) (by decide) (by decide), CC.leaf_eq ho hc'.c0 _ (by decide) (by decide) (by decide), CC.stat_eq ho hc'.c0] at h1
  have e : Nat.add (pack Q.C.b Q.C.m fun f' => Q.C.dL d f f' 0 1 2) (Nat.add (pack Q.C.b Q.C.m fun f' => Q.C.dL d f f' 1 0 2) (Nat.add (pack Q.C.b Q.C.m fun f' => Q.C.dL d f f' 2 0 1) (pack Q.C.b Q.C.m (Q.C.dN d)))) = pack Q.C.b Q.C.m (Q.C.D d f) := by
    unfold CC.D; rw [pack_add, pack_add, pack_add]; rfl
  have h2 : Q.rowOk d f (Q.ens f) (pack Q.C.b Q.C.m (Q.C.D d f)) = true := by rw [← e]; exact h1
  exact row_sound ho hQ.hw hc' f hf h2 f' hf'

/-! ### Permutations of the pages -/
theorem swp_zero : swp 0 = swA := by
  funext x; match x with
  | 0 | 1 | _ + 2 => simp [swp, swA]
theorem swp_one : swp 1 = swB := by
  funext x; match x with
  | 0 | 1 | 2 | _ + 3 => simp [swp, swB]
theorem inv_sound (hw : Q.OkW) {p : Nat} (hp : p < 2) (h : Q.inv p = true) {f f' : Nat → Nat} (hf : ∀ i, i < Q.C.m → f i < 3) (hf' : ∀ i, i < Q.C.m → f' i < 3) :
    Q.wp (fun i => swp p (f i)) (fun i => swp p (f' i)) = Q.wp f f' := by
  have h' : (Nat.beq (permN Q.C.b Q.C.m p Q.wt Q.C.m) Q.wt && Q.gs.all fun t => Nat.beq (permN Q.C.b Q.C.m p t.2 Q.C.m) t.2) = true := h
  rw [Bool.and_eq_true, List.all_eq_true] at h'
  have h1 : ∀ g : Nat → Nat, (∀ i, i < Q.C.m → g i < 3) → Q.w (fun i => swp p (g i)) = Q.w g := fun g hg => by
    show ((fld3 Q.C.b Q.C.m Q.wt fun i => swp p (g i) : Nat) : Int) = (fld3 Q.C.b Q.C.m Q.wt g : Int)
    rw [permN_sound hp hw.wt h'.1 g hg]
  have h2 : ∀ t, t ∈ Q.gs → ∀ g : Nat → Nat, (∀ i, i < Q.C.m → g i < 3) → Q.gv t (fun i => swp p (g i)) = Q.gv t g := fun t ht g hg => by
    show ((fld3 Q.C.b Q.C.m t.2 fun i => swp p (g i) : Nat) : Int) - t.1 = (fld3 Q.C.b Q.C.m t.2 g : Int) - t.1
    rw [permN_sound hp (hw.gs t ht) (h'.2 t ht) g hg]
  unfold wp
  rw [h1 f hf, h1 f' hf', lsum_congr fun t ht => by rw [h2 t ht f hf, h2 t ht f' hf']]
theorem ineq_swA (hw : Q.OkW) (hi : Q.inv 0 = true) {d : Nat} {f f' : Nat → Nat} (hf : ∀ i, i < Q.C.m → f i < 3) (hf' : ∀ i, i < Q.C.m → f' i < 3) (h : Q.Ineq d (fun i => swA (f i)) (fun i => swA (f' i))) : Q.Ineq d f f' := by
  unfold Ineq CC.P0 at h ⊢
  rw [← swp_zero, inv_sound hw (by decide) hi hf hf', swp_zero, crel_perm d swA swA_inj hf hf', lsum_ext (formT_swA hf hf'), lsum_ext (formS_swA hf hf')] at h
  exact h
theorem ineq_swB (hw : Q.OkW) (hi : Q.inv 1 = true) {d : Nat} {f f' : Nat → Nat} (hf : ∀ i, i < Q.C.m → f i < 3) (hf' : ∀ i, i < Q.C.m → f' i < 3) (h : Q.Ineq d (fun i => swB (f i)) (fun i => swB (f' i))) : Q.Ineq d f f' := by
  unfold Ineq CC.P0 at h ⊢
  rw [← swp_one, inv_sound hw (by decide) hi hf hf', swp_one, crel_perm d swB swB_inj hf hf', lsum_ext (formT_swB hf hf'), lsum_ext (formS_swB hf hf')] at h
  exact h

/-- the checks that are needed for the distance `d` -/
def Checks (Q : WC) (d : Nat) : Prop :=
  Q.check d 0 0 0 0 = true ∧
  Q.check d 0 0 0 1 = true ∧
  Q.check d 0 0 1 0 = true ∧
  Q.check d 0 0 1 1 = true ∧
  Q.check d 0 0 1 2 = true ∧
  Q.check d 0 1 0 0 = true ∧
  Q.check d 0 1 0 1 = true ∧
  Q.check d 0 1 0 2 = true ∧
  Q.check d 0 1 1 0 = true ∧
  Q.check d 0 1 1 1 = true ∧
  Q.check d 0 1 1 2 = true ∧
  Q.check d 0 1 2 0 = true ∧
  Q.check d 0 1 2 1 = true ∧
  Q.check d 0 1 2 2 = true

theorem ineq_all (hQ : Q.Ok) (iA : Q.inv 0 = true) (iB : Q.inv 1 = true) {d : Nat} (hc : Q.cap d = true) (hk : Q.Checks d) (f f' : Nat → Nat)
    (hf : ∀ i, i < Q.C.m → f i < 3) (hf' : ∀ i, i < Q.C.m → f' i < 3) : Q.Ineq d f f' := by
  obtain ⟨k0000, k0001, k0010, k0011, k0012, k0100, k0101, k0102, k0110, k0111, k0112, k0120, k0121, k0122⟩ := hk
  have three : ∀ x, x < 3 → x = 0 ∨ x = 1 ∨ x = 2 := by omega
  have m0 : Q.k < Q.C.m := by show Q.k < Q.k + 4; omega
  have m1 : Q.k + 1 < Q.C.m := by show Q.k + 1 < Q.k + 4; omega
  have m2 : Q.k + 2 < Q.C.m := by show Q.k + 2 < Q.k + 4; omega
  have m3 : Q.k + 3 < Q.C.m := by show Q.k + 3 < Q.k + 4; omega
  -- the last values are 0, 1
  have s1 : ∀ f f' : Nat → Nat, (∀ i, i < Q.C.m → f i < 3) → (∀ i, i < Q.C.m → f' i < 3) → f (Q.k + 3) = 0 → f (Q.k + 2) = 1 → Q.Ineq d f f' := by
    intro f f' hf hf' h1 h2
    rcases three _ (hf _ m1) with h3 | h3 | h3 <;> rcases three _ (hf _ m0) with h4 | h4 | h4
    · exact check_sound hQ hc k0100 f f' hf hf' h1 h2 h3 h4
    · exact check_sound hQ hc k0101 f f' hf hf' h1 h2 h3 h4
    · exact check_sound hQ hc k0102 f f' hf hf' h1 h2 h3 h4
    · exact check_sound hQ hc k0110 f f' hf hf' h1 h2 h3 h4
    · exact check_sound hQ hc k0111 f f' hf hf' h1 h2 h3 h4
    · exact check_sound hQ hc k0112 f f' hf hf' h1 h2 h3 h4
    · exact check_sound hQ hc k0120 f f' hf hf' h1 h2 h3 h4
    · exact check_sound hQ hc k0121 f f' hf hf' h1 h2 h3 h4
    · exact check_sound hQ hc k0122 f f' hf hf' h1 h2 h3 h4
  -- the last values are 0, 0, 1
  have s2 : ∀ f f' : Nat → Nat, (∀ i, i < Q.C.m → f i < 3) → (∀ i, i < Q.C.m → f' i < 3) → f (Q.k + 3) = 0 → f (Q.k + 2) = 0 → f (Q.k + 1) = 1 → Q.Ineq d f f' := by
    intro f f' hf hf' h1 h2 h3
    rcases three _ (hf _ m0) with h4 | h4 | h4
    · exact check_sound hQ hc k0010 f f' hf hf' h1 h2 h3 h4
    · exact check_sound hQ hc k0011 f f' hf hf' h1 h2 h3 h4
    · exact check_sound hQ hc k0012 f f' hf hf' h1 h2 h3 h4
  -- the last value is 0
  have s3 : ∀ f f' : Nat → Nat, (∀ i, i < Q.C.m → f i < 3) → (∀ i, i < Q.C.m → f' i < 3) → f (Q.k + 3) = 0 → Q.Ineq d f f' := by
    intro f f' hf hf' h1
    have g : ∀ i, i < Q.C.m → swB (f i) < 3 := fun i hi => swB_lt (hf i hi)
    have g' : ∀ i, i < Q.C.m → swB (f' i) < 3 := fun i hi => swB_lt (hf' i hi)
    have b1 : swB (f (Q.k + 3)) = 0 := by rw [h1]; rfl
    rcases three _ (hf _ m2) with h2 | h2 | h2
    · have b2 : swB (f (Q.k + 2)) = 0 := by rw [h2]; rfl
      rcases three _ (hf _ m1) with h3 | h3 | h3
      · have b3 : swB (f (Q.k + 1)) = 0 := by rw [h3]; rfl
        rcases three _ (hf _ m0) with h4 | h4 | h4
        · exact check_sound hQ hc k0000 f f' hf hf' h1 h2 h3 h4
        · exact check_sound hQ hc k0001 f f' hf hf' h1 h2 h3 h4
        · have b4 : swB (f Q.k) = 1 := by rw [h4]; rfl
          exact ineq_swB hQ.hw iB hf hf' (check_sound hQ hc k0001 _ _ g g' b1 b2 b3 b4)
      · exact s2 f f' hf hf' h1 h2 h3
      · have b3 : swB (f (Q.k + 1)) = 1 := by rw [h3]; rfl
        exact ineq_swB hQ.hw iB hf hf' (s2 _ _ g g' b1 b2 b3)
    · exact s1 f f' hf hf' h1 h2
    · have b2 : swB (f (Q.k + 2)) = 1 := by rw [h2]; rfl
      exact ineq_swB hQ.hw iB hf hf' (s1 _ _ g g' b1 b2)
  have s4 : ∀ f f' : Nat → Nat, (∀ i, i < Q.C.m → f i < 3) → (∀ i, i < Q.C.m → f' i < 3) → f (Q.k + 3) = 1 → Q.Ineq d f f' := by
    intro f f' hf hf' h1
    refine ineq_swA hQ.hw iA hf hf' (s3 _ _ (fun i hi => swA_lt (hf i hi)) (fun i hi => swA_lt (hf' i hi)) ?_)
    show swA (f (Q.k + 3)) = 0; rw [h1]; rfl
  rcases three _ (hf _ m3) with h1 | h1 | h1
  · exact s3 f f' hf hf' h1
  · exact s4 f f' hf hf' h1
  · refine ineq_swB hQ.hw iB hf hf' (s4 _ _ (fun i hi => swB_lt (hf i hi)) (fun i hi => swB_lt (hf' i hi)) ?_)
    show swB (f (Q.k + 3)) = 1; rw [h1]; rfl

/-! ### All pairs of types -/
theorem wp_symm (f f' : Nat → Nat) : Q.wp f f' = Q.wp f' f := by
  unfold wp
  rw [lsum_ext fun t => Int.mul_comm (Q.gv t f) (Q.gv t f')]; omega
/-- weight of a pair of types -/
noncomputable def wT (Q : WC) (x y : Ty Q.C.m) : Int := Q.wp (rel x) (rel y)

theorem all_pairs (hQ : Q.Ok) (iA : Q.inv 0 = true) (iB : Q.inv 1 = true) (hG : Geo Q.C.m) (H : ∀ d, 2 * d ≤ Q.C.m → Q.cap d = true ∧ Q.Checks d) (x y : Ty Q.C.m) :
    1 ≤ Q.wT x y ∧ Q.C.P x y ≤ Q.M * (Q.wT x y * (Q.a * (Ty.co x y : Int) - Q.l)) := by
  have base : ∀ x y : Ty Q.C.m, 2 * dist x y ≤ Q.C.m → 1 ≤ Q.wT x y ∧ Q.C.P x y ≤ Q.M * (Q.wT x y * (Q.a * (crel Q.C.m (dist x y) (rel x) (rel y) : Int) - Q.l)) := by
    intro x y h
    obtain ⟨hc, hk⟩ := H _ h
    rw [CC.P_eq]
    exact ineq_all hQ iA iB hc hk (rel x) (rel y) (rel_lt x) (rel_lt y)
  have symW : ∀ x y : Ty Q.C.m, Q.wT x y = Q.wT y x := fun x y => wp_symm _ _
  by_cases h0 : dist x y = 0
  · have h1 := base x y (by omega)
    have h2 := base y x (by rw [dist_symm0 x y h0]; omega)
    rw [dist_symm0 x y h0, CC.P_symm y x, symW y x] at h2
    rw [h0] at h1
    rw [co_rel0 hG x y h0]
    rcases Nat.le_total (crel Q.C.m 0 (rel x) (rel y)) (crel Q.C.m 0 (rel y) (rel x)) with h3 | h3
    · rw [Nat.min_eq_left h3]; exact h1
    · rw [Nat.min_eq_right h3]; exact h2
  · by_cases h1 : 2 * dist x y ≤ Q.C.m
    · rw [co_rel hG x y h0]; exact base x y h1
    · have h2 := dist_symm x y h0
      have h3 := dist_lt x y
      have h4 : dist y x ≠ 0 := by omega
      rw [Ty.co_symm, co_rel hG y x h4, CC.P_symm x y, symW x y]
      exact base y x (by omega)

theorem gsum_map (f f' : Nat → Nat) (x y : Ty Q.C.m) (hx : rel x = f) (hy : rel y = f') : ∀ L : List (Nat × Nat),
    gsum (L.map fun t => ((1 : Nat), fun x : Ty Q.C.m => Q.gv t (rel x))) x y = lsum (fun t => Q.gv t f * Q.gv t f') L
  | [] => rfl
  | t :: L => by
    have ih := gsum_map f f' x y hx hy L
    show ((1 : Nat) : Int) * (Q.gv t (rel x) * Q.gv t (rel y)) + gsum (L.map _) x y = Q.gv t f * Q.gv t f' + lsum _ L
    rw [ih, hx, hy]; simp

/-- the functions of second order are bounded -/
theorem exists_B (hQ : Q.Ok) : ∃ B : Nat, 0 < B ∧ ∀ p, p ∈ (Q.gs.map fun t => ((1 : Nat), fun x : Ty Q.C.m => Q.gv t (rel x))) → ∀ x, -(B : Int) ≤ p.2 x ∧ p.2 x ≤ B := by
  have hB : ∀ L : List (Nat × Nat), ∃ B : Nat, 0 < B ∧ ∀ t, t ∈ L → t.1 ≤ B := by
    intro L
    induction L with
    | nil => exact ⟨1, by decide, fun t ht => absurd ht (by simp)⟩
    | cons t L ih =>
      obtain ⟨B, h1, h2⟩ := ih
      refine ⟨B + t.1, by omega, fun u hu => ?_⟩
      rcases List.mem_cons.mp hu with h | h
      · subst h; omega
      · have := h2 u h; omega
  obtain ⟨B, hB0, hB1⟩ := hB Q.gs
  refine ⟨B, hB0, fun p hp x => ?_⟩
  rw [List.mem_map] at hp
  obtain ⟨t, ht, e⟩ := hp
  have g1 := hQ.hw.go t ht (rel x); have g2 := hB1 t ht
  subst e
  show -(B : Int) ≤ (Q.en t.2 (rel x) : Int) - t.1 ∧ (Q.en t.2 (rel x) : Int) - t.1 ≤ B
  omega

/-- `l n² ≤ a ∑ crossings` for every list of `n` types; the sum runs over all ordered pairs, `s` bounds the self-crossing numbers. -/
theorem weighted_all (Q : WC) (s : Nat) (hQ : Q.Ok) (iA : Q.inv 0 = true) (iB : Q.inv 1 = true) (hG : Geo Q.C.m) (ha : 0 < Q.a) (hμ : 0 < Q.M)
    (H : ∀ d, 2 * d ≤ Q.C.m → Q.cap d = true ∧ Q.Checks d) (hself : ∀ x : Ty Q.C.m, Ty.co x x ≤ s) (T : List (Ty Q.C.m)) :
    (Q.l : Int) * (T.length * T.length) ≤ Q.a * dsum (fun x y => (Ty.co x y : Int)) T := by
  have hp := all_pairs hQ iA iB hG H
  obtain ⟨B, hB0, hB1⟩ := exists_B hQ
  exact second_bound (fun x y : Ty Q.C.m => (Ty.co x y : Int)) (fun x y => by rw [Ty.co_symm]) (fun _ _ => Int.natCast_nonneg _) s (fun x => by have := hself x; omega) (Int.natCast_nonneg _)
    Q.a Q.l (by omega) (fun x => Q.w (rel x)) Q.wm (fun x => ⟨Int.natCast_nonneg _, by have := hQ.hw.wm (rel x); unfold w; omega⟩)
    (Q.gs.map fun t => ((1 : Nat), fun x : Ty Q.C.m => Q.gv t (rel x))) B (by omega) hB1
    (fun x y => by rw [gsum_map (rel x) (rel y) x y rfl rfl]; exact (hp x y).1)
    (fun T => by
      have e : (fun x y : Ty Q.C.m => (Q.w (rel x) + Q.w (rel y) - gsum (Q.gs.map fun t => ((1 : Nat), fun x : Ty Q.C.m => Q.gv t (rel x))) x y) * ((Q.a : Int) * (Ty.co x y : Int) - Q.l))
          = fun x y => Q.wT x y * (Q.a * (Ty.co x y : Int) - Q.l) := by
        funext x y; rw [gsum_map (rel x) (rel y) x y rfl rfl]; rfl
      rw [e]
      have k1 := dsum_mono (L := T) fun x _ y _ => (hp x y).2
      rw [dsum_smul] at k1
      have k2 := CC.dsum_P (C := Q.C) T
      have k3 : 0 ≤ (Q.M : Int) * dsum (fun x y : Ty Q.C.m => Q.wT x y * (Q.a * (Ty.co x y : Int) - Q.l)) T := Int.le_trans k2 k1
      rcases Int.lt_or_le (dsum (fun x y : Ty Q.C.m => Q.wT x y * (Q.a * (Ty.co x y : Int) - Q.l)) T) 0 with k4 | k4
      · have := Int.mul_neg_of_pos_of_neg (show (0 : Int) < Q.M by omega) k4; omega
      · exact k4) T

/-- `l n² ≤ 2 a c + a s n` for every drawing with `c` crossings; `s` bounds the self-crossing numbers. -/
theorem weighted_lower (Q : WC) (s : Nat) (hQ : Q.Ok) (iA : Q.inv 0 = true) (iB : Q.inv 1 = true) (hG : Geo Q.C.m) (ha : 0 < Q.a) (hμ : 0 < Q.M)
    (H : ∀ d, 2 * d ≤ Q.C.m → Q.cap d = true ∧ Q.Checks d) (hs : ∀ g : Fin Q.C.m, selfMax Q.C.m g.val ≤ s)
    (n : Nat) (D : BookDrawing Q.C.m n 3) : Q.l * (n * n) ≤ 2 * Q.a * crossings D + Q.a * s * n := by
  have hm : 0 < Q.C.m := by show 0 < Q.k + 4; omega
  have hself : ∀ x : Ty Q.C.m, Ty.co x x ≤ s := fun x => Nat.le_trans (co_self_le x) (hs x.g)
  obtain ⟨T, h1, h2⟩ := exists_types hm s hself n D
  have h3 := weighted_all Q s hQ iA iB hG ha hμ H hself T
  rw [h1] at h3
  have h4 := Int.mul_le_mul_of_nonneg_left h2 (Int.natCast_nonneg Q.a)
  have h5 := Int.le_trans h3 h4
  have h7 : ((Q.l * (n * n) : Nat) : Int) ≤ ((2 * Q.a * crossings D + Q.a * s * n : Nat) : Int) := by
    simp only [Int.natCast_mul, Int.natCast_add]
    have e : (Q.a : Int) * (2 * crossings D + s * n) = 2 * Q.a * crossings D + Q.a * s * n := by grind
    rw [e] at h5; exact h5
  exact Int.ofNat_le.mp h7
end WC
end BookCrossing.Cyclic
