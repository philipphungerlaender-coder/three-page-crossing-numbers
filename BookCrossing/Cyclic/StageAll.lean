import BookCrossing.Cyclic.Stage
import BookCrossing.Cyclic.Compact
/-!
Bounds for lists of a fixed length that miss a part of every cluster. They follow from a certificate for all types whose constants are larger for pairs with one or two types outside of a given set.
`sep_all'` is a bound for all lists, and `sep_bound` is a better bound for lists that contain a type outside of the set.
-/
namespace BookCrossing.Cyclic
open BookCrossing BookCrossing.Check
open BookCrossing.Num (ones okN pack pack_const Local)

theorem pairs_map {ι κ : Type} (F : κ → κ → Int) (f : ι → κ) : ∀ L : List ι, pairs F (L.map f) = pairs (fun a b => F (f a) (f b)) L
  | [] => rfl
  | a :: L => by simp only [List.map_cons, pairs]; rw [lsum_map, pairs_map F f L]

namespace FC
variable {C : FC} {KA KB : List Nat}

/-! ### Cover and diagonal -/
/-- number with the bits at the elements of a list -/
noncomputable def bitL (L : List Nat) : Nat := List.rec (motive := fun _ => Nat) 0 (fun c _ ih => Nat.lor (Nat.pow 2 c) ih) L
theorem bitL_sound {c : Nat} : ∀ {L : List Nat}, Nat.testBit (bitL L) c = true → c ∈ L
  | [], h => by
    have h' : Nat.testBit 0 c = true := h
    rw [Nat.zero_testBit] at h'; exact absurd h' (by decide)
  | a :: L, h => by
    have h' : Nat.testBit (2 ^ a ||| bitL L) c = true := h
    rw [Nat.testBit_or, Bool.or_eq_true] at h'
    rcases h' with h1 | h1
    · rw [Nat.testBit_two_pow] at h1
      rw [← of_decide_eq_true h1]; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (bitL_sound h1)
/-- the bits of `X`, and the bits at the page functions that are mapped to them if the pages `0` and `q` are exchanged -/
noncomputable def covS (d q X : Nat) : Nat := Nat.lor X (swp 1 d q (Nat.land X (ones 1 d)))
theorem testBit_dig (d Y : Nat) (f : Nat → Nat) (hf : ∀ i, i < d → f i < 3) : Nat.testBit Y (code d f) = Nat.testBit (dig 1 d Y f) 0 := by
  rw [dig_eq 1 d Y f hf, Nat.one_mul, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow, Nat.zero_add]; rfl
theorem covS_sound {d q : Nat} (hq : 0 < q) (hq3 : q < 3) {X : Nat} {f : Nat → Nat} (hf : ∀ i, i < d → f i < 3) (h : Nat.testBit (covS d q X) (code d f) = true) :
    Nat.testBit X (code d f) = true ∨ Nat.testBit X (code d fun i => tr q (f i)) = true := by
  have h' : Nat.testBit (X ||| swp 1 d q (X &&& ones 1 d)) (code d f) = true := h
  rw [Nat.testBit_or, Bool.or_eq_true] at h'
  rcases h' with h1 | h1
  · exact .inl h1
  · right
    have hl : Local d fun f => dig 1 d X f % 2 ^ 1 := fun f f' e => by
      show dig 1 d X f % 2 ^ 1 = dig 1 d X f' % 2 ^ 1
      rw [dig_congr 1 d X f f' e]
    have hF : ∀ f, dig 1 d X f % 2 ^ 1 < 2 ^ 1 := fun f => Nat.mod_lt _ (by decide)
    have hY : X &&& ones 1 d = pack 1 d fun f => dig 1 d X f % 2 ^ 1 := by
      have h2 := land_dig (Nat.le_refl 1) d X
      rwa [show (2 ^ 1 - 1) * ones 1 d = ones 1 d from Nat.one_mul _] at h2
    rw [hY, swp_eq 1 hq hq3 _ hl hF, testBit_dig d _ f hf, dig_pack 1 d _ (local_tr q hl) (fun f => hF _) f hf, Nat.testBit_mod_two_pow] at h1
    rw [testBit_dig d X _ fun i hi => tr_lt hq3 (hf i hi)]
    simpa using h1
/-- every page function can be mapped to an element of `R` by a permutation of the pages -/
noncomputable def coverT (C : FC) (R : List Nat) : Bool :=
  force (covS C.m 1 (bitL R)) fun X => force (covS C.m 2 X) fun Y => Nat.beq (Nat.land (covS C.m 1 Y) (ones 1 C.m)) (ones 1 C.m)
theorem cover_sound {R : List Nat} (h : coverT C R = true) (x : Ty C.m) : ∃ w, code C.m (rel (pm w x)) ∈ R := by
  unfold coverT at h
  rw [force_eq, force_eq] at h
  have h1 := Nat.eq_of_beq_eq_true h
  have p1 : ∀ X, (∀ f : Nat → Nat, (∀ i, i < C.m → f i < 3) → Nat.testBit X (code C.m f) = true → ∃ w, code C.m (fun i => act w (f i)) ∈ R) →
      ∀ f : Nat → Nat, (∀ i, i < C.m → f i < 3) → Nat.testBit (covS C.m 1 X) (code C.m f) = true → ∃ w, code C.m (fun i => act w (f i)) ∈ R := fun X hX f hf h2 => by
    rcases covS_sound (by decide) (by decide) hf h2 with h3 | h3
    · exact hX f hf h3
    · obtain ⟨w, h4⟩ := hX _ (fun i hi => tr_lt (by decide) (hf i hi)) h3
      refine ⟨true :: w, ?_⟩
      have e : (fun i => act (true :: w) (f i)) = fun i => act w (tr 1 (f i)) := funext fun i => by rw [← swA_tr]; rfl
      rw [e]; exact h4
  have p2 : ∀ X, (∀ f : Nat → Nat, (∀ i, i < C.m → f i < 3) → Nat.testBit X (code C.m f) = true → ∃ w, code C.m (fun i => act w (f i)) ∈ R) →
      ∀ f : Nat → Nat, (∀ i, i < C.m → f i < 3) → Nat.testBit (covS C.m 2 X) (code C.m f) = true → ∃ w, code C.m (fun i => act w (f i)) ∈ R := fun X hX f hf h2 => by
    rcases covS_sound (by decide) (by decide) hf h2 with h3 | h3
    · exact hX f hf h3
    · obtain ⟨w, h4⟩ := hX _ (fun i hi => tr_lt (by decide) (hf i hi)) h3
      refine ⟨true :: false :: true :: w, ?_⟩
      have key : ∀ z, z < 3 → swA (swB (swA z)) = tr 2 z := by decide
      have e : code C.m (fun i => act (true :: false :: true :: w) (f i)) = code C.m (fun i => act w (tr 2 (f i))) := code_congr fun i hi => by rw [← key _ (hf i hi)]; rfl
      rw [e]; exact h4
  have h2 : Nat.testBit (covS C.m 1 (covS C.m 2 (covS C.m 1 (bitL R)))) (code C.m (rel x)) = true := by
    have h3 := congrArg (fun y => Nat.testBit y (code C.m (rel x))) h1
    have h4 : Nat.testBit (ones 1 C.m) (code C.m (rel x)) = true := by
      have e : ones 1 C.m = pack 1 C.m fun _ => 1 := by rw [pack_const, Nat.one_mul]
      rw [testBit_dig C.m _ _ (rel_lt x), e, dig_pack 1 C.m (fun _ => 1) (fun _ _ _ => rfl) (fun _ => by decide) _ (rel_lt x)]; rfl
    have h5 : (Nat.testBit (covS C.m 1 (covS C.m 2 (covS C.m 1 (bitL R)))) (code C.m (rel x)) && Nat.testBit (ones 1 C.m) (code C.m (rel x))) = Nat.testBit (ones 1 C.m) (code C.m (rel x)) := by
      rw [← Nat.testBit_and]; exact h3
    rw [h4, Bool.and_true] at h5; exact h5
  obtain ⟨w, h3⟩ := p1 _ (p2 _ (p1 _ fun f _ h => ⟨[], bitL_sound h⟩)) (rel x) (rel_lt x) h2
  exact ⟨w, by rw [rel_pm]; exact h3⟩
noncomputable def diagT (C : FC) (R : List Nat) : Bool := allL (fun c => C.dg (bif C.isO c then C.mu else 0) c) R
theorem Om_self (ho : ∀ e, e ∈ C.opt → e.g < C.m ∧ e.k < 6) (x : Ty C.m) : Om C x x = if C.isO (code C.m (rel x)) = true then 1 else 0 := by
  unfold Om wcl
  cases h2 : get C.opt (code C.m (rel x)) with
  | none =>
    rw [ite_eq_right (by rw [cno_none h2]; omega)]
    rw [ite_eq_right]
    intro h3
    unfold isO at h3
    rw [List.any_eq_true] at h3
    obtain ⟨e, h4, h5⟩ := h3
    obtain ⟨e', h6⟩ := get_of_mem (List.mem_map.mpr ⟨e, h4, Nat.eq_of_beq_eq_true h5⟩)
    rw [h2] at h6; exact absurd h6 (by simp)
  | some e =>
    obtain ⟨k1, _⟩ := cno_some h2
    obtain ⟨h4, h5⟩ := get_some h2
    obtain ⟨g1, l1⟩ := ho e h4
    have hx := x.g.isLt
    have t1 : (x.g.val + C.m - e.g) % C.m < C.m := Nat.mod_lt _ (by omega)
    rw [ite_eq_left (by rw [k1]; omega), ite_eq_left rfl, ite_eq_left]
    exact List.any_eq_true.mpr ⟨e, h4, by rw [h5]; exact Nat.beq_refl _⟩
theorem diag_sound (h : C.Facts) (hK : cluT C.opt C.m KA KB = true) {R : List Nat} (hc : coverT C R = true) (hd : diagT C R = true) (x : Ty C.m) :
    P C x x + C.mu * Om C x x ≤ qq C x := by
  obtain ⟨w, h1⟩ := cover_sound hc x
  · have h2 := dg_sound h.cap (rel_lt (pm w x)) (allL_sound hd _ h1)
    rw [← P_pm w x x, ← Om_pm h hK w x x, ← qq_pm h w x, P_eq, Om_self h.opt]
    have e0 : dist (pm w x) (pm w x) = 0 := by unfold dist; rw [ite_eq_left (Nat.le_refl _)]; omega
    rw [e0]
    unfold qq
    cases h3 : C.isO (code C.m (rel (pm w x))) with
    | true => rw [h3] at h2; rw [ite_eq_left rfl, Int.mul_one]; exact h2
    | false => rw [h3] at h2; rw [ite_eq_right (by decide), Int.mul_zero]; exact h2
theorem om_nonneg (hP : ∀ e, e ∈ C.opt → e.p < 3) {T : List (Ty C.m)} (h : MissL C.opt T) : 0 ≤ dsum (Om C) T := dsum_wcl _ _ T (6 * C.m) fun c hc => by
  obtain ⟨p, hp, hq⟩ := h c hc
  refine ⟨p, hp, fun x hx e => ⟨hq x hx e, ?_⟩⟩
  have e : cno C.opt x = c := e
  show par C.opt x < 3
  cases h1 : get C.opt (code C.m (rel x)) with
  | none => rw [cno_none h1] at e; omega
  | some e' => rw [(cno_some h1).2]; exact hP e' (get_some h1).1

/-! ### Types outside of the set -/
/-- `n` times the average of the slack sums is at most this number if the list has at most `B` crossings -/
def W (C : FC) (n : Nat) (B : Int) (s : Nat × Nat × Nat) : Int := 2 * (s.1 * (C.M * B)) - s.1 * (s.2.2 * ((n : Int) * n - n))
/-- the number of crossings is given by the distance from the first type to the second type -/
def Half (x y : Ty C.m) : Prop := 2 * dist x y ≤ C.m ∧ Ty.co x y = crel C.m (dist x y) (rel x) (rel y)
theorem half_or (hG : Geo C.m) (x y : Ty C.m) : Half x y ∨ Half y x := by
  have l := dist_lt x y
  by_cases h : dist x y = 0
  · have h' := dist_symm0 x y h
    rcases Nat.le_total (crel C.m 0 (rel x) (rel y)) (crel C.m 0 (rel y) (rel x)) with h3 | h3
    · left; exact ⟨by omega, by rw [co_rel0 hG x y h, Nat.min_eq_left h3, h]⟩
    · right; exact ⟨by omega, by rw [co_rel0 hG y x h', Nat.min_eq_left h3, h']⟩
  · have h' := dist_symm x y h
    by_cases c : 2 * dist x y ≤ C.m
    · left; exact ⟨c, co_rel hG x y h⟩
    · right; exact ⟨by omega, co_rel hG y x (by omega)⟩
theorem half_pm (hG : Geo C.m) (w : List Bool) {x y : Ty C.m} (h : Half x y) : Half (pm w x) (pm w y) :=
  ⟨h.1, by rw [co_pm hG, rel_pm, rel_pm, dist_pm, crel_act w _ (rel_lt x) (rel_lt y)]; exact h.2⟩
theorem half_Sl (ho : ∀ e, e ∈ C.opt → e.g < C.m ∧ e.k < 6) (s : Nat × Nat × Nat) {x y : Ty C.m} (h : Half x y) :
    Sl C s x y = C.sl s (dist x y) (rel x) (rel y) ((sgn C.opt C.m (dist x y) (code C.m (rel x)) (code C.m (rel y)) : Int) - 1) := by
  unfold Sl sl Om
  rw [wcl_sgn ho, h.2, P_eq]; rfl
/-- For every triple of `S` the first inequality holds for two types of the set, the second one for a type of the set and a type outside, the third one for two types outside. -/
noncomputable def sepT (C : FC) (S : List ((Nat × Nat × Nat) × (Nat × Nat × Nat) × (Nat × Nat × Nat))) (dm dc c : Nat) : Bool :=
  allB (fun d => force (C.zr d c) fun z => allL (fun s : (Nat × Nat × Nat) × (Nat × Nat × Nat) × (Nat × Nat × Nat) =>
    bif C.mark dm c then and (C.tS s.2.2 0 d z c) (C.tS s.2.1 dm d z c) else and (C.tS s.1 0 d z c) (C.tS s.2.1 dc d z c)) S) (Nat.succ (Nat.div C.m 2))
/-- marks at the page functions whose bit in `X` is 1 -/
noncomputable def bitM (C : FC) (X : Nat) : Nat := Nat.shiftLeft (wide3 1 C.b C.m 0 X) C.c
/-- `X` with all marks exchanged -/
noncomputable def comp (C : FC) (X : Nat) : Nat := Nat.xor X C.top
theorem mark_comp (X : Nat) (f : Nat → Nat) (hf : ∀ i, i < C.m → f i < 3) : C.mark (C.comp X) (code C.m f) = !C.mark X (code C.m f) := by
  have h : okN C.top C.top = true := by
    show Nat.beq (C.top &&& C.top) C.top = true
    rw [Nat.and_self]; exact Nat.beq_refl _
  have h1 : C.mark C.top (code C.m f) = true := okN_mark h f hf
  have h2 : C.mark (C.comp X) (code C.m f) = Bool.xor (C.mark X (code C.m f)) (C.mark C.top (code C.m f)) := Nat.testBit_xor X C.top _
  rw [h2, h1]; cases C.mark X (code C.m f) <;> rfl
/-- marks as numbers -/
def ou (dm : Nat) (x : Ty C.m) : Int := if C.mark dm (code C.m (rel x)) = true then 1 else 0
theorem mark_zero (c : Nat) : C.mark 0 c = false := Nat.zero_testBit _
theorem sep_sound (h : C.Facts) (hK : cluT C.opt C.m KA KB = true) {S : List ((Nat × Nat × Nat) × (Nat × Nat × Nat) × (Nat × Nat × Nat))} {dm : Nat} {R : List Nat} (hcl : closedM C dm = true) (hc : coverT C R = true)
    (ht : ∀ r, r ∈ R → sepT C S dm (C.comp dm) r = true) {a e l0 l1 l2 : Nat} (hs : ((a, e, l0), (a, e, l1), (a, e, l2)) ∈ S) (s0 : (a, e, l0) ∈ C.sup) (s1 : (a, e, l1) ∈ C.sup) (s2 : (a, e, l2) ∈ C.sup) (x y : Ty C.m) :
    (a : Int) * (((l1 : Int) - l0) * (ou dm x + ou dm y) + (((l2 : Int) - l0) - 2 * ((l1 : Int) - l0)) * (ou dm x * ou dm y)) ≤ Sl C (a, e, l0) x y := by
  -- it is enough to consider two types for which the crossings are given by the distance
  have key : ∀ x y : Ty C.m, Half x y → (a : Int) * (((l1 : Int) - l0) * (ou dm x + ou dm y) + (((l2 : Int) - l0) - 2 * ((l1 : Int) - l0)) * (ou dm x * ou dm y)) ≤ Sl C (a, e, l0) x y := by
    intro x y hH
    obtain ⟨w, h1⟩ := cover_sound hc x
    have o1 : ∀ z : Ty C.m, ou dm (pm w z) = ou dm z := fun z => by unfold ou; rw [rel_pm, mark_act hcl w _ (rel_lt z)]
    rw [← o1 x, ← o1 y, ← Sl_pm h hK (a, e, l0) w x y]
    have hH' := half_pm h.geo w hH
    generalize pm w x = x at *
    generalize pm w y = y at *
    have h2 := allB_sound (ht _ h1) (dist x y) (by have := hH'.1; show dist x y < C.m / 2 + 1; omega)
    rw [force_eq] at h2
    have h3 := allL_sound h2 _ hs
    have tr : ∀ {s : Nat × Nat × Nat} {X : Nat}, s ∈ C.sup → C.tS s X (dist x y) (C.zr (dist x y) (code C.m (rel x))) (code C.m (rel x)) = true → C.mark X (code C.m (rel y)) = true ∨ 0 ≤ Sl C s x y := fun hs h4 => by
      rw [half_Sl h.opt _ hH']; exact tS_sound h hs (rel_lt x) (rel_lt y) h4
    have z0 : ∀ {s : Nat × Nat × Nat}, s ∈ C.sup → C.tS s 0 (dist x y) (C.zr (dist x y) (code C.m (rel x))) (code C.m (rel x)) = true → 0 ≤ Sl C s x y := fun hs h4 => by
      rcases tr hs h4 with h5 | h5
      · rw [mark_zero] at h5; exact absurd h5 (by decide)
      · exact h5
    have L1 := Sl_lam (C := C) a e l0 l1 x y
    have L2 := Sl_lam (C := C) a e l0 l2 x y
    have hcm := mark_comp dm (rel y) (rel_lt y)
    unfold ou
    cases hx : C.mark dm (code C.m (rel x)) with
    | false =>
      rw [hx] at h3
      have h3 : (C.tS (a, e, l0) 0 (dist x y) (C.zr (dist x y) (code C.m (rel x))) (code C.m (rel x)) && C.tS (a, e, l1) (C.comp dm) (dist x y) (C.zr (dist x y) (code C.m (rel x))) (code C.m (rel x))) = true := h3
      rw [Bool.and_eq_true] at h3
      cases hy : C.mark dm (code C.m (rel y)) with
      | false =>
        have := z0 s0 h3.1
        rw [ite_eq_right (by decide)]; simpa using this
      | true =>
        rw [hy] at hcm
        have h4 := (tr s1 h3.2).resolve_left (by rw [hcm]; decide)
        rw [ite_eq_right (by decide), ite_eq_left rfl, L1]
        have e1 : (a : Int) * (((l1 : Int) - l0) * (0 + 1) + (((l2 : Int) - l0) - 2 * ((l1 : Int) - l0)) * (0 * 1)) = a * ((l1 : Int) - l0) := by grind
        rw [e1]; omega
    | true =>
      rw [hx] at h3
      have h3 : (C.tS (a, e, l2) 0 (dist x y) (C.zr (dist x y) (code C.m (rel x))) (code C.m (rel x)) && C.tS (a, e, l1) dm (dist x y) (C.zr (dist x y) (code C.m (rel x))) (code C.m (rel x))) = true := h3
      rw [Bool.and_eq_true] at h3
      cases hy : C.mark dm (code C.m (rel y)) with
      | false =>
        have h4 := (tr s1 h3.2).resolve_left (by rw [hy]; decide)
        rw [ite_eq_left rfl, ite_eq_right (by decide), L1]
        have e1 : (a : Int) * (((l1 : Int) - l0) * (1 + 0) + (((l2 : Int) - l0) - 2 * ((l1 : Int) - l0)) * (1 * 0)) = a * ((l1 : Int) - l0) := by grind
        rw [e1]; omega
      | true =>
        have h4 := z0 s2 h3.1
        rw [ite_eq_left rfl, L2]
        have e1 : (a : Int) * (((l1 : Int) - l0) * (1 + 1) + (((l2 : Int) - l0) - 2 * ((l1 : Int) - l0)) * (1 * 1)) = a * ((l2 : Int) - l0) := by grind
        rw [e1]; omega
  rcases half_or h.geo x y with h1 | h1
  · exact key x y h1
  · have h2 := key y x h1
    rw [Sl_symm, Int.add_comm (ou dm x), Int.mul_comm (ou dm x)]; exact h2
/-- lists of all types -/
theorem sep_plain (h : C.Facts) (hK : cluT C.opt C.m KA KB = true) (hP : ∀ e, e ∈ C.opt → e.p < 3) {S : List ((Nat × Nat × Nat) × (Nat × Nat × Nat) × (Nat × Nat × Nat))} {dm n : Nat} {R : List Nat}
    (hcl : closedM C dm = true) (hc : coverT C R = true) (hd : diagT C R = true) (ht : ∀ r, r ∈ R → sepT C S dm (C.comp dm) r = true) {a e l0 l1 l2 : Nat} (hs : ((a, e, l0), (a, e, l1), (a, e, l2)) ∈ S)
    (s0 : (a, e, l0) ∈ C.sup) (s1 : (a, e, l1) ∈ C.sup) (s2 : (a, e, l2) ∈ C.sup) (ha : (a : Int) = 2 * (e * ((n : Int) - 1))) {B : Int} (T : List (Ty C.m)) (hT : MissL C.opt T) (hl : T.length = n)
    (hB : pairs (fun x y => (Ty.co x y : Int)) T ≤ B) :
    (a : Int) * (((l1 : Int) - l0) * (2 * (((n : Int) - 1) * lsum (ou dm) T)) + (((l2 : Int) - l0) - 2 * ((l1 : Int) - l0)) * (lsum (ou dm) T * lsum (ou dm) T - lsum (ou dm) T)) ≤ W C n B (a, e, l0) := by
  have h2 := sum_Sl T (om_nonneg hP hT) (fun x _ => diag_sound h hK hc hd x) (a, e, l0) (by rw [hl]; exact ha)
  rw [hl] at h2
  have h4 : (a : Int) * (C.M * pairs (fun x y => (Ty.co x y : Int)) T) ≤ a * (C.M * B) :=
    Int.mul_le_mul_of_nonneg_left (Int.mul_le_mul_of_nonneg_left hB (Int.natCast_nonneg _)) (Int.natCast_nonneg _)
  have h5 := pairs_mono' (L := T) fun x _ y _ => sep_sound h hK hcl hc ht hs s0 s1 s2 x y
  rw [pairs_smul, pairs_add (fun x y : Ty C.m => ((l1 : Int) - l0) * (ou dm x + ou dm y)), pairs_smul, pairs_smul, pairs_two] at h5
  have h6 := dsum_eq_pairs (fun x y : Ty C.m => ou dm x * ou dm y) (fun x y => Int.mul_comm _ _) T
  rw [dsum_two] at h6
  have h7 : lsum (fun x : Ty C.m => ou dm x * ou dm x) T = lsum (ou dm) T := lsum_ext (fun x => by unfold ou; split <;> rfl) T
  rw [h7] at h6
  have hl' : (T.length : Int) = n := by omega
  rw [hl'] at h5
  unfold W
  show _ ≤ 2 * ((a : Int) * (C.M * B)) - a * (l0 * ((n : Int) * n - n))
  have h2 : 2 * pairs (Sl C (a, e, l0)) T ≤ 2 * ((a : Int) * (C.M * pairs (fun x y => (Ty.co x y : Int)) T)) - a * (l0 * ((n : Int) * n - n)) := h2
  generalize pairs (fun x y : Ty C.m => ou dm x * ou dm y) T = q at *
  generalize lsum (ou dm) T = u at *
  generalize pairs (Sl C (a, e, l0)) T = z at *
  have e1 : u * u - u = 2 * q := by omega
  rw [e1]
  have e2 : (a : Int) * (((l1 : Int) - l0) * (2 * (((n : Int) - 1) * u)) + (((l2 : Int) - l0) - 2 * ((l1 : Int) - l0)) * (2 * q)) = 2 * (a * (((l1 : Int) - l0) * (((n : Int) - 1) * u) + (((l2 : Int) - l0) - 2 * ((l1 : Int) - l0)) * q)) := by grind
  rw [e2]; omega
theorem ou_sum (dm : Nat) : ∀ T : List (Ty C.m), 0 ≤ lsum (ou dm) T ∧ lsum (ou dm) T ≤ T.length ∧ ((∃ z, z ∈ T ∧ C.mark dm (code C.m (rel z)) = true) → 1 ≤ lsum (ou dm) T)
  | [] => ⟨Int.le_refl _, Int.le_refl _, fun ⟨z, hz, _⟩ => absurd hz List.not_mem_nil⟩
  | x :: T => by
    obtain ⟨h1, h2, h3⟩ := ou_sum dm T
    have h4 : 0 ≤ ou dm x ∧ ou dm x ≤ 1 := by unfold ou; split <;> decide
    simp only [lsum, List.length_cons, Int.natCast_add, Int.natCast_one]
    refine ⟨by omega, by omega, fun ⟨z, hz, h5⟩ => ?_⟩
    rcases List.mem_cons.mp hz with e | e
    · have : ou dm x = 1 := by unfold ou; rw [← e, ite_eq_left h5]
      omega
    · have := h3 ⟨z, e, h5⟩; omega
/-- a list that contains a type outside of the set has many crossings -/
theorem sep_bound (h : C.Facts) (hK : cluT C.opt C.m KA KB = true) (hP : ∀ e, e ∈ C.opt → e.p < 3) {S : List ((Nat × Nat × Nat) × (Nat × Nat × Nat) × (Nat × Nat × Nat))} {dm n : Nat} {R : List Nat}
    (hcl : closedM C dm = true) (hc : coverT C R = true) (hd : diagT C R = true) (ht : ∀ r, r ∈ R → sepT C S dm (C.comp dm) r = true) {a e l0 l1 l2 : Nat} (hs : ((a, e, l0), (a, e, l1), (a, e, l2)) ∈ S)
    (s0 : (a, e, l0) ∈ C.sup) (s1 : (a, e, l1) ∈ C.sup) (s2 : (a, e, l2) ∈ C.sup) (ha : (a : Int) = 2 * (e * ((n : Int) - 1))) (hn : 0 < n) {B : Int}
    (h01 : l0 ≤ l1) (h12 : 2 * ((l1 : Int) - l0) ≤ n * ((l2 : Int) - l0)) (num : W C n B (a, e, l0) < 2 * (a * (((l1 : Int) - l0) * ((n : Int) - 1))))
    (T : List (Ty C.m)) (hT : MissL C.opt T) (hl : T.length = n) (hz : ∃ z, z ∈ T ∧ C.mark dm (code C.m (rel z)) = true) : B < pairs (fun x y => (Ty.co x y : Int)) T := by
  rcases Int.lt_or_le B (pairs (fun x y => (Ty.co x y : Int)) T) with h0 | h0
  · exact h0
  exfalso
  have h1 := sep_plain h hK hP hcl hc hd ht hs s0 s1 s2 ha T hT hl h0
  obtain ⟨_, u2, u3⟩ := ou_sum dm T
  have u1 := u3 hz
  rw [hl] at u2
  generalize lsum (ou dm) T = u at *
  generalize W C n B (a, e, l0) = w at *
  have hd1 : 0 ≤ (l1 : Int) - l0 := by omega
  generalize (l1 : Int) - l0 = p at *
  generalize (l2 : Int) - l0 = q at *
  have hn' : (1 : Int) ≤ n := by omega
  -- multiply by `n`
  have h2 : (n : Int) * (2 * (p * ((n : Int) - 1))) ≤ n * (p * (2 * (((n : Int) - 1) * u)) + (q - 2 * p) * (u * u - u)) := by
    have a1 : 0 ≤ u * u - u := by
      have : 0 ≤ u * (u - 1) := Int.mul_nonneg (by omega) (by omega)
      have e : u * (u - 1) = u * u - u := by grind
      omega
    have a2 : (2 * p) * (u * u - u) ≤ (n * q) * (u * u - u) := Int.mul_le_mul_of_nonneg_right h12 a1
    have a3 : 0 ≤ 2 * (p * ((n : Int) - 1)) * ((u - 1) * ((n : Int) - u)) := Int.mul_nonneg (Int.mul_nonneg (by decide) (Int.mul_nonneg hd1 (by omega))) (Int.mul_nonneg (by omega) (by omega))
    have e : (n : Int) * (p * (2 * (((n : Int) - 1) * u)) + (q - 2 * p) * (u * u - u)) - n * (2 * (p * ((n : Int) - 1))) = 2 * (p * ((n : Int) - 1)) * ((u - 1) * ((n : Int) - u)) + ((n * q) * (u * u - u) - (2 * p) * (u * u - u)) := by grind
    omega
  have h3 := Int.le_of_mul_le_mul_left h2 (by omega)
  have h4 : (a : Int) * (2 * (p * ((n : Int) - 1))) ≤ a * (p * (2 * (((n : Int) - 1) * u)) + (q - 2 * p) * (u * u - u)) := Int.mul_le_mul_of_nonneg_left h3 (Int.natCast_nonneg _)
  have e1 : (a : Int) * (2 * (p * ((n : Int) - 1))) = 2 * (a * (p * ((n : Int) - 1))) := by grind
  omega
/-- the bound for all lists of a fixed length, if the inequalities for types outside of the set are also given -/
theorem sep_all' (h : C.Facts) (hK : cluT C.opt C.m KA KB = true) (hP : ∀ e, e ∈ C.opt → e.p < 3) {S : List ((Nat × Nat × Nat) × (Nat × Nat × Nat) × (Nat × Nat × Nat))} {dm n : Nat} {R : List Nat}
    (hcl : closedM C dm = true) (hc : coverT C R = true) (hd : diagT C R = true) (ht : ∀ r, r ∈ R → sepT C S dm (C.comp dm) r = true) {a e l0 l1 l2 : Nat} (hs : ((a, e, l0), (a, e, l1), (a, e, l2)) ∈ S)
    (s0 : (a, e, l0) ∈ C.sup) (s1 : (a, e, l1) ∈ C.sup) (s2 : (a, e, l2) ∈ C.sup) (ha : (a : Int) = 2 * (e * ((n : Int) - 1))) (hn : 0 < n) {B : Int}
    (h01 : l0 ≤ l1) (h12 : 2 * ((l1 : Int) - l0) ≤ n * ((l2 : Int) - l0)) (num : W C n B (a, e, l0) < 0)
    (T : List (Ty C.m)) (hT : MissL C.opt T) (hl : T.length = n) : B < pairs (fun x y => (Ty.co x y : Int)) T := by
  by_cases hz : ∃ z, z ∈ T ∧ C.mark dm (code C.m (rel z)) = true
  · refine sep_bound h hK hP hcl hc hd ht hs s0 s1 s2 ha hn h01 h12 (Int.lt_of_lt_of_le num ?_) T hT hl hz
    have : 0 ≤ (a : Int) * (((l1 : Int) - l0) * ((n : Int) - 1)) := Int.mul_nonneg (Int.natCast_nonneg _) (Int.mul_nonneg (by omega) (by omega))
    omega
  rcases Int.lt_or_le B (pairs (fun x y => (Ty.co x y : Int)) T) with h0 | h0
  · exact h0
  exfalso
  have h1 := sep_plain h hK hP hcl hc hd ht hs s0 s1 s2 ha T hT hl h0
  have h2 : lsum (ou dm) T = 0 := by
    have : ∀ L : List (Ty C.m), (∀ z, z ∈ L → ¬ C.mark dm (code C.m (rel z)) = true) → lsum (ou dm) L = 0 := by
      intro L
      induction L with
      | nil => intro _; rfl
      | cons x L ih =>
        intro hL
        have h3 : ou dm x = 0 := by unfold ou; exact ite_eq_right (hL x List.mem_cons_self)
        simp only [lsum]; rw [h3, ih fun z hz => hL z (List.mem_cons_of_mem _ hz)]; rfl
    exact this T fun z hz' h3 => hz ⟨z, hz', h3⟩
  rw [h2] at h1
  simp only [Int.mul_zero, Int.sub_self, Int.add_zero] at h1
  omega
end FC
end BookCrossing.Cyclic
