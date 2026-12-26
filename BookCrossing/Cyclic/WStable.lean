import BookCrossing.Cyclic.WNear
import BookCrossing.Check.Stable
/-! Lists of types with the least number of crossings: if the list is long, all its elements belong to a short list of types around one optimal type. -/
namespace BookCrossing.Cyclic
open BookCrossing BookCrossing.Check

/-! ### Permutations of the pages -/
theorem act_words : ∀ w : List Bool, ∃ w', w' ∈ words ∧ ∀ x, x < 3 → act w x = act w' x
  | [] => ⟨[], by decide, fun _ _ => rfl⟩
  | true :: w => by
    obtain ⟨w', h1, h2⟩ := act_words w
    have key : ∀ w', w' ∈ words → ∃ w'', w'' ∈ words ∧ ∀ x, x < 3 → act w' (swA x) = act w'' x := by decide
    obtain ⟨w'', h3, h4⟩ := key w' h1
    exact ⟨w'', h3, fun x hx => (h2 _ (swA_lt hx)).trans (h4 x hx)⟩
  | false :: w => by
    obtain ⟨w', h1, h2⟩ := act_words w
    have key : ∀ w', w' ∈ words → ∃ w'', w'' ∈ words ∧ ∀ x, x < 3 → act w' (swB x) = act w'' x := by decide
    obtain ⟨w'', h3, h4⟩ := key w' h1
    exact ⟨w'', h3, fun x hx => (h2 _ (swB_lt hx)).trans (h4 x hx)⟩
/-- the page function is one of the six images of the one with index `a` -/
theorem Norm.inv {m a : Nat} {f : Nat → Nat} (hf : ∀ i, i < m → f i < 3) (h : Norm m a f) : ∃ w, w ∈ words ∧ ∀ i, i < m → f i = act w (uncode a i) := by
  obtain ⟨w, hw⟩ := h
  obtain ⟨w', h1, h2⟩ := act_words w
  have key : ∀ w', w' ∈ words → ∃ w'', w'' ∈ words ∧ ∀ x, x < 3 → act w'' (act w' x) = x := by decide
  obtain ⟨w'', h3, h4⟩ := key w' h1
  refine ⟨w'', h3, fun i hi => ?_⟩
  rw [← hw i hi, h2 _ (hf i hi), h4 _ (hf i hi)]

/-! ### All types -/
def allTy (m : Nat) : List (Ty m) := (List.finRange m).flatMap fun g => (List.range (3 ^ m)).map fun c => ⟨g, fun i => ⟨uncode c i.val, uncode_lt c i.val⟩⟩
theorem mem_allTy {m : Nat} (x : Ty m) : x ∈ allTy m := by
  have hf := x.fn_lt
  unfold allTy
  rw [List.mem_flatMap]
  refine ⟨x.g, List.mem_finRange x.g, ?_⟩
  rw [List.mem_map]
  refine ⟨code m x.fn, List.mem_range.mpr (code_lt hf), ?_⟩
  have e : (fun i : Fin m => (⟨uncode (code m x.fn) i.val, uncode_lt _ i.val⟩ : Fin 3)) = x.f := by
    funext i
    apply Fin.ext
    show uncode (code m x.fn) i.val = (x.f i).val
    rw [uncode_code hf i.val i.isLt]
    show (if h : i.val < m then (x.f ⟨i.val, h⟩).val else 0) = _
    rw [dite_eq_left i.isLt]
  rw [e]
/-- a function on a finite set is bounded -/
theorem exists_max {ι : Type} (F : ι → Int) : ∀ E : List ι, ∃ B : Int, 0 ≤ B ∧ ∀ x, x ∈ E → F x ≤ B
  | [] => ⟨0, Int.le_refl _, fun x h => absurd h (List.not_mem_nil)⟩
  | a :: E => by
    obtain ⟨B, h0, h1⟩ := exists_max F E
    refine ⟨B + (F a).toNat, by omega, fun x hx => ?_⟩
    rcases List.mem_cons.mp hx with e | e
    · subst e; omega
    · have := h1 x e; omega

/-! ### Types relative to another gap -/
theorem dist_shift {m : Nat} (x : Ty m) {s : Nat} (hs : s < m) : ∃ x' : Ty m, ∀ y : Ty m, dist x' y = (dist x y + s) % m := by
  have hx := x.g.isLt
  refine ⟨⟨⟨if s ≤ x.g.val then x.g.val - s else x.g.val + m - s, by split <;> omega⟩, x.f⟩, fun y => ?_⟩
  have hy := y.g.isLt
  have l := dist_lt x y
  have e : (dist x y + s) % m = if dist x y + s < m then dist x y + s else dist x y + s - m := by
    split
    · next h => exact Nat.mod_eq_of_lt h
    · next h => rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
  rw [e]
  unfold dist
  show (if (if s ≤ x.g.val then x.g.val - s else x.g.val + m - s) ≤ y.g.val then y.g.val - (if s ≤ x.g.val then x.g.val - s else x.g.val + m - s)
    else y.g.val + m - (if s ≤ x.g.val then x.g.val - s else x.g.val + m - s)) = _
  (repeat' split) <;> omega

namespace WC
variable {Q : WC}
/-- crossings of two types as an integer -/
def coI (m : Nat) (x y : Ty m) : Int := (Ty.co x y : Int)
/-- test for an optimal page function: its weight is `w0`, and all functions of second order are 0 -/
noncomputable def optT (Q : WC) (w0 : Nat) (f : Nat → Nat) : Bool := and (Nat.beq (fld3 Q.C.b Q.C.m Q.wt f) w0) (Q.gs.all fun t => Nat.beq (fld3 Q.C.b Q.C.m t.2 f) t.1)

namespace Full
/-- In a long list with the least number of crossings there is an optimal type that has slack 0 with all elements. -/
theorem stable (h : Q.Full) (ha : 0 < Q.a) (hμ : 0 < Q.M) {s w0 : Nat} (hs : ∀ g : Fin Q.C.m, selfMax Q.C.m g.val ≤ s) (hw0 : w0 ≤ Q.wm) (O : Ty Q.C.m → Prop)
    (ho : ∀ x, O x → Q.w (rel x) = w0 ∧ ∀ t, t ∈ Q.gs → Q.gv t (rel x) = 0) (hd : ∀ x, ¬ O x → 1 ≤ slT Q x x) :
    ∃ N : Nat, ∀ T : List (Ty Q.C.m), IsMinP (coI Q.C.m) T → (Q.a : Int) * (2 * pairs (coI Q.C.m) T) ≤ Q.l * (T.length * T.length) → N ≤ T.length →
      ∃ x, O x ∧ ∀ y, y ∈ T → slT Q x y ≤ 0 := by
  have hself : ∀ x : Ty Q.C.m, Ty.co x x ≤ s := fun x => Nat.le_trans (co_self_le x) (hs x.g)
  have H : ∀ d, 2 * d ≤ Q.C.m → Q.cap d = true ∧ Q.Checks d := fun d hd => ⟨h.cap d (by omega), h.checks d hd⟩
  obtain ⟨B, hB0, hB1⟩ := exists_B h.ok
  obtain ⟨Pm, hP0, hP1⟩ := exists_max (fun x : Ty Q.C.m => Q.C.P x x) (allTy Q.C.m)
  obtain ⟨Qb, hQ0, hQ1⟩ := exists_max (fun x : Ty Q.C.m => Classical.choose (exists_max (fun y : Ty Q.C.m =>
    (Q.w (rel y) - w0 - gsum (Q.gs.map fun t => ((1 : Nat), fun x : Ty Q.C.m => Q.gv t (rel x))) x y) * (Q.a * coI Q.C.m x y - Q.l)) (allTy Q.C.m))) (allTy Q.C.m)
  let C : PC (Ty Q.C.m) := {
    F := coI Q.C.m, P := Q.C.P, w := fun x => Q.w (rel x), Gs := Q.gs.map fun t => ((1 : Nat), fun x : Ty Q.C.m => Q.gv t (rel x)), O := O
    s := s, a := Q.a, l := Q.l, M := Q.M, w0 := w0, wm := Q.wm, B := B, Pm := Pm, Qb := Qb }
  have hW : ∀ x y, C.W x y = Q.wT x y := fun x y => by
    show Q.w (rel x) + Q.w (rel y) - gsum (Q.gs.map fun t => ((1 : Nat), fun x : Ty Q.C.m => Q.gv t (rel x))) x y = _
    rw [gsum_map (rel x) (rel y) x y rfl rfl]; rfl
  have hsl : ∀ x y, C.sl x y = slT Q x y := fun x y => by unfold PC.sl; rw [hW]; rfl
  have hC : C.Ok := {
    sym := fun x y => by show ((Ty.co x y : Nat) : Int) = (Ty.co y x : Nat); rw [Ty.co_symm]
    nn := fun x y => Int.natCast_nonneg _
    self := fun x => by have := hself x; show ((Ty.co x x : Nat) : Int) ≤ s; omega
    s0 := Int.natCast_nonneg _
    a0 := by show (0 : Int) < Q.a; omega
    M0 := by show (0 : Int) < Q.M; omega
    B0 := by show (0 : Int) < B; omega
    hw := fun x => ⟨Int.natCast_nonneg _, by have := h.ok.hw.wm (rel x); show Q.w (rel x) ≤ Q.wm; unfold w; omega⟩
    hB := hB1
    all := fun T => weighted_all Q s h.ok h.iA h.iB h.geo ha hμ H hself T
    Psym := fun x y => CC.P_symm x y
    Pnn := fun T => CC.dsum_P T
    slack := fun x y => by rw [hW]; exact (h.ineq x y).2
    w0le := ⟨Int.natCast_nonneg _, by show (w0 : Int) ≤ Q.wm; omega⟩
    opt := fun x hx => ⟨(ho x hx).1, fun y => by
      show gsum (Q.gs.map fun t => ((1 : Nat), fun x : Ty Q.C.m => Q.gv t (rel x))) y x = 0
      rw [gsum_map (rel y) (rel x) y x rfl rfl]
      have e : lsum (fun t => Q.gv t (rel y) * Q.gv t (rel x)) Q.gs = lsum (fun _ => 0) Q.gs := lsum_congr fun t ht => by rw [(ho x hx).2 t ht, Int.mul_zero]
      rw [e, lsum_const, Int.zero_mul]⟩
    diag := fun x hx => by
      have h1 := hd x hx
      rw [← hsl] at h1
      unfold PC.sl at h1; omega
    hPm := fun x => hP1 x (mem_allTy x)
    Pm0 := hP0
    hQb := fun x y => Int.le_trans ((Classical.choose_spec (exists_max (fun y : Ty Q.C.m =>
      (Q.w (rel y) - w0 - gsum (Q.gs.map fun t => ((1 : Nat), fun x : Ty Q.C.m => Q.gv t (rel x))) x y) * (Q.a * coI Q.C.m x y - Q.l)) (allTy Q.C.m))).2 y (mem_allTy y)) (hQ1 x (mem_allTy x))
    Qb0 := hQ0 }
  obtain ⟨N, hN⟩ := hC.stable mem_allTy
  refine ⟨N, fun T h1 h2 h3 => ?_⟩
  obtain ⟨x, h4, h5⟩ := hN T ⟨h1, h2⟩ h3
  exact ⟨x, h4, fun y hy => by rw [← hsl]; exact h5 y hy⟩

/-- All elements of a long list with the least number of crossings belong to the short list `F`, up to a rotation and a permutation of the pages.
`R` contains the optimal page functions, each with the distance of its gap from the gap to which the list `F` refers. -/
theorem short_list (h : Q.Full) (ha : 0 < Q.a) (hμ : 0 < Q.M) {s w0 : Nat} (hs : ∀ g : Fin Q.C.m, selfMax Q.C.m g.val ≤ s) (hw0 : w0 ≤ Q.wm) (R : List (Nat × Nat)) (F : List Ent)
    (ho : ∀ r, r ∈ R → ∀ w, w ∈ words → Q.optT w0 (fun i => act w (uncode r.1 i)) = true)
    (hd : ∀ f : Nat → Nat, (∀ i, i < Q.C.m → f i < 3) → (∃ r, r ∈ R ∧ Norm Q.C.m r.1 f) ∨ 1 ≤ Q.sl 0 f f)
    (hr : ∀ r, r ∈ R → r.2 < Q.C.m) (hn : ∀ r, r ∈ R → ∀ d, d ≤ Q.C.m → Q.near r.1 r.2 F d = true) :
    ∃ N : Nat, ∀ T : List (Ty Q.C.m), IsMinP (coI Q.C.m) T → (Q.a : Int) * (2 * pairs (coI Q.C.m) T) ≤ Q.l * (T.length * T.length) → N ≤ T.length →
      ∃ e : Ty Q.C.m → Ent, (∀ y, y ∈ T → e y ∈ F) ∧ ∀ y, y ∈ T → ∀ z, z ∈ T → coI Q.C.m y z = ((e y).cr Q.C.m (e z) : Int) := by
  obtain ⟨N, hN⟩ := h.stable ha hμ hs hw0 (fun x => ∃ r, r ∈ R ∧ Norm Q.C.m r.1 (rel x)) (fun x hx => by
      obtain ⟨r, h1, h2⟩ := hx
      obtain ⟨w, h3, h4⟩ := h2.inv (rel_lt x)
      have h5 := ho r h1 w h3
      unfold optT at h5
      rw [Bool.and_eq_true, List.all_eq_true] at h5
      have e : ∀ y, fld3 Q.C.b Q.C.m y (rel x) = fld3 Q.C.b Q.C.m y (fun i => act w (uncode r.1 i)) := fun y => en_congr (Q := Q) y h4
      refine ⟨?_, fun t ht => ?_⟩
      · have := Nat.eq_of_beq_eq_true h5.1
        unfold WC.w en
        rw [e, this]
      · have := Nat.eq_of_beq_eq_true (h5.2 t ht)
        unfold gv en
        rw [e, this]; omega)
    (fun x hx => by
      rcases hd (rel x) (rel_lt x) with h1 | h1
      · exact absurd h1 hx
      · rw [h.slT_self]; exact h1)
  refine ⟨N, fun T h1 h2 h3 => ?_⟩
  obtain ⟨x, ⟨r, hr1, w, hw⟩, h5⟩ := hN T h1 h2 h3
  obtain ⟨x', hx'⟩ := dist_shift x (hr r hr1)
  have h4 : ∀ y, y ∈ T → ∃ e, e ∈ F ∧ e.d = dist x' y ∧ e.c = code Q.C.m fun i => act w (rel y i) := by
    intro y hy
    rcases h.near_types (hn r hr1) x w hw y with h6 | h6
    · exact absurd (h5 y hy) (by omega)
    · rw [hx' y]; exact h6
  let e : Ty Q.C.m → Ent := fun y => if h : ∃ e, e ∈ F ∧ e.d = dist x' y ∧ e.c = code Q.C.m fun i => act w (rel y i) then Classical.choose h else ⟨0, 0, []⟩
  have he : ∀ y, y ∈ T → e y ∈ F ∧ (e y).d = dist x' y ∧ (e y).c = code Q.C.m fun i => act w (rel y i) := by
    intro y hy
    have h := h4 y hy
    have : e y = Classical.choose h := dite_eq_left h
    rw [this]; exact Classical.choose_spec h
  exact ⟨e, fun y hy => (he y hy).1, fun y hy z hz => congrArg Nat.cast (co_ent h.geo w x' y z (e y) (e z) (he y hy).2.1 (he y hy).2.2 (he z hz).2.1 (he z hz).2.2)⟩
end Full
end WC
end BookCrossing.Cyclic
