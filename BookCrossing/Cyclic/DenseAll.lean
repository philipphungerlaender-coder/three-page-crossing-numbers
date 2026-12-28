import BookCrossing.Cyclic.DenseStage
import BookCrossing.Cyclic.Cases
/-! From the tests for single roots to all lists of a fixed length whose types belong to the given set (`stage`). -/
namespace BookCrossing.Cyclic
open BookCrossing BookCrossing.Check
open BookCrossing.Num (sumN sumN_congr)

namespace DC
variable (C : DC)
/-! ### Roots -/
/-- the marks of the pages as a list -/
noncomputable def indL : List (List Nat) := (List.range 8).map fun a => (List.range 3).map fun q => C.ind a q
/-- the pairs of edges that cross, for all distances -/
noncomputable def ccL : List (List Nat) := (List.range 8).map fun i => (List.range 8).map fun a => sumK 9 fun d => Nat.mul (bif X 8 d i a then 1 else 0) (Nat.pow 2 (Nat.mul C.t d))
noncomputable def crF (D I : List (List Nat)) : List (List Nat) := (List.range 8).map fun i => (List.range 3).map fun q => sumK 8 fun a => Nat.mul ((D.getD i []).getD a 0) ((I.getD a []).getD q 0)
noncomputable def nsF (T : List Nat) : Nat := C.fo (C.nst T path ((C.pth path 0).map fun _ => T.map fun _ => C.cA fun _ => 1))
/-- `F` for the numbers that are used for all roots; the kernel evaluates them first -/
noncomputable def wtab {α : Type} (F : Tb → α) : α :=
  evL C.fam fun T => evL (T.map C.rev) fun R => evLL C.indL fun I => evLL C.ccL fun D => evLL (crF D I) fun L => force (C.nsF T) fun ns => force C.q fun q => force (bc C.t (fun _ => 1) q) fun q9 => force C.one fun o => force C.top fun tp => F ⟨T, R, L, ns, q, q9, o, tp⟩
/-- `F` for the numbers that belong to the element `o` -/
noncomputable def rt {α : Type} (B : Tb) (o : Nat) (F : Nat → Nat → Nat → Nat → Nat → α) : α :=
  force (C.cdA o) fun e => force (dgt C.t B.ns (Nat.mul 16 o)) fun no => force (dgt C.t B.q (Nat.mul 16 o)) fun qo =>
    evLL ((C.pth path o).map (C.sc B.R)) fun As => force (C.nst B.T path As) fun Y => force (C.fo Y) fun S => force (crN e B.L 0) fun cr => F e no qo S cr
/-- the inequality for the diagonal, and all inequalities `S` for the roots in the list `R` and all elements -/
noncomputable def deadT (S : List (Nat × Nat × Nat)) (R : List Nat) : Bool :=
  C.wtab fun B => allL (fun o => C.rt B o fun e no qo Y cr =>
    and (Nat.ble (Nat.add (Nat.add (dgt C.t Y (Nat.mul 16 o)) C.k0) (bif (get C.opt e).isSome then C.mu else 0)) (Nat.add (Nat.mul C.u qo) (Nat.mul 2 (Nat.mul C.off no))))
      (allL (fun s => force (C.yz B s Y cr no qo) fun y => C.tS B.top s 0 y e) S)) R
/-- A root `o` with a short list `E`; `Ex` contains page functions that are excluded for other reasons, `σ` contains lower bounds for the slacks. If `z` is true, all these bounds are 0. -/
structure LR where
  s0 : Nat × Nat × Nat
  s1 : Nat × Nat × Nat
  o : Nat
  E : Nat → List Nat
  Ex : Nat → List Nat
  O : Nat → Nat
  σ : Nat → Nat
  z : Bool
/-- the page functions of the lists belong to the set -/
noncomputable def inL (E : Nat → List Nat) : Bool := allB (fun g => allL (fun e' => Nat.beq (C.cdA (C.ix e')) e') (E g)) 8
noncomputable def liveT (R : List LR) : Bool :=
  C.wtab fun B => allL (fun r : LR => and (C.inL r.E) (and (C.inL r.Ex) (C.rt B r.o fun e no qo Y cr => force (C.mkL r.Ex) fun X0 => force (Nat.lor (C.mkL r.E) X0) fun X =>
    and (force (C.yz B r.s1 Y cr no qo) fun y => C.tS B.top r.s1 X y e)
      (force (C.yz B r.s0 Y cr no qo) fun y => bif r.z then C.tS B.top r.s0 X0 y e else allB (fun d => allX (fun i e' => C.t1 r.s0 y e (r.σ i) d e') (r.E (Nat.mod d 8)) (r.O (Nat.mod d 8))) 9)))) R
variable {C}
theorem crF_eq : crF C.ccL C.indL = C.crL := by
  unfold crF crL
  apply List.map_congr_left; intro i hi
  apply List.map_congr_left; intro q hq
  unfold rq
  rw [sumK_eq, sumK_eq]
  apply sumN_congr; intro a ha
  have hi := List.mem_range.mp hi
  have hq := List.mem_range.mp hq
  have e1 : C.ccL.getD i [] = (List.range 8).map fun a => sumK 9 fun d => Nat.mul (bif X 8 d i a then 1 else 0) (Nat.pow 2 (Nat.mul C.t d)) := by
    unfold ccL; rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi]; rfl
  have e2 : C.indL.getD a [] = (List.range 3).map fun q => C.ind a q := by
    unfold indL; rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range ha]; rfl
  rw [e1, e2, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range ha, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hq]; rfl
theorem wtab_eq {α : Type} (F : Tb → α) : C.wtab F = F C.tb := by
  unfold wtab
  rw [evL_eq, evL_eq, evLL_eq, evLL_eq, evLL_eq, force_eq, force_eq, force_eq, force_eq, force_eq, crF_eq]; rfl
theorem rt_eq {α : Type} (o : Nat) (F : Nat → Nat → Nat → Nat → Nat → α) : C.rt C.tb o F = F (C.cdA o) (dgt C.t C.nsK (16 * o)) (dgt C.t C.q (16 * o)) (C.rowK o) (crN (C.cdA o) C.crL 0) := by
  unfold rt
  rw [force_eq, force_eq, force_eq, evLL_eq, force_eq, force_eq, force_eq]; rfl
theorem inL_sound {E : Nat → List Nat} (h : C.inL E = true) {g e : Nat} (hg : g < 8) (he : e ∈ E g) : C.cdA (C.ix e) = e := Nat.eq_of_beq_eq_true (allL_sound (allB_sound h g hg) e he)
theorem dead_get {S : List (Nat × Nat × Nat)} {R : List Nat} {o : Nat} (ht : C.deadT S R = true) (hR : o ∈ R) :
    dgt C.t (C.rowK o) (16 * o) + C.k0 + (bif (get C.opt (C.cdA o)).isSome then C.mu else 0) ≤ C.u * dgt C.t C.q (16 * o) + 2 * (C.off * dgt C.t C.nsK (16 * o)) ∧ ∀ s, s ∈ S → C.tS C.top s 0 (C.yn s o) (C.cdA o) = true := by
  unfold deadT at ht
  rw [wtab_eq] at ht
  have h4 := allL_sound ht _ hR
  rw [rt_eq, Bool.and_eq_true] at h4
  refine ⟨Nat.le_of_ble_eq_true h4.1, fun s hs => ?_⟩
  have h5 := allL_sound h4.2 s hs
  rw [force_eq] at h5; exact h5
theorem dead_sound (hG : Geo 8) (h : C.Facts) (hc : C.Cap) (hO : C.optIn = true) {S : List (Nat × Nat × Nat)} {R : List Nat} {x : Ty 8} (hx : C.In (code 8 (rel x))) (ht : C.deadT S R = true) (hR : C.ix (code 8 (rel x)) ∈ R)
    {s : Nat × Nat × Nat} (hs : s ∈ S) (hs' : C.CapS s) (y : Ty 8) (hy : C.In (code 8 (rel y))) : 0 ≤ C.Sl s x y := by
  obtain ⟨d, h1, h2, h3⟩ := Sl_sl hG h s x y hx hy
  have h6 := (dead_get ht hR).2 s hs
  rw [h3]
  have h7 := (tS_sound h hc hO hs' h1 hx.1 hy h6).resolve_left (by rw [mark_zero]; decide)
  rw [hx.2] at h7; exact h7
theorem live_sound (hG : Geo 8) (h : C.Facts) (hc : C.Cap) (hO : C.optIn = true) {R : List LR} {r : LR} {x : Ty 8} (hx : C.In (code 8 (rel x)))
    (ht : C.liveT R = true) (hR : r ∈ R) (ho : r.o = C.ix (code 8 (rel x))) (hs0 : C.CapS r.s0) (hs1 : C.CapS r.s1) (hz : r.z = true → ∀ i, r.σ i = 0) (y : Ty 8) (hy : C.In (code 8 (rel y))) :
    (∃ k, (r.E (dist x y))[k]? = some (code 8 (rel y)) ∧ (r.σ (r.O (dist x y) + k) : Int) ≤ C.Sl r.s0 x y) ∨ code 8 (rel y) ∈ r.Ex (dist x y) ∨ 0 ≤ C.Sl r.s1 x y := by
  unfold liveT at ht
  rw [wtab_eq] at ht
  have ht := allL_sound ht _ hR
  rw [Bool.and_eq_true, Bool.and_eq_true, rt_eq, force_eq, force_eq, Bool.and_eq_true, force_eq, force_eq, ho] at ht
  obtain ⟨k0, k0', k1, k2⟩ := ht
  have k1 : C.tS C.top r.s1 (Nat.lor (C.mkL r.E) (C.mkL r.Ex)) (C.yn r.s1 (C.ix (code 8 (rel x)))) (C.cdA (C.ix (code 8 (rel x)))) = true := k1
  -- membership in a list
  have mem : ∀ {E : Nat → List Nat}, C.inL E = true → ∀ d, d < 9 → d % 8 = dist x y → C.mark (C.mkL E) (16 * C.ix (code 8 (rel y)) + d) = true → code 8 (rel y) ∈ E (dist x y) := fun hE d h1 h2 h3 => by
    obtain ⟨e, h4, h5⟩ := mkL_sound h1 h3
    have h6 := inL_sound hE (Nat.mod_lt _ (by decide)) h4
    rw [h5, hy.2] at h6
    rw [← h2, h6]; exact h4
  obtain ⟨d, h1, h2, h3⟩ := Sl_sl hG h r.s1 x y hx hy
  rcases tS_sound h hc hO hs1 h1 hx.1 hy k1 with h5 | h5
  · rw [mark_lor, Bool.or_eq_true] at h5
    rcases h5 with h5 | h5
    · obtain ⟨k, h8⟩ := List.mem_iff_getElem?.mp (mem k0 d h1 h2 h5)
      obtain ⟨d', h1', h2', h3'⟩ := Sl_sl hG h r.s0 x y hx hy
      cases hz' : r.z with
      | true =>
        rw [hz'] at k2
        have k2 : C.tS C.top r.s0 (C.mkL r.Ex) (C.yn r.s0 (C.ix (code 8 (rel x)))) (C.cdA (C.ix (code 8 (rel x)))) = true := k2
        rcases tS_sound h hc hO hs0 h1' hx.1 hy k2 with h6 | h6
        · right; left; exact mem k0' d' h1' h2' h6
        · left
          refine ⟨k, h8, ?_⟩
          rw [hz hz' _, h3', ← hx.2]; rw [hx.2] at h6 ⊢; exact h6
      | false =>
        rw [hz'] at k2
        have k2 : allB (fun d => allX (fun i e' => C.t1 r.s0 (C.yn r.s0 (C.ix (code 8 (rel x)))) (C.cdA (C.ix (code 8 (rel x)))) (r.σ i) d e') (r.E (Nat.mod d 8)) (r.O (Nat.mod d 8))) 9 = true := k2
        left
        refine ⟨k, h8, ?_⟩
        have h9 := allB_sound k2 d' h1'
        have h9 : allX (fun i e' => C.t1 r.s0 (C.yn r.s0 (C.ix (code 8 (rel x)))) (C.cdA (C.ix (code 8 (rel x)))) (r.σ i) d' e') (r.E (d' % 8)) (r.O (d' % 8)) = true := h9
        rw [h2'] at h9
        have h11 := allX_sound h9 k _ h8
        have h12 := t1_sound h hc hs0 h1' hx.1 hy h11
        rw [hx.2] at h12
        rw [h3']; exact h12
    · right; left; exact mem k0' d h1 h2 h5
  · right; right; rw [h3]; rw [hx.2] at h5; exact h5

/-- `n` times the sum of the slacks of the root is at most this number if the list has at most `B` crossings -/
def W (C : DC) (n : Nat) (B : Int) (s : Nat × Nat × Nat) : Int := 2 * (s.1 * (C.M * B)) - s.1 * (s.2.2 * ((n : Int) * n - n))
/-- there is no list with `n` elements and at most `B` crossings for which the element `o` belongs to the root -/
def Bad (C : DC) (n : Nat) (B : Int) (s0 : Nat × Nat × Nat) (o : Nat) : Prop :=
  ∀ (x : Ty 8) (J : List (Ty 8)), C.In (code 8 (rel x)) → C.ix (code 8 (rel x)) = o → MissL C.opt (x :: J) → (∀ y, y ∈ J → C.In (code 8 (rel y))) → J.length + 1 = n →
    (n : Int) * lsum (C.Sl s0 x) J ≤ C.W n B s0 → pairs (fun x y => (Ty.co x y : Int)) (x :: J) ≤ B → False
/-- roots with large slacks -/
theorem bad_dead (hG : Geo 8) (h : C.Facts) (hc : C.Cap) (hO : C.optIn = true) {S : List (Nat × Nat × Nat)} {R : List Nat} {n o a e l l' : Nat} {B : Int} (ht : C.deadT S R = true) (hR : o ∈ R) (hs : (a, e, l') ∈ S) (hs' : C.CapS (a, e, l'))
    (hn : C.W n B (a, e, l) < n * (((n : Int) - 1) * (a * ((l' : Int) - l)))) : C.Bad n B (a, e, l) o := by
  intro x J hI hx _ hD hl hW _
  subst hx
  have h1 : ∀ y, y ∈ J → (a : Int) * ((l' : Int) - l) ≤ C.Sl (a, e, l) x y := fun y hy => by
    have h2 := dead_sound hG h hc hO hI ht hR hs hs' y (hD y hy)
    rw [Sl_lam a e l l']; omega
  have h2 := lsum_mono h1
  rw [lsum_const] at h2
  have h3 := Int.mul_le_mul_of_nonneg_left h2 (Int.natCast_nonneg n)
  have e1 : (J.length : Int) = (n : Int) - 1 := by omega
  rw [e1, Int.mul_comm ((a : Int) * _)] at h3
  omega
/-- roots with a short list: no list satisfies the conditions `Q` of a case -/
theorem bad_leaf (hG : Geo 8) (h : C.Facts) (hc : C.Cap) (hO : C.optIn = true) (hR : Refl 8) {L : LocC} (mi z : Bool) (hz : z = true → L.T = 0) {c0 : Nat} (ho : L.Ok c0) {n o a e l l' N : Nat} {Ex : Nat → List Nat} {B : Int}
    (hc0 : (bif mi then revc 8 (C.cdA o) else C.cdA o) = c0) (hln : L.n + 1 = n) {Q : List (Nat → Nat → Bool)} (hQ : Q.length = L.P.length) (hq : L.brT Q (L.El mi) (L.Ol mi) = true)
    {R : List LR} (ht : C.liveT R = true) (hr : (⟨(a, e, l), (a, e, l'), o, L.El mi, Ex, L.Ol mi, fun i => Nat.mul N (dgt L.t L.T i), z⟩ : LR) ∈ R) (hs0 : C.CapS (a, e, l)) (hs1 : C.CapS (a, e, l'))
    (hl' : l ≤ l') (n1 : C.W n B (a, e, l) < n * (a * ((l' : Int) - l)))
    (n2 : 2 * (L.k * C.W n B (a, e, l)) + n * (N * (2 * (L.K * B) + lsum (fun r : LC => (r.g : Int) * (r.a * r.b)) L.G)) < n * (N * (L.B * L.n)))
    (x : Ty 8) (J : List (Ty 8)) (hI : C.In (code 8 (rel x))) (hx : C.ix (code 8 (rel x)) = o) (hEx : ∀ y, y ∈ J → code 8 (rel y) ∉ Ex (dist x y)) (hD : ∀ y, y ∈ J → C.In (code 8 (rel y))) (hl : J.length + 1 = n)
    (hC : ∀ s, s ∈ L.P.zip Q → Cnt s.2 x J s.1.k)
    (hW : (n : Int) * lsum (C.Sl (a, e, l) x) J ≤ C.W n B (a, e, l)) (hB : pairs (fun x y => (Ty.co x y : Int)) (x :: J) ≤ B) : False := by
  subst hx
  have hcx : C.cdA (C.ix (code 8 (rel x))) = code 8 (rel x) := hI.2
  have hv : (0 : Int) ≤ a * ((l' : Int) - l) := Int.mul_nonneg (Int.natCast_nonneg _) (by omega)
  -- all types are in the short list
  have h1 : ∀ y, y ∈ J → (∃ k, (L.El mi (dist x y))[k]? = some (code 8 (rel y)) ∧ ((N * dgt L.t L.T (L.Ol mi (dist x y) + k) : Nat) : Int) ≤ C.Sl (a, e, l) x y) ∨ (a : Int) * ((l' : Int) - l) ≤ C.Sl (a, e, l) x y := fun y hy => by
    rcases live_sound hG h hc hO hI ht hr rfl hs0 hs1 (fun e i => by show N * dgt L.t L.T i = 0; rw [hz e, dgt_zero, Nat.mul_zero]) y (hD y hy) with h2 | h2 | h2
    · exact .inl h2
    · exact absurd h2 (hEx y hy)
    · right
      have h2 : 0 ≤ C.Sl (a, e, l') x y := h2
      rw [Sl_lam a e l l']; omega
  have h2 : ∀ y, y ∈ J → 0 ≤ C.Sl (a, e, l) x y := fun y hy => by
    rcases h1 y hy with ⟨k, _, h3⟩ | h3
    · exact Int.le_trans (Int.natCast_nonneg _) h3
    · omega
  have h3 : ∀ y, y ∈ J → ∃ k, (L.El mi (dist x y))[k]? = some (code 8 (rel y)) ∧ ((N * dgt L.t L.T (L.Ol mi (dist x y) + k) : Nat) : Int) ≤ C.Sl (a, e, l) x y := fun y hy => by
    rcases h1 y hy with h4 | h4
    · exact h4
    · exfalso
      obtain ⟨A, pA⟩ := perm_cons hy
      have h5 : 0 ≤ lsum (C.Sl (a, e, l) x) A := lsum_nonneg fun z hz => h2 z (pA.mem_iff.mpr (List.mem_cons_of_mem _ hz))
      rw [lsum_perm _ pA] at hW
      simp only [lsum] at hW
      have h6 : (n : Int) * (a * ((l' : Int) - l)) ≤ n * (C.Sl (a, e, l) x y + lsum (C.Sl (a, e, l) x) A) := Int.mul_le_mul_of_nonneg_left (by omega) (Int.natCast_nonneg n)
      omega
  -- the certificate of the short list
  have fin : (∃ t : Int, N * t ≤ lsum (C.Sl (a, e, l) x) J ∧ L.B * L.n ≤ 2 * (L.K * pairs (fun x y => (Ty.co x y : Int)) (x :: J)) + 2 * (L.k * t) + lsum (fun r : LC => (r.g : Int) * (r.a * r.b)) L.G) → False := by
    rintro ⟨t, h4, h5⟩
    have h6 := Int.mul_le_mul_of_nonneg_left h4 (Int.natCast_nonneg n)
    have h7 := Int.mul_le_mul_of_nonneg_left (Int.le_trans h6 hW) (Int.natCast_nonneg L.k)
    have h8 : (L.K : Int) * pairs (fun x y => (Ty.co x y : Int)) (x :: J) ≤ L.K * B := Int.mul_le_mul_of_nonneg_left hB (Int.natCast_nonneg _)
    have h9 : L.B * L.n ≤ (2 * (L.K * B) + lsum (fun r : LC => (r.g : Int) * (r.a * r.b)) L.G) + 2 * (L.k * t) := by omega
    have h10 := Int.mul_le_mul_of_nonneg_left (Int.mul_le_mul_of_nonneg_left h9 (Int.natCast_nonneg N)) (Int.natCast_nonneg n)
    have e1 : (n : Int) * (N * ((2 * (L.K * B) + lsum (fun r : LC => (r.g : Int) * (r.a * r.b)) L.G) + 2 * (L.k * t))) = n * (N * (2 * (L.K * B) + lsum (fun r : LC => (r.g : Int) * (r.a * r.b)) L.G)) + 2 * (L.k * (n * (N * t))) := by grind
    rw [e1] at h10
    omega
  have hl2 : J.length = L.n := by omega
  have hZ : ∀ p, p ∈ L.P → ∃ v, (p, v) ∈ (L.P.zip Q).map fun s => (s.1, inA s.2 x) := fun p hp => by
    obtain ⟨q, h⟩ := zip_mem hQ hp
    exact ⟨_, List.mem_map.mpr ⟨(p, q), h, rfl⟩⟩
  have hV : ∀ s, s ∈ (L.P.zip Q).map (fun s => (s.1, inA s.2 x)) → (s.1.k : Int) ≤ lsum s.2 J := fun s hs => by
    obtain ⟨s', h, rfl⟩ := List.mem_map.mp hs
    exact hC s' h
  have hA : ∀ y, y ∈ J → ∀ k, (L.El mi (dist x y))[k]? = some (code 8 (rel y)) → ∀ s, s ∈ (L.P.zip Q).map (fun s => (s.1, inA s.2 x)) → s.2 y ≤ (dgt L.t s.1.A (L.Ol mi (dist x y) + k) : Int) := fun y _ k h s hs => by
    obtain ⟨s', h', rfl⟩ := List.mem_map.mp hs
    exact brT_sound hq (dist_lt x y) h h'
  apply fin
  rw [hcx] at hc0
  cases mi with
  | false =>
    have hc : code 8 (rel x) = c0 := hc0
    refine loc_case hG ho (fun x => x) (fun _ _ => rfl) x J hl2 (fun i hi => by rw [← hc]; exact uncode_code (rel_lt x) i hi) _ N (Z := (L.P.zip Q).map fun s => (s.1, inA s.2 x)) hZ hV fun y hy => ?_
    obtain ⟨k, h4, h5⟩ := h3 y hy
    exact ⟨L.O.getD (dist x y) 0 + k, dist x y, code 8 (rel y), ⟨dist_lt x y, k, h4, rfl⟩, rfl, fun i hi => uncode_code (rel_lt y) i hi, h5, hA y hy k h4⟩
  | true =>
    have hc : revc 8 (code 8 (rel x)) = c0 := hc0
    refine loc_case hG ho rf (co_rf hG hR) x J hl2 (fun i hi => ?_) _ N (Z := (L.P.zip Q).map fun s => (s.1, inA s.2 x)) hZ hV fun y hy => ?_
    · rw [← hc, rel_rf x i hi]
      show uncode (code 8 fun i => uncode (code 8 (rel x)) (8 - 1 - i)) i = _
      rw [uncode_code (fun i _ => uncode_lt _ _) i hi, uncode_code (rel_lt x) _ (by omega)]
    obtain ⟨k, h4, h5⟩ := h3 y hy
    have h7 := h4
    have h4 : ((L.E.getD ((8 - dist x y) % 8) []).map (revc 8))[k]? = some (code 8 (rel y)) := h4
    rw [List.getElem?_map] at h4
    cases h6 : (L.E.getD ((8 - dist x y) % 8) [])[k]? with
    | none => rw [h6] at h4; exact absurd h4 (by simp)
    | some c =>
      rw [h6] at h4
      have h4 : revc 8 c = code 8 (rel y) := by simpa using h4
      refine ⟨L.O.getD ((8 - dist x y) % 8) 0 + k, (8 - dist x y) % 8, c, ⟨Nat.mod_lt _ (Nat.succ_pos _), k, h6, rfl⟩, (dist_rf x y).symm, fun i hi => ?_, h5, hA y hy k h7⟩
      · rw [rel_rf y i hi, ← uncode_code (rel_lt y) (8 - 1 - i) (by omega), ← h4]
        show _ = uncode (code 8 fun i => uncode c (8 - 1 - i)) (8 - 1 - i)
        rw [uncode_code (fun i _ => uncode_lt _ _) _ (by omega), show 8 - 1 - (8 - 1 - i) = i by omega]

/-! ### Diagonal and sums -/
theorem Om_self (ho : ∀ e, e ∈ C.opt → e.g < 8 ∧ e.k < 6) (x : Ty 8) : C.Om x x = if (get C.opt (code 8 (rel x))).isSome = true then 1 else 0 := by
  unfold Om wcl
  cases h2 : get C.opt (code 8 (rel x)) with
  | none => rw [ite_eq_right (by rw [cno_none h2]; omega)]; rfl
  | some e =>
    obtain ⟨k1, _⟩ := cno_some h2
    obtain ⟨g1, l1⟩ := ho e (get_some h2).1
    have hx := x.g.isLt
    have t1 : (x.g.val + 8 - e.g) % 8 < 8 := Nat.mod_lt _ (by omega)
    rw [ite_eq_left (by rw [k1]; omega), ite_eq_left rfl]; rfl
variable {KA KB : List Nat}
theorem Om_pm (h : C.Facts) (hK : cluT C.opt 8 KA KB = true) : ∀ (w : List Bool) (x y : Ty 8), C.Om (pm w x) (pm w y) = C.Om x y
  | [], _, _ => rfl
  | b :: w, x, y => by rw [pm_cons b w x, pm_cons b w y, Om_pm h hK w]; exact wcl_step h.opt hK b x y
theorem miss_pm (h : C.Facts) (hK : cluT C.opt 8 KA KB = true) : ∀ (w : List Bool) (T : List (Ty 8)), MissL C.opt T → MissL C.opt (T.map (pm w))
  | [], T, hT => by
    have : pm [] = (id : Ty 8 → Ty 8) := by funext x; rfl
    rw [this, List.map_id]; exact hT
  | b :: w, T, hT => by
    have := miss_pm h hK w _ (miss_step h.opt hK b hT)
    rw [List.map_map] at this
    have e : pm w ∘ pm [b] = (pm (b :: w) : Ty 8 → Ty 8) := by funext x; exact (pm_cons b w x).symm
    rw [e] at this; exact this
theorem qq_pm (h : C.Facts) : ∀ (w : List Bool) (x : Ty 8), C.In (code 8 (rel x)) → C.qq (pm w x) = C.qq x
  | [], _, _ => rfl
  | b :: w, x, hx => by
    obtain ⟨h1, h2⟩ := ix_step h b x hx
    rw [pm_cons, qq_pm h w _ h1]
    unfold qq; rw [h2, (h.act b _ hx.1).2.2]
theorem Sl_pm (hG : Geo 8) (h : C.Facts) (hK : cluT C.opt 8 KA KB = true) (s : Nat × Nat × Nat) (w : List Bool) (x y : Ty 8) (hx : C.In (code 8 (rel x))) (hy : C.In (code 8 (rel y))) : C.Sl s (pm w x) (pm w y) = C.Sl s x y := by
  unfold Sl; rw [co_pm hG, P_pm, Om_pm h hK, qq_pm h w x hx, qq_pm h w y hy]
theorem om_nonneg (h : C.Facts) {T : List (Ty 8)} (hT : MissL C.opt T) : 0 ≤ dsum C.Om T := dsum_wcl _ _ T (6 * 8) fun c hc => by
  obtain ⟨p, hp, hq⟩ := hT c hc
  refine ⟨p, hp, fun x hx e => ⟨hq x hx e, ?_⟩⟩
  have e : cno C.opt x = c := e
  show par C.opt x < 3
  cases h1 : get C.opt (code 8 (rel x)) with
  | none => rw [cno_none h1] at e; omega
  | some e' => rw [(cno_some h1).2]; exact h.part e' (get_some h1).1

/-- the action of a word on the blocks -/
def blk (C : DC) : List Bool → Nat → Nat
  | [], k => k
  | b :: w, k => blk C w ((C.mb b).getD k 0)
/-- every block can be mapped to the block of the representatives -/
def covT (C : DC) : Bool := (List.range 6).all fun k => wrd.any fun w => Nat.beq (blk C w k) 0
theorem bew_blk (h : C.Facts) : ∀ (w : List Bool) (j : Nat), j < C.N → C.bew w j = blk C w (j / C.Q) * C.Q + j % C.Q
  | [], j, _ => by show j = j / C.Q * C.Q + j % C.Q; rw [Nat.mul_comm]; exact (Nat.div_add_mod j C.Q).symm
  | b :: w, j, hj => by
    have hQ := h.q0
    have e : C.be b j = (C.mb b).getD (j / C.Q) 0 * C.Q + j % C.Q := rfl
    have hr : j % C.Q < C.Q := Nat.mod_lt _ hQ
    have d1 : ((C.mb b).getD (j / C.Q) 0 * C.Q + j % C.Q) / C.Q = (C.mb b).getD (j / C.Q) 0 := by rw [Nat.mul_comm, Nat.mul_add_div hQ, Nat.div_eq_of_lt hr, Nat.add_zero]
    have d2 : ((C.mb b).getD (j / C.Q) 0 * C.Q + j % C.Q) % C.Q = j % C.Q := by rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hr]
    show C.bew w (C.be b j) = _
    rw [bew_blk h w _ (h.act b j hj).1, e, d1, d2]; rfl
theorem cover_sound (h : C.Facts) (hv : covT C = true) (x : Ty 8) (hx : C.In (code 8 (rel x))) : ∃ w, C.In (code 8 (rel (pm w x))) ∧ C.ix (code 8 (rel (pm w x))) < C.Q := by
  have hk : C.ix (code 8 (rel x)) / C.Q < 6 := by rw [Nat.div_lt_iff_lt_mul h.q0]; exact hx.1
  have h1 := List.all_eq_true.mp hv _ (List.mem_range.mpr hk)
  rw [List.any_eq_true] at h1
  obtain ⟨w, _, h2⟩ := h1
  obtain ⟨h3, h4⟩ := ix_pm h w x hx
  refine ⟨w, h3, ?_⟩
  rw [h4, bew_blk h w _ hx.1, Nat.eq_of_beq_eq_true h2, Nat.zero_mul, Nat.zero_add]
  exact Nat.mod_lt _ h.q0
/-- the inequality for the diagonal is tested for the element `i` -/
def Dg (C : DC) (i : Nat) : Prop := ∃ S R, i ∈ R ∧ C.deadT S R = true
theorem diag_sound (h : C.Facts) (hc : C.Cap) (hK : cluT C.opt 8 KA KB = true) (hv : covT C = true) (hd : ∀ i, i < C.Q → Dg C i) (x : Ty 8) (hx : C.In (code 8 (rel x))) : C.P x x + C.mu * C.Om x x ≤ C.qq x := by
  obtain ⟨w, h1, h2⟩ := cover_sound h hv x hx
  rw [← P_pm w x x, ← Om_pm h hK w x x, ← qq_pm h w x hx]
  generalize pm w x = x at *
  obtain ⟨S, R, hR, ht⟩ := hd _ h2
  have h4 := (dead_get ht hR).1
  have hN : C.ix (code 8 (rel x)) < C.N := h1.1
  rw [h1.2] at h4
  have n1 : dgt C.t C.nsK (16 * C.ix (code 8 (rel x))) = C.ls path (C.ix (code 8 (rel x))) := (dgt_nsK h hc (by omega)).2 _ hN 0 (by decide)
  have n2 : dgt C.t (C.rowK (C.ix (code 8 (rel x)))) (16 * C.ix (code 8 (rel x))) = C.rz 0 path (C.ix (code 8 (rel x))) (C.ix (code 8 (rel x))) := (dgt_rowK h hc hN).2 _ hN 0 (by decide)
  rw [n1, n2] at h4
  have h5 := P0_parts (C := C) 0 (C.ix (code 8 (rel x))) (C.ix (code 8 (rel x)))
  have k0' : ((6 * (C.idx.length * (C.off * C.off)) : Nat) : Int) = (C.k0 : Int) := rfl
  rw [k0', Int.mul_add] at h5
  have h6 := Int.ofNat_le.mpr h4
  simp only [Int.natCast_add, Int.natCast_mul, Int.cast_ofNat_Int] at h6
  have e0 : dist x x = 0 := by unfold dist; rw [ite_eq_left (Nat.le_refl _)]; omega
  have e1 : C.P x x = C.P0 0 (C.ix (code 8 (rel x))) (C.ix (code 8 (rel x))) := by
    rw [P_eq, e0]; unfold P0; apply lsum_ext; intro w
    unfold nu; rw [(ix_pm h w x h1).2]
  rw [e1, Om_self h.opt]
  unfold qq
  cases h7 : (get C.opt (code 8 (rel x))).isSome with
  | true => rw [h7] at h6; rw [ite_eq_left rfl, Int.mul_one]; simp only [Bool.cond_true] at h6; omega
  | false => rw [h7] at h6; rw [ite_eq_right (by decide), Int.mul_zero]; simp only [Bool.cond_false] at h6; omega

/-- The sum of all slacks, if the inequality belongs to the length of the list. -/
theorem sum_Sl (T : List (Ty 8)) (hT : 0 ≤ dsum C.Om T) (hd : ∀ x, x ∈ T → C.P x x + C.mu * C.Om x x ≤ C.qq x) (s : Nat × Nat × Nat) (hs : (s.1 : Int) = 2 * (s.2.1 * ((T.length : Int) - 1))) :
    2 * pairs (C.Sl s) T ≤ 2 * (s.1 * (C.M * pairs (fun x y => (Ty.co x y : Int)) T)) - s.1 * (s.2.2 * ((T.length : Int) * T.length - T.length)) := by
  have e1 : pairs (fun x y : Ty 8 => (s.1 : Int) * (s.2.2 + (C.P x y + C.mu * C.Om x y)) + s.2.1 * (C.qq x + C.qq y)) T
      = s.1 * (pairs (fun _ _ => (s.2.2 : Int)) T + pairs (fun x y => C.P x y + C.mu * C.Om x y) T) + s.2.1 * (((T.length : Int) - 1) * lsum C.qq T) := by
    rw [pairs_add (fun x y : Ty 8 => (s.1 : Int) * (s.2.2 + (C.P x y + C.mu * C.Om x y))), pairs_smul, pairs_smul, pairs_two, pairs_add (fun _ _ : Ty 8 => (s.2.2 : Int))]
  have e0 : pairs (C.Sl s) T + pairs (fun x y : Ty 8 => (s.1 : Int) * (s.2.2 + (C.P x y + C.mu * C.Om x y)) + s.2.1 * (C.qq x + C.qq y)) T = s.1 * (C.M * pairs (fun x y => (Ty.co x y : Int)) T) := by
    rw [← pairs_add, ← pairs_smul, ← pairs_smul]
    have : (fun x y : Ty 8 => C.Sl s x y + ((s.1 : Int) * (s.2.2 + (C.P x y + C.mu * C.Om x y)) + s.2.1 * (C.qq x + C.qq y))) = fun x y => (s.1 : Int) * (C.M * (Ty.co x y : Int)) := by
      funext x y; unfold Sl; omega
    rw [this]
  rw [e1] at e0
  have h2 := pairs_const (s.2.2 : Int) T
  have sym : ∀ x y : Ty 8, C.P x y + C.mu * C.Om x y = C.P y x + C.mu * C.Om y x := fun x y => by unfold Om; rw [P_symm, wcl_symm]
  have h3 := dsum_eq_pairs (fun x y : Ty 8 => C.P x y + C.mu * C.Om x y) sym T
  rw [dsum_add C.P, dsum_smul] at h3
  have h4 := dsum_P (C := C) T
  have h5 : 0 ≤ (C.mu : Int) * dsum C.Om T := Int.mul_nonneg (Int.natCast_nonneg _) hT
  have h6 := lsum_mono (L := T) hd
  generalize pairs (fun _ _ => (s.2.2 : Int)) T = A at *
  generalize pairs (fun x y : Ty 8 => C.P x y + C.mu * C.Om x y) T = B at *
  generalize lsum (fun x : Ty 8 => C.P x x + C.mu * C.Om x x) T = D at *
  generalize lsum C.qq T = Q at *
  generalize pairs (fun x y : Ty 8 => (Ty.co x y : Int)) T = c at *
  generalize pairs (C.Sl s) T = Z at *
  generalize (T.length : Int) = n at *
  have h7 : -Q ≤ 2 * B := by omega
  have h8 : (s.1 : Int) * -Q ≤ s.1 * (2 * B) := Int.mul_le_mul_of_nonneg_left h7 (Int.natCast_nonneg _)
  have e2 : (s.1 : Int) * (2 * B) = 2 * (s.1 * B) := by grind
  have e3 : (s.1 : Int) * (A + B) = s.1 * A + s.1 * B := Int.mul_add _ _ _
  have e4 : (s.1 : Int) * (s.2.2 * (n * n - n)) = 2 * (s.1 * A) := by rw [← h2]; grind
  have e5 : (s.1 : Int) * -Q = -(2 * (s.2.1 * ((n - 1) * Q))) := by rw [hs]; grind
  rw [e4]
  rw [e3] at e0
  rw [e2, e5] at h8
  omega

/-! ### All roots -/
theorem stage (hG : Geo 8) (h : C.Facts) (hc : C.Cap) (hK : cluT C.opt 8 KA KB = true) (hv : covT C = true) (hd : ∀ i, i < C.Q → Dg C i)
    {n : Nat} {s0 : Nat × Nat × Nat} (hs : (s0.1 : Int) = 2 * (s0.2.1 * ((n : Int) - 1))) (hn : 0 < n) {B : Int} (hb : ∀ o, o < C.Q → C.Bad n B s0 o)
    (T : List (Ty 8)) (hT : MissL C.opt T) (hD : ∀ y, y ∈ T → C.In (code 8 (rel y))) (hl : T.length = n) : B < pairs (fun x y => (Ty.co x y : Int)) T := by
  rcases Int.lt_or_le B (pairs (fun x y => (Ty.co x y : Int)) T) with h0 | h0
  · exact h0
  exfalso
  obtain ⟨x, J, p, h1⟩ := exists_root (C.Sl s0) (Sl_symm s0) T (by omega)
  have h2 := sum_Sl T (om_nonneg h hT) (fun x hx => diag_sound h hc hK hv hd x (hD x hx)) s0 (by rw [hl]; exact hs)
  rw [hl] at h1 h2
  have h3 : (n : Int) * lsum (C.Sl s0 x) J ≤ C.W n B s0 := by
    have h4 : (s0.1 : Int) * (C.M * pairs (fun x y => (Ty.co x y : Int)) T) ≤ s0.1 * (C.M * B) :=
      Int.mul_le_mul_of_nonneg_left (Int.mul_le_mul_of_nonneg_left h0 (Int.natCast_nonneg _)) (Int.natCast_nonneg _)
    unfold W; omega
  have hx : x ∈ T := p.mem_iff.mpr List.mem_cons_self
  obtain ⟨w, h4, h5⟩ := cover_sound h hv x (hD x hx)
  have e1 : (x :: J).map (pm w) = pm w x :: J.map (pm w) := rfl
  have hJ : ∀ y, y ∈ J → C.In (code 8 (rel y)) := fun y hy => hD y (p.mem_iff.mpr (List.mem_cons_of_mem _ hy))
  refine hb _ h5 (pm w x) (J.map (pm w)) h4 rfl ?_ (fun y hy => ?_) ?_ ?_ ?_
  · rw [← e1]; apply miss_pm h hK w
    intro c hc
    obtain ⟨q, h5, h6⟩ := hT c hc
    exact ⟨q, h5, fun y hy => h6 y (p.mem_iff.mpr hy)⟩
  · obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hy
    exact (ix_pm h w z (hJ z hz)).1
  · rw [List.length_map]; have := p.length_eq; rw [List.length_cons] at this; omega
  · rw [lsum_map]
    have e2 : lsum (fun y => C.Sl s0 (pm w x) (pm w y)) J = lsum (C.Sl s0 x) J := lsum_congr fun y hy => Sl_pm hG h hK s0 w x y (hD x hx) (hJ y hy)
    rw [e2]; exact h3
  · rw [← e1, pairs_map]
    have e2 : (fun a b => (Ty.co (pm w a) (pm w b) : Int)) = fun a b : Ty 8 => (Ty.co a b : Int) := by funext a b; rw [co_pm hG]
    rw [e2, ← pairs_perm _ (fun x y => by rw [Ty.co_symm]) p]; exact h0

/-! ### Roots that belong to a cluster -/
/-- the lists contain only page functions that belong to the part `p` of the cluster of the root `r` -/
def exT (C : DC) (r p : Nat) (Ex : List (List Nat)) : Bool :=
  (List.range 8).all fun d => (Ex.getD d []).all fun c => match get C.opt r, get C.opt c with
    | some a, some b => and (Nat.beq a.k b.k) (and (Nat.beq (Nat.mod (Nat.add a.g d) 8) b.g) (and (Nat.beq b.p p) (not (Nat.beq a.p p))))
    | _, _ => false
theorem exT_sound (h : C.Facts) {r p : Nat} {Ex : List (List Nat)} (ht : exT C r p Ex = true) {x y : Ty 8} (hx : code 8 (rel x) = r) (hy : code 8 (rel y) ∈ Ex.getD (dist x y) []) :
    cno C.opt y = cno C.opt x ∧ par C.opt y = p := by
  have h1 := List.all_eq_true.mp (List.all_eq_true.mp ht (dist x y) (List.mem_range.mpr (dist_lt x y))) _ hy
  cases h2 : get C.opt r with
  | none => rw [h2] at h1; simp at h1
  | some a => cases h3 : get C.opt (code 8 (rel y)) with
    | none => rw [h2, h3] at h1; simp at h1
    | some b =>
      rw [h2, h3] at h1
      have h1 : (Nat.beq a.k b.k && (Nat.beq (Nat.mod (Nat.add a.g (dist x y)) 8) b.g && (Nat.beq b.p p && !Nat.beq a.p p))) = true := h1
      rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at h1
      obtain ⟨h4, h5, h6, h7⟩ := h1
      have h8 := wcl_sgn h.opt x y
      have e : sgn C.opt 8 (dist x y) (code 8 (rel x)) (code 8 (rel y)) = 0 := by
        unfold sgn; rw [hx, h2, h3]
        show sg2 8 (dist x y) a b = 0
        unfold sg2
        rw [h4, h5, Nat.eq_of_beq_eq_true h6, h7]; rfl
      rw [e] at h8
      refine ⟨?_, by rw [(cno_some h3).2]; exact Nat.eq_of_beq_eq_true h6⟩
      apply Classical.byContradiction; intro h9
      unfold wcl at h8
      rw [ite_eq_right fun h10 => h9 h10.1.symm] at h8
      exact absurd h8 (by decide)
/-- a list that misses a part of the cluster of the root: one case for each of the other two parts -/
theorem bad_split (h : C.Facts) {n o : Nat} {B : Int} {s0 : Nat × Nat × Nat} {a : Opt} (ha : get C.opt (C.cdA o) = some a) (Ex : Nat → List (List Nat)) (hE : ∀ p, p < 3 → p ≠ a.p → exT C (C.cdA o) p (Ex p) = true)
    (H : ∀ p, p < 3 → p ≠ a.p → ∀ (x : Ty 8) (J : List (Ty 8)), C.In (code 8 (rel x)) → C.ix (code 8 (rel x)) = o → (∀ y, y ∈ J → code 8 (rel y) ∉ (Ex p).getD (dist x y) []) → (∀ y, y ∈ J → C.In (code 8 (rel y))) →
      J.length + 1 = n → (n : Int) * lsum (C.Sl s0 x) J ≤ C.W n B s0 → pairs (fun x y => (Ty.co x y : Int)) (x :: J) ≤ B → False) : C.Bad n B s0 o := by
  intro x J hI hx hM hD hl hW hB
  have hcx : code 8 (rel x) = C.cdA o := by rw [← hx]; exact hI.2.symm
  have ha' : get C.opt (code 8 (rel x)) = some a := by rw [hcx]; exact ha
  obtain ⟨k1, k2⟩ := cno_some ha'
  obtain ⟨g1, l1⟩ := h.opt a (get_some ha').1
  have hg := x.g.isLt
  have t1 : (x.g.val + 8 - a.g) % 8 < 8 := Nat.mod_lt _ (by omega)
  obtain ⟨p, hp, hq⟩ := hM (cno C.opt x) (by rw [k1]; omega)
  have hpa : p ≠ a.p := fun e => hq x List.mem_cons_self rfl (by rw [k2, e])
  refine H p hp hpa x J hI hx (fun y hy hy' => ?_) hD hl hW hB
  obtain ⟨h1, h2⟩ := exT_sound h (hE p hp hpa) hcx hy'
  exact hq y (List.mem_cons_of_mem _ hy) h1 h2
end DC
end BookCrossing.Cyclic
