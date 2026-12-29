import BookCrossing.Cyclic.RootSet
/-! From the tests for the roots to all lists of a fixed length (`all_lists`). -/
namespace BookCrossing.Cyclic
open BookCrossing BookCrossing.Check
open BookCrossing.Num (sumN)

/-- the same type in another gap; for this type, `y` has the distance `g + dist x y` -/
def shg {m : Nat} (g : Nat) (x : Ty m) : Ty m := ⟨⟨(x.g.val + m - g) % m, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) x.g.isLt)⟩, x.f⟩
theorem dist_shg {m g : Nat} (hg : g < m) (x y : Ty m) : dist (shg g x) y = (g + dist x y) % m := by
  have hx := x.g.isLt
  have hy := y.g.isLt
  have l := dist_lt x y
  have h1 : (shg g x).g.val = if x.g.val + m - g < m then x.g.val + m - g else x.g.val + m - g - m := mod_two (by omega)
  rw [mod_two (show g + dist x y < 2 * m by omega)]
  unfold dist
  rw [h1]
  (repeat' split) <;> omega
theorem code_uncode (c : Nat) : ∀ d, code d (uncode c) = c % 3 ^ d
  | 0 => by simp [code, Nat.mod_one]
  | d + 1 => by
    show code d (uncode c) + c / 3 ^ d % 3 * 3 ^ d = _
    rw [code_uncode c d, Nat.pow_succ, Nat.mod_mul, Nat.mul_comm (c / 3 ^ d % 3)]
theorem allL_of {ι : Type} {p : ι → Bool} : ∀ {L : List ι}, (∀ a, a ∈ L → p a = true) → allL p L = true
  | [], _ => rfl
  | a :: L, h => by
    show (p a && allL p L) = true
    rw [Bool.and_eq_true]; exact ⟨h a (by simp), allL_of fun b hb => h b (by simp [hb])⟩

namespace FC
variable {C : FC} {KA KB : List Nat}
/-- there is no list with `n` elements and at most `B` crossings whose root has the page function `c` -/
def Bad (C : FC) (n : Nat) (B : Int) (s0 : Nat × Nat × Nat) (c : Nat) : Prop :=
  ∀ (x : Ty C.m) (J : List (Ty C.m)), code C.m (rel x) = c → J.length + 1 = n → (n : Int) * lsum (Sl C s0 x) J ≤ W C n B s0 → pairs (fun x y => (Ty.co x y : Int)) (x :: J) ≤ B → False
/-- every list of `n` types of the set has more than `B` crossings -/
def SetB (C : FC) (E : Nat → List Nat) (n : Nat) (B : Int) : Prop :=
  ∀ (x : Ty C.m) (T : List (Ty C.m)), T.length = n → (∀ y, y ∈ T → code C.m (rel y) ∈ E (dist x y)) → B < pairs (fun x y => (Ty.co x y : Int)) T
/-- every list of `n` types with a type that has the page function `c` and the gap `g` in the set, and whose other types belong to the set, has more than `B` crossings -/
def RootB (C : FC) (E : Nat → List Nat) (n : Nat) (B : Int) (c g : Nat) : Prop :=
  ∀ (x : Ty C.m) (J : List (Ty C.m)), code C.m (rel x) = c → J.length + 1 = n → (∀ y, y ∈ J → code C.m (rel y) ∈ E ((g + dist x y) % C.m)) → B < pairs (fun x y => (Ty.co x y : Int)) (x :: J)
theorem root_of_set {E : Nat → List Nat} {n c g : Nat} {B : Int} (h : SetB C E n B) (hg : g < C.m) (hm : c ∈ E g) : RootB C E n B c g := fun x J hx hl hJ => by
  refine h (shg g x) (x :: J) (by rw [List.length_cons]; exact hl) fun y hy => ?_
  rw [dist_shg hg]
  rcases List.mem_cons.mp hy with e1 | e1
  · have e0 : dist x x = 0 := by unfold dist; rw [ite_eq_left (Nat.le_refl _)]; omega
    rw [e1, e0, Nat.add_zero, Nat.mod_eq_of_lt hg, hx]; exact hm
  · exact hJ y e1
/-- roots with large slacks -/
theorem bad_dead (h : C.Facts) (hG : Geo C.m) {E : Nat → List Nat} {R : List RI} (ht : C.rootsT E R = true) {r : RI} (hr : r ∈ R) {n a e l l' : Nat} {B : Int} (he : (a, e, l') ∈ r.z) (hs : (a, e, l') ∈ C.sup)
    (hn : W C n B (a, e, l) < n * (((n : Int) - 1) * (a * ((l' : Int) - l)))) : Bad C n B (a, e, l) r.c := by
  intro x J hx hl hW _
  have h1 : ∀ y, y ∈ J → (a : Int) * ((l' : Int) - l) ≤ Sl C (a, e, l) x y := fun y _ => by
    have h2 := rootsT_all h hG ht hr he hs hx y
    rw [Sl_lam a e l l']; omega
  have h2 := lsum_mono h1
  rw [lsum_const] at h2
  have h3 := Int.mul_le_mul_of_nonneg_left h2 (Int.natCast_nonneg n)
  have e1 : (J.length : Int) = (n : Int) - 1 := by omega
  rw [e1, Int.mul_comm ((a : Int) * _)] at h3
  omega
/-- roots for which all other types belong to a set -/
theorem bad_set (h : C.Facts) (hG : Geo C.m) {E : Nat → List Nat} {R : List RI} (ht : C.rootsT E R = true) {r : RI} (hr : r ∈ R) {n a e l l' g : Nat} {B : Int} (he0 : (a, e, l) ∈ r.z)
    (he : ((a, e, l'), g) ∈ r.es) (hs0 : (a, e, l) ∈ C.sup) (hs : (a, e, l') ∈ C.sup) (hB : RootB C E n B r.c g) (hl' : l ≤ l') (n1 : W C n B (a, e, l) < n * (a * ((l' : Int) - l))) : Bad C n B (a, e, l) r.c := by
  intro x J hx hl hW h0
  have hv : (0 : Int) ≤ a * ((l' : Int) - l) := Int.mul_nonneg (Int.natCast_nonneg _) (by omega)
  have h2 : ∀ y, y ∈ J → 0 ≤ Sl C (a, e, l) x y := fun y _ => rootsT_all h hG ht hr he0 hs0 hx y
  have h3 : ∀ y, y ∈ J → code C.m (rel y) ∈ E ((g + dist x y) % C.m) := fun y hy => by
    rcases rootsT_set h hG ht hr he hs hx y with h4 | h4
    · exact h4
    · exfalso
      rw [Sl_lam a e l' l] at h4
      obtain ⟨A, pA⟩ := perm_cons hy
      have h5 : 0 ≤ lsum (Sl C (a, e, l) x) A := lsum_nonneg fun z hz => h2 z (pA.mem_iff.mpr (List.mem_cons_of_mem _ hz))
      rw [lsum_perm _ pA] at hW
      simp only [lsum] at hW
      have e1 : (a : Int) * ((l : Int) - l') = -(a * ((l' : Int) - l)) := by rw [← Int.mul_neg]; congr 1; omega
      have h6 : (n : Int) * (a * ((l' : Int) - l)) ≤ n * (Sl C (a, e, l) x y + lsum (Sl C (a, e, l) x) A) := Int.mul_le_mul_of_nonneg_left (by omega) (Int.natCast_nonneg n)
      omega
  have h4 := hB x J hx hl h3
  omega

/-! ### All roots -/
theorem stage (h : C.Facts) (hK : cluT C.opt C.m KA KB = true) (hP : ∀ e, e ∈ C.opt → e.p < 3) {R : List Nat} (hc : coverT C R = true) (hd : diagT C R = true)
    {n : Nat} {s0 : Nat × Nat × Nat} (hs : (s0.1 : Int) = 2 * (s0.2.1 * ((n : Int) - 1))) (hn : 0 < n) {B : Int} (hb : ∀ c, c ∈ R → Bad C n B s0 c)
    (T : List (Ty C.m)) (hT : MissL C.opt T) (hl : T.length = n) : B < pairs (fun x y => (Ty.co x y : Int)) T := by
  rcases Int.lt_or_le B (pairs (fun x y => (Ty.co x y : Int)) T) with h0 | h0
  · exact h0
  exfalso
  obtain ⟨x, J, p, h1⟩ := exists_root (Sl C s0) (Sl_symm s0) T (by omega)
  have h2 := sum_Sl T (om_nonneg hP hT) (fun x _ => diag_sound h hK hc hd x) s0 (by rw [hl]; exact hs)
  rw [hl] at h1 h2
  have h3 : (n : Int) * lsum (Sl C s0 x) J ≤ W C n B s0 := by
    have h4 : (s0.1 : Int) * (C.M * pairs (fun x y => (Ty.co x y : Int)) T) ≤ s0.1 * (C.M * B) :=
      Int.mul_le_mul_of_nonneg_left (Int.mul_le_mul_of_nonneg_left h0 (Int.natCast_nonneg _)) (Int.natCast_nonneg _)
    unfold W; omega
  obtain ⟨w, h5⟩ := cover_sound hc x
  refine hb _ h5 (pm w x) (J.map (pm w)) rfl ?_ ?_ ?_
  · rw [List.length_map]; have := p.length_eq; rw [List.length_cons] at this; omega
  · rw [lsum_map]
    have e2 : lsum (fun y => Sl C s0 (pm w x) (pm w y)) J = lsum (Sl C s0 x) J := lsum_ext (fun y => Sl_pm h hK s0 w x y) J
    rw [e2]; exact h3
  · have e1 : (x :: J).map (pm w) = pm w x :: J.map (pm w) := rfl
    rw [← e1, pairs_map]
    have e2 : (fun a b => (Ty.co (pm w a) (pm w b) : Int)) = fun a b : Ty C.m => (Ty.co a b : Int) := by funext a b; rw [co_pm h.geo]
    rw [e2, ← pairs_perm _ (fun x y => by rw [Ty.co_symm]) p]; exact h0

/-- what has to be shown for the page function `c` of a root -/
def Gd (C : FC) (s0 : Nat × Nat × Nat) (n : Nat) (B : Int) (c : Nat) : Prop := C.dg (bif C.isO c then C.mu else 0) c = true ∧ Bad C n B s0 c
def eqT (s t : Nat × Nat × Nat) : Bool := and (Nat.beq s.1 t.1) (and (Nat.beq s.2.1 t.2.1) (Nat.beq s.2.2 t.2.2))
theorem eqT_eq {s t : Nat × Nat × Nat} (h : eqT s t = true) : s = t := by
  unfold eqT at h
  rw [Bool.and_eq_true, Bool.and_eq_true] at h
  obtain ⟨s1, s2, s3⟩ := s
  obtain ⟨t1, t2, t3⟩ := t
  exact Prod.ext (Nat.eq_of_beq_eq_true h.1) (Prod.ext (Nat.eq_of_beq_eq_true h.2.1) (Nat.eq_of_beq_eq_true h.2.2))
/-- the entries of roots with large slacks -/
def okZ (C : FC) (s2 : Nat × Nat × Nat) (Q : List RI) : Bool := Q.all fun r => and (Nat.blt r.c (Nat.pow 3 C.m)) (r.z.any fun s => eqT s s2)
/-- the entries of roots whose types belong to a set, which also contains the root -/
def okE (C : FC) (E : Nat → List Nat) (s0 s1 : Nat × Nat × Nat) (Q : List RI) : Bool :=
  Q.all fun r => and (Nat.blt r.c (Nat.pow 3 C.m)) (and (r.z.any fun s => eqT s s0) (r.es.any fun q => and (eqT q.1 s1) (and (Nat.blt q.2 C.m) ((E q.2).any fun c => Nat.beq c r.c))))
/-- constants for lists of `n` types and the bound `B`: the slacks `a (l - l0)` belong to the inequality `(a, e, l)` -/
structure Num (C : FC) (n : Nat) (B : Int) (a e l0 l1 l2 : Nat) : Prop where
  s0 : (a, e, l0) ∈ C.sup
  s1 : (a, e, l1) ∈ C.sup
  s2 : (a, e, l2) ∈ C.sup
  ha : (a : Int) = 2 * (e * ((n : Int) - 1))
  hn : 0 < n
  h01 : l0 ≤ l1
  n1 : W C n B (a, e, l0) < n * (a * ((l1 : Int) - l0))
  n2 : W C n B (a, e, l0) < n * (((n : Int) - 1) * (a * ((l2 : Int) - l0)))
section
variable {n a e l0 l1 l2 : Nat} {B : Int} {E : Nat → List Nat} {Q : List RI}
theorem gd_dg (h : C.Facts) (ht : C.rootsT E Q = true) {r : RI} (hr : r ∈ Q) (hc : r.c < 3 ^ C.m) : C.dg (bif C.isO r.c then C.mu else 0) r.c = true :=
  (rootsT_row h ht hr (f := uncode r.c) (fun i _ => uncode_lt _ i) (by rw [code_uncode, Nat.mod_eq_of_lt hc]) (Nat.zero_le _)).1 rfl
theorem gd_dead (h : C.Facts) (hG : Geo C.m) (N : Num C n B a e l0 l1 l2) (ht : C.rootsT E Q = true) (hQ : okZ C (a, e, l2) Q = true) : ∀ c, c ∈ Q.map RI.c → Gd C (a, e, l0) n B c := fun c hc => by
  obtain ⟨r, h1, rfl⟩ := List.mem_map.mp hc
  have h2 := List.all_eq_true.mp hQ r h1
  rw [Bool.and_eq_true, List.any_eq_true] at h2
  obtain ⟨h3, s, h4, h5⟩ := h2
  rw [eqT_eq h5] at h4
  exact ⟨gd_dg h ht h1 (Nat.le_of_ble_eq_true h3), bad_dead h hG ht h1 h4 N.s2 N.n2⟩
theorem gd_set (h : C.Facts) (hG : Geo C.m) (N : Num C n B a e l0 l1 l2) (ht : C.rootsT E Q = true) (hQ : okE C E (a, e, l0) (a, e, l1) Q = true) (hB : SetB C E n B) : ∀ c, c ∈ Q.map RI.c → Gd C (a, e, l0) n B c := fun c hc => by
  obtain ⟨r, h1, rfl⟩ := List.mem_map.mp hc
  have h2 := List.all_eq_true.mp hQ r h1
  rw [Bool.and_eq_true, Bool.and_eq_true, List.any_eq_true, List.any_eq_true] at h2
  obtain ⟨h3, ⟨s, h4, h5⟩, ⟨q, h6, h7⟩⟩ := h2
  obtain ⟨q5, q9⟩ : _ ∧ _ := by rw [Bool.and_eq_true] at h7; exact h7
  rw [Bool.and_eq_true, List.any_eq_true] at q9
  obtain ⟨q6, c, q7, q8⟩ := q9
  rw [eqT_eq h5] at h4
  obtain ⟨t, g⟩ := q
  have q5 : t = (a, e, l1) := eqT_eq q5
  subst q5
  rw [Nat.eq_of_beq_eq_true q8] at q7
  exact ⟨gd_dg h ht h1 (Nat.le_of_ble_eq_true h3), bad_set h hG ht h1 h4 h6 N.s0 N.s1 (root_of_set hB (Nat.le_of_ble_eq_true q6) q7) N.h01 N.n1⟩
theorem gd_root (h : C.Facts) (hG : Geo C.m) (N : Num C n B a e l0 l1 l2) {r : RI} {g : Nat} (hc : r.c < 3 ^ C.m) (hr : r ∈ Q) (ht : C.rootsT E Q = true) (h0 : (a, e, l0) ∈ r.z) (h1 : ((a, e, l1), g) ∈ r.es) (hB : RootB C E n B r.c g) : Gd C (a, e, l0) n B r.c :=
  ⟨gd_dg h ht hr hc, bad_set h hG ht hr h0 h1 N.s0 N.s1 hB N.h01 N.n1⟩
/-- the bound for all lists of `n` types -/
theorem all_lists (h : C.Facts) (hK : cluT C.opt C.m KA KB = true) (hP : ∀ e, e ∈ C.opt → e.p < 3) (N : Num C n B a e l0 l1 l2) {R : List Nat} (hc : coverT C R = true) (ht : ∀ c, c ∈ R → Gd C (a, e, l0) n B c)
    (T : List (Ty C.m)) (hT : MissL C.opt T) (hl : T.length = n) : B < pairs (fun x y => (Ty.co x y : Int)) T :=
  stage h hK hP hc (allL_of fun c hc => (ht c hc).1) (s0 := (a, e, l0)) N.ha N.hn (fun c hc => (ht c hc).2) T hT hl
end
end FC
theorem mem_app {ι : Type} {P : ι → Prop} {A B : List ι} (h1 : ∀ c, c ∈ A → P c) (h2 : ∀ c, c ∈ B → P c) : ∀ c, c ∈ A ++ B → P c := fun c hc => (List.mem_append.mp hc).elim (h1 c) (h2 c)

/-! ### Certificates with a fixed root -/
/-- Every list with a root `x` whose other types belong to the list of a certificate with this root has more than `B` crossings. -/
theorem LocC.root_case (hG : Geo 8) (hR : Refl 8) {L : LocC} {c0 : Nat} (ho : L.Ok c0) (hp : L.P = []) (hk : L.k = 0) (mi : Bool) (x : Ty 8) (J : List (Ty 8)) (hc : code 8 (rel x) = bif mi then revc 8 c0 else c0) (hl : J.length = L.n) {B : Int}
    (hB : 2 * (L.K * B) + lsum (fun r : LC => (r.g : Int) * (r.a * r.b)) L.G < L.B * L.n) (hJ : ∀ y, y ∈ J → code 8 (rel y) ∈ L.El mi (dist x y)) : B < pairs (fun x y => (Ty.co x y : Int)) (x :: J) := by
  have fin : ∀ φ : Ty 8 → Ty 8, (∀ y z, Ty.co (φ y) (φ z) = Ty.co y z) → (∀ i, i < 8 → uncode c0 i = rel (φ x) i) → (∀ y, y ∈ J → ∃ c, c ∈ L.E.getD (dist (φ x) (φ y)) [] ∧ ∀ i, i < 8 → uncode c i = rel (φ y) i) → B < pairs (fun x y => (Ty.co x y : Int)) (x :: J) := fun φ hφ hx h => by
    obtain ⟨t, _, h2⟩ := loc_case hG ho φ hφ x J hl hx (fun _ => 0) 0 (Z := []) (fun p h' => by rw [hp] at h'; exact absurd h' List.not_mem_nil) (fun s h' => absurd h' List.not_mem_nil) fun y hy => by
      obtain ⟨c, h3, h4⟩ := h y hy
      obtain ⟨k, h5⟩ := List.mem_iff_getElem?.mp h3
      exact ⟨L.O.getD (dist (φ x) (φ y)) 0 + k, dist (φ x) (φ y), c, ⟨dist_lt _ _, k, h5, rfl⟩, rfl, h4, by rw [Nat.zero_mul]; exact Int.le_refl _, fun s h' => absurd h' List.not_mem_nil⟩
    rw [hk] at h2
    rcases Int.lt_or_le B (pairs (fun x y => (Ty.co x y : Int)) (x :: J)) with h0 | h0
    · exact h0
    · exfalso
      have h5 : (L.K : Int) * pairs (fun x y => (Ty.co x y : Int)) (x :: J) ≤ L.K * B := Int.mul_le_mul_of_nonneg_left h0 (Int.natCast_nonneg _)
      have h6 : 2 * (((0 : Nat) : Int) * t) = 0 := by simp
      omega
  cases mi with
  | false =>
    have hc : code 8 (rel x) = c0 := hc
    exact fin (fun y => y) (fun _ _ => rfl) (fun i hi => by rw [← hc]; exact uncode_code (rel_lt x) i hi) fun y hy => ⟨_, hJ y hy, fun i hi => uncode_code (rel_lt y) i hi⟩
  | true =>
    have hc : code 8 (rel x) = revc 8 c0 := hc
    refine fin rf (co_rf hG hR) (fun i hi => ?_) fun y hy => ?_
    · rw [rel_rf x i hi, ← uncode_code (rel_lt x) (8 - 1 - i) (by omega), hc]
      show _ = uncode (code 8 fun i => uncode c0 (8 - 1 - i)) (8 - 1 - i)
      rw [uncode_code (fun i _ => uncode_lt _ _) _ (by omega), show 8 - 1 - (8 - 1 - i) = i by omega]
    · have h1 : code 8 (rel y) ∈ (L.E.getD ((8 - dist x y) % 8) []).map (revc 8) := hJ y hy
      obtain ⟨c, h2, h3⟩ := List.mem_map.mp h1
      refine ⟨c, by rw [dist_rf]; exact h2, fun i hi => ?_⟩
      rw [rel_rf y i hi, ← uncode_code (rel_lt y) (8 - 1 - i) (by omega), ← h3]
      show _ = uncode (code 8 fun i => uncode c (8 - 1 - i)) (8 - 1 - i)
      rw [uncode_code (fun i _ => uncode_lt _ _) _ (by omega), show 8 - 1 - (8 - 1 - i) = i by omega]
end BookCrossing.Cyclic
