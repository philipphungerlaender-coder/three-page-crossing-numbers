import BookCrossing.Cyclic.Skip
/-!
Clusters of optimal types. A cluster has three parts; two types of the same cluster have no crossings if and only if they belong to different parts.
For a list of types that misses a part of every cluster the sum of `+ 1` over all pairs in the same part and `- 1` over all pairs in different parts of a cluster is not negative.
This term is added to the certificate.
-/
namespace BookCrossing.Cyclic
open BookCrossing BookCrossing.Check

/-! ### The cluster term -/
/-- 1 for two elements in the same part of a cluster, -1 for two elements in different parts of a cluster, 0 otherwise. `κ` is the number of the cluster (at least `N` for elements in no cluster), `π` the part. -/
def wcl {ι : Type} (N : Nat) (κ π : ι → Nat) (x y : ι) : Int := if κ x = κ y ∧ κ x < N then (if π x = π y then 1 else -1) else 0
theorem wcl_symm {ι : Type} (N : Nat) (κ π : ι → Nat) (x y : ι) : wcl N κ π x y = wcl N κ π y x := by
  unfold wcl
  by_cases h : κ x = κ y
  · by_cases h' : π x = π y
    · rw [h, h']
    · have a : (if π x = π y then (1 : Int) else -1) = -1 := ite_eq_right h'
      have b : (if π y = π x then (1 : Int) else -1) = -1 := ite_eq_right fun e => h' e.symm
      rw [h, a, b]
  · rw [ite_eq_right fun e => h e.1, ite_eq_right fun e => h e.1.symm]
/-- the sum over all pairs is a sum of squares, if a part of every cluster is missing -/
theorem dsum_wcl {ι : Type} (κ π : ι → Nat) (T : List ι) : ∀ N : Nat, (∀ c, c < N → ∃ p, p < 3 ∧ ∀ x, x ∈ T → κ x = c → π x ≠ p ∧ π x < 3) → 0 ≤ dsum (wcl N κ π) T
  | 0, _ => by
    have e : wcl 0 κ π = fun _ _ => 0 := by funext x y; exact ite_eq_right (by omega)
    rw [e, dsum_const]; simp
  | N + 1, h => by
    obtain ⟨p, hp, hq⟩ := h N (by omega)
    let ε : ι → Int := fun x => if κ x = N then (if π x = (p + 1) % 3 then 1 else -1) else 0
    have key : ∀ x, x ∈ T → ∀ y, y ∈ T → wcl N κ π x y + ((1 : Nat) : Int) * (ε x * ε y) ≤ wcl (N + 1) κ π x y := by
      intro x hx y hy
      have h1 := hq x hx
      have h2 := hq y hy
      by_cases cx : κ x = N
      · have h1 := h1 cx
        by_cases cy : κ y = N
        · have h2 := h2 cy
          have e1 : wcl N κ π x y = 0 := ite_eq_right (by omega)
          have e2 : wcl (N + 1) κ π x y = if π x = π y then 1 else -1 := ite_eq_left (by omega)
          have e3 : ε x = if π x = (p + 1) % 3 then 1 else -1 := ite_eq_left cx
          have e4 : ε y = if π y = (p + 1) % 3 then 1 else -1 := ite_eq_left cy
          rw [e1, e2, e3, e4]
          by_cases a : π x = (p + 1) % 3 <;> by_cases b : π y = (p + 1) % 3
          · rw [ite_eq_left a, ite_eq_left b, ite_eq_left (a.trans b.symm)]; decide
          · rw [ite_eq_left a, ite_eq_right b, ite_eq_right (by omega)]; decide
          · rw [ite_eq_right a, ite_eq_left b, ite_eq_right (by omega)]; decide
          · rw [ite_eq_right a, ite_eq_right b, ite_eq_left (by omega)]; decide
        · have e1 : wcl N κ π x y = 0 := ite_eq_right (by omega)
          have e2 : wcl (N + 1) κ π x y = 0 := ite_eq_right (by omega)
          have e4 : ε y = 0 := ite_eq_right cy
          rw [e1, e2, e4]; simp
      · have e3 : ε x = 0 := ite_eq_right cx
        have e : wcl (N + 1) κ π x y = wcl N κ π x y := by
          unfold wcl
          by_cases c : κ x = κ y ∧ κ x < N
          · rw [ite_eq_left c, ite_eq_left (by omega)]
          · rw [ite_eq_right c, ite_eq_right (by omega)]
        rw [e3, e]; simp
    have h1 := dsum_mono key
    rw [dsum_add (wcl N κ π)] at h1
    have h2 := dsum_sq 1 ε T
    have h3 := dsum_wcl κ π T N fun c hc => h c (by omega)
    omega

/-! ### Clusters of types -/
/-- an optimal page function: index, gap in the cluster, number of the permutation of the pages, part of the cluster -/
structure Opt where
  c : Nat
  g : Nat
  k : Nat
  p : Nat
/-- entry of the list for a page function -/
def get (L : List Opt) (c : Nat) : Option Opt := L.find? fun e => Nat.beq e.c c
theorem get_some {L : List Opt} {c : Nat} {e : Opt} (h : get L c = some e) : e ∈ L ∧ e.c = c :=
  ⟨List.mem_of_find?_eq_some h, Nat.eq_of_beq_eq_true (List.find?_some (p := fun e : Opt => Nat.beq e.c c) h)⟩
theorem get_of_mem {L : List Opt} {c : Nat} (h : c ∈ L.map Opt.c) : ∃ e, get L c = some e := by
  obtain ⟨e, h1, h2⟩ := List.mem_map.mp h
  cases h3 : get L c with
  | some e' => exact ⟨e', rfl⟩
  | none =>
    have := List.find?_eq_none.mp h3 e h1
    exact absurd (by rw [h2]; exact Nat.beq_refl c) this

/-- 1, plus 1 for two types in the same part of a cluster, minus 1 for two types in different parts of a cluster; the gaps have the distance `d` -/
def sg2 (m d : Nat) (a b : Opt) : Nat := bif and (Nat.beq a.k b.k) (Nat.beq (Nat.mod (Nat.add a.g d) m) b.g) then bif Nat.beq a.p b.p then 2 else 0 else 1
def sgn (L : List Opt) (m d a b : Nat) : Nat :=
  match get L a, get L b with
  | some e, some e' => sg2 m d e e'
  | _, _ => 1
theorem sg2_le (m d : Nat) (a b : Opt) : sg2 m d a b ≤ 2 := by
  unfold sg2
  cases and (Nat.beq a.k b.k) (Nat.beq (Nat.mod (Nat.add a.g d) m) b.g) <;> cases Nat.beq a.p b.p <;> decide
theorem sgn_le (L : List Opt) (m d a b : Nat) : sgn L m d a b ≤ 2 := by
  unfold sgn
  cases get L a with
  | none => exact Nat.le_succ 1
  | some e => cases get L b with
    | none => exact Nat.le_succ 1
    | some e' => exact sg2_le m d e e'

variable {m : Nat}
/-- number of the cluster of a type -/
def cno (L : List Opt) (x : Ty m) : Nat :=
  match get L (code m (rel x)) with
  | some e => ((x.g.val + m - e.g) % m) * 6 + e.k
  | none => 6 * m
/-- part of a type in its cluster -/
def par (L : List Opt) (x : Ty m) : Nat :=
  match get L (code m (rel x)) with
  | some e => e.p
  | none => 0
theorem cno_some {L : List Opt} {x : Ty m} {e : Opt} (h : get L (code m (rel x)) = some e) : cno L x = ((x.g.val + m - e.g) % m) * 6 + e.k ∧ par L x = e.p := by
  unfold cno par; rw [h]; exact ⟨rfl, rfl⟩
theorem cno_none {L : List Opt} {x : Ty m} (h : get L (code m (rel x)) = none) : cno L x = 6 * m := by unfold cno; rw [h]
theorem mod_two {a m : Nat} (h : a < 2 * m) : a % m = if a < m then a else a - m := by
  split
  · next c => exact Nat.mod_eq_of_lt c
  · next c => rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]

/-- the cluster term depends only on the distance of the gaps and on the two page functions -/
theorem wcl_sgn {L : List Opt} (hL : ∀ e, e ∈ L → e.g < m ∧ e.k < 6) (x y : Ty m) :
    wcl (6 * m) (cno L) (par L) x y = (sgn L m (dist x y) (code m (rel x)) (code m (rel y)) : Int) - 1 := by
  have hx := x.g.isLt
  have hy := y.g.isLt
  unfold wcl sgn
  cases h1 : get L (code m (rel x)) with
  | none => rw [ite_eq_right (by rw [cno_none h1]; omega)]; rfl
  | some e =>
    obtain ⟨k1, p1⟩ := cno_some h1
    obtain ⟨g1, l1⟩ := hL e (get_some h1).1
    have m1 := mod_two (a := x.g.val + m - e.g) (m := m) (by omega)
    have t1 : (x.g.val + m - e.g) % m < m := Nat.mod_lt _ (by omega)
    cases h2 : get L (code m (rel y)) with
    | none => rw [ite_eq_right (by rw [cno_none h2, k1]; omega)]; rfl
    | some e' =>
      obtain ⟨k2, p2⟩ := cno_some h2
      obtain ⟨g2, l2⟩ := hL e' (get_some h2).1
      have m2 := mod_two (a := y.g.val + m - e'.g) (m := m) (by omega)
      have l := dist_lt x y
      have m3 := mod_two (a := e.g + dist x y) (m := m) (by omega)
      have key : (cno L x = cno L y ∧ cno L x < 6 * m) ↔ (e.k = e'.k ∧ (e.g + dist x y) % m = e'.g) := by
        rw [k1, k2, m3]
        have a1 : ((x.g.val + m - e.g) % m * 6 + e.k = (y.g.val + m - e'.g) % m * 6 + e'.k ∧ (x.g.val + m - e.g) % m * 6 + e.k < 6 * m) ↔ (e.k = e'.k ∧ (x.g.val + m - e.g) % m = (y.g.val + m - e'.g) % m) := by omega
        rw [a1, m1, m2]
        unfold dist
        constructor
        · rintro ⟨h3, h4⟩; refine ⟨h3, ?_⟩; revert h4; (repeat' split) <;> omega
        · rintro ⟨h3, h4⟩; refine ⟨h3, ?_⟩; revert h4; (repeat' split) <;> omega
      show _ = (sg2 m (dist x y) e e' : Int) - 1
      unfold sg2
      rw [p1, p2, beq_eq, beq_eq, beq_eq]
      by_cases c1 : e.k = e'.k ∧ (e.g + dist x y) % m = e'.g
      · rw [ite_eq_left (key.mpr c1), decide_eq_true c1.1, show decide (Nat.mod (Nat.add e.g (dist x y)) m = e'.g) = true from decide_eq_true c1.2]
        by_cases c2 : e.p = e'.p
        · rw [ite_eq_left c2, decide_eq_true c2]; rfl
        · rw [ite_eq_right c2, decide_eq_false c2]; rfl
      · rw [ite_eq_right fun h => c1 (key.mp h)]
        have : (decide (e.k = e'.k) && decide (Nat.mod (Nat.add e.g (dist x y)) m = e'.g)) = false := by
          rw [← Bool.not_eq_true, Bool.and_eq_true, decide_eq_true_iff, decide_eq_true_iff]; exact c1
        rw [this]; rfl

namespace CC
variable (C : CC)
/-- check of the row of an optimal type: the slack is at least `mu` times the cluster term -/
noncomputable def rowW (mu : Nat) (L : List Opt) (d a : Nat) : Bool :=
  allC C.b (fun c x => or (Nat.ble (Nat.add (Nat.pow 2 C.c) mu) x) (Nat.ble (Nat.add (Nat.pow 2 C.c) (Nat.mul mu (sgn L C.m d a c))) (Nat.add x mu))) C.m 0 (C.row d (uncode a))
variable {C}
theorem rowW_sound (ho : C.Ok) {mu d a : Nat} {L : List Opt} (hc : C.cap d = true) (h : C.rowW mu L d a = true) (f' : Nat → Nat) (hf' : ∀ i, i < C.m → f' i < 3) :
    2 ^ C.c + mu * sgn L C.m d a (code C.m f') ≤ C.D d (uncode a) f' + mu := by
  have h1 := allC_sound C.b _ C.m 0 _ h f' hf'
  rw [Nat.zero_add, dig_row ho hc _ f' (fun i _ => uncode_lt a i) hf'] at h1
  have h2 : (Nat.ble (2 ^ C.c + mu) (C.D d (uncode a) f') || Nat.ble (2 ^ C.c + mu * sgn L C.m d a (code C.m f')) (C.D d (uncode a) f' + mu)) = true := h1
  rw [Bool.or_eq_true] at h2
  rcases h2 with h2 | h2
  · have h3 := Nat.le_of_ble_eq_true h2
    have h4 := Nat.mul_le_mul_left mu (sgn_le L C.m d a (code C.m f'))
    omega
  · exact Nat.le_of_ble_eq_true h2

/-- the inequality with the cluster term for page functions -/
theorem ineqW (ho : C.Ok) {mu d : Nat} {L : List Opt} (hc : C.cap d = true) (hL : C.closed (L.map Opt.c) = true) (hk : C.ChecksX (L.map Opt.c) d) (hr : ∀ e, e ∈ L → C.rowW mu L d e.c = true)
    (f f' : Nat → Nat) (hf : ∀ i, i < C.m → f i < 3) (hf' : ∀ i, i < C.m → f' i < 3) :
    (C.lam : Int) + (C.P0 d f f' + mu * ((sgn L C.m d (code C.m f) (code C.m f') : Int) - 1)) ≤ C.M * (crel C.m d f f' : Int) := by
  by_cases hm : code C.m f ∈ L.map Opt.c
  · obtain ⟨e, h1⟩ := get_of_mem hm
    obtain ⟨h2, h3⟩ := get_some h1
    have h4 := rowW_sound ho hc (hr e h2) f' hf'
    rw [h3] at h4
    have hu : ∀ i, i < C.m → uncode (code C.m f) i = f i := uncode_code hf
    have h5 := D_int ho hc (uncode (code C.m f)) f' fun i _ => uncode_lt _ i
    rw [crel_congr d hu fun _ _ => rfl, P0_congr d hu fun _ _ => rfl] at h5
    have h6 : ((2 ^ C.c : Nat) : Int) = 2 ^ C.c := by simp
    rw [← h6] at h5
    have h7 : ((2 ^ C.c + mu * sgn L C.m d (code C.m f) (code C.m f') : Nat) : Int) ≤ ((C.D d (uncode (code C.m f)) f' + mu : Nat) : Int) := Int.ofNat_le.mpr h4
    rw [Int.natCast_add, Int.natCast_add, Int.natCast_mul] at h7
    rw [Int.mul_sub, Int.mul_one]; omega
  · have h1 := (ineqX_all ho hc hL hk f hf).resolve_left hm f' hf'
    have h2 : get L (code C.m f) = none := by
      cases h3 : get L (code C.m f) with
      | none => rfl
      | some e => exact absurd (List.mem_map.mpr ⟨e, (get_some h3).1, (get_some h3).2⟩) hm
    have h3 : sgn L C.m d (code C.m f) (code C.m f') = 1 := by unfold sgn; rw [h2]
    rw [h3]
    unfold Ineq at h1
    show (C.lam : Int) + (C.P0 d f f' + mu * 0) ≤ _
    omega

/-- the inequality with the cluster term for all pairs of types -/
theorem all_pairsW (ho : C.Ok) (hG : Geo C.m) (mu : Nat) (L : List Opt) (hL : C.closed (L.map Opt.c) = true) (hg : ∀ e, e ∈ L → e.g < C.m ∧ e.k < 6)
    (H : ∀ d, 2 * d ≤ C.m → C.cap d = true ∧ C.ChecksX (L.map Opt.c) d ∧ ∀ e, e ∈ L → C.rowW mu L d e.c = true) (x y : Ty C.m) :
    (C.lam : Int) + (C.P x y + mu * wcl (6 * C.m) (cno L) (par L) x y) ≤ C.M * (Ty.co x y : Int) := by
  refine ext_dist hG C.lam C.M (fun x y => C.P x y + mu * wcl (6 * C.m) (cno L) (par L) x y) (fun x y => ?_) (fun x y h => ?_) x y
  · show C.P x y + _ = C.P y x + _
    rw [P_symm, wcl_symm]
  · obtain ⟨hc, hk, hr⟩ := H _ h
    show (C.lam : Int) + (C.P x y + _) ≤ _
    rw [P_eq, wcl_sgn hg]
    exact ineqW ho hc hL hk hr (rel x) (rel y) (rel_lt x) (rel_lt y)

/-- The quadratic lower bound for a list for which the cluster term is not negative. The first function without dependence on the gap is kept. -/
theorem quad_W (φ : CFn) (K : List CFn) (hK : C.kT = φ :: K) (mu : Nat) (W : Ty C.m → Ty C.m → Int)
    (H : ∀ x y : Ty C.m, (C.lam : Int) + (C.P x y + mu * W x y) ≤ C.M * (Ty.co x y : Int)) (T : List (Ty C.m)) (hW : 0 ≤ dsum W T) :
    (C.lam : Int) * (T.length * T.length) + (φ.e : Int) * (lsum (fun x => C.val φ (rel x)) T * lsum (fun x => C.val φ (rel x)) T)
      ≤ C.M * (2 * pairs (fun x y => (Ty.co x y : Int)) T + lsum (fun x => (Ty.co x x : Int)) T) := by
  have h1 := dsum_mono (L := T) fun x _ y _ => H x y
  rw [dsum_add (fun _ _ => (C.lam : Int)) fun x y => C.P x y + mu * W x y, dsum_add C.P fun x y => mu * W x y, dsum_const, dsum_smul, dsum_smul, dsum_eq_pairs (fun x y : Ty C.m => (Ty.co x y : Int)) fun x y => by rw [Ty.co_symm]] at h1
  have h2 := dsum_P_ge (C := C) T
  rw [hK] at h2
  simp only [lsum] at h2
  rw [dsum_add (fun x y : Ty C.m => formT C.b C.m (rel x) (rel y) (φ.it 0 0)) fun x y => lsum (fun φ => formT C.b C.m (rel x) (rel y) (φ.it 0 0)) K, dsum_val] at h2
  have h3 : 0 ≤ dsum (fun x y : Ty C.m => lsum (fun φ => formT C.b C.m (rel x) (rel y) (φ.it 0 0)) K) T :=
    dsum_lsum _ T K fun φ _ => dsum_sq φ.e (fun x : Ty C.m => vT C.b C.m φ.o (φ.lit 0) (rel x)) T
  have h4 : 0 ≤ (mu : Int) * dsum W T := Int.mul_nonneg (Int.natCast_nonneg mu) hW
  omega
end CC
end BookCrossing.Cyclic
