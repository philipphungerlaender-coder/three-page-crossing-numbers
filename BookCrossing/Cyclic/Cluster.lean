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
variable {C}

end CC
end BookCrossing.Cyclic
