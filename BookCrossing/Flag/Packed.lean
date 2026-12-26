import BookCrossing.Flag.Blocks
/-! The numbers `M1`, `M2`, `M3` have the values of the terms as digits. -/
namespace BookCrossing.Flag
open BookCrossing BookCrossing.Num

theorem gl_map {α β : Type} (F : α → β) (d : α) : ∀ (l : List α) (k : Nat), gl (F d) (l.map F) k = F (gl d l k)
  | [], _ => rfl
  | _ :: _, 0 => rfl
  | _ :: l, k + 1 => gl_map F d l k
theorem pk_lt {a b c : Nat} (ha : a < 3) (hb : b < 3) (hc : c < 3) (x : Nat) : pk a b c x < 3 := by
  match x with
  | 0 => exact ha
  | 1 => exact hb
  | x + 2 => exact hc
theorem pk_eq (q : Nat → Nat) {x : Nat} (hx : x < 3) : pk (q 0) (q 1) (q 2) x = q x := by
  match x, hx with
  | 0, _ => rfl
  | 1, _ => rfl
  | 2, _ => rfl
theorem rn_lt (a b x : Nat) : rn a b x < 3 := by
  unfold rn
  cases Nat.beq x a <;> cases Nat.beq x b <;> decide
theorem tab5_get (F : Nat → Nat → Nat) {g g' : Nat} (hg : g < 5) (hg' : g' < 5) : ix 0 (ix [] (tab F gap_5) g) g' = F g g' := by
  match g, hg with
  | 0, _ => match g', hg' with | 0, _ => rfl | 1, _ => rfl | 2, _ => rfl | 3, _ => rfl | 4, _ => rfl
  | 1, _ => match g', hg' with | 0, _ => rfl | 1, _ => rfl | 2, _ => rfl | 3, _ => rfl | 4, _ => rfl
  | 2, _ => match g', hg' with | 0, _ => rfl | 1, _ => rfl | 2, _ => rfl | 3, _ => rfl | 4, _ => rfl
  | 3, _ => match g', hg' with | 0, _ => rfl | 1, _ => rfl | 2, _ => rfl | 3, _ => rfl | 4, _ => rfl
  | 4, _ => match g', hg' with | 0, _ => rfl | 1, _ => rfl | 2, _ => rfl | 3, _ => rfl | 4, _ => rfl
theorem get12 {F : Nat → Nat} : ∀ {g : Nat}, g < 12 → ix 0 (gap_12.map F) g = F g
  | 0, _ => rfl | 1, _ => rfl | 2, _ => rfl | 3, _ => rfl | 4, _ => rfl | 5, _ => rfl | 6, _ => rfl | 7, _ => rfl | 8, _ => rfl | 9, _ => rfl | 10, _ => rfl | 11, _ => rfl
theorem get12' {F : Nat → List Nat} : ∀ {g : Nat}, g < 12 → ix [] (gap_12.map F) g = F g
  | 0, _ => rfl | 1, _ => rfl | 2, _ => rfl | 3, _ => rfl | 4, _ => rfl | 5, _ => rfl | 6, _ => rfl | 7, _ => rfl | 8, _ => rfl | 9, _ => rfl | 10, _ => rfl | 11, _ => rfl
theorem tab12_get (F : Nat → Nat → Nat) {g g' : Nat} (hg : g < 12) (hg' : g' < 12) : ix 0 (ix [] (tab F gap_12) g) g' = F g g' := by
  unfold tab; rw [get12' hg, get12 hg']

/-- integer digits instead of natural numbers -/
theorem run_intZ {n : Nat} {es L : List Nat} {S : List Step} (h : okSched n es S = true) (hL : L.Nodup) (hLe : ∀ j, elt j L = elt j es)
    {D : (Nat → Nat) → Int} (h0 : ∀ u, 0 ≤ D u) (hD : ∀ u, D u < 281474976710656) (hn : ∀ u u' : Nat → Nat, (∀ k, k < n → u k = u' k) → D u = D u')
    {q : Nat → Nat} (hq : ∀ a, a < 3 → q a < 3) {v : Nat → Nat} (hv : ∀ e, v e < 3) {B : Nat} (hB : (B : Int) = PS (down n) D v) :
    ((run S q v B : Nat) : Int) = PS L (fun f => D (fun k => q (f (es.getD k 0)))) v := by
  have e : ∀ u, ((Int.toNat (D u) : Nat) : Int) = D u := fun u => Int.toNat_of_nonneg (h0 u)
  have h1 := run_int h hL hLe (D := fun u => Int.toNat (D u)) (fun u => by have := e u; have := hD u; show Int.toNat (D u) < 281474976710656; omega)
    (fun u u' hu => by show Int.toNat (D u) = Int.toNat (D u'); rw [hn u u' hu]) hq hv (hB.trans (PS_congr (fun u => (e u).symm) _ _))
  rw [h1]; exact PS_congr (fun f => e _) _ _

/-- change of the names of the pages -/
theorem sq3_nid (T : List (List Nat)) (p : Nat → Nat) (g a b c g' a' b' c' : Nat) : sq3 T nid g (p a) (p b) (p c) g' (p a') (p b') (p c') = sq3 T p g a b c g' a' b' c' := rfl
theorem sq4_nid (T : List (List Nat)) (p : Nat → Nat) (g a b c d g' a' b' c' d' : Nat) : sq4 T nid g (p a) (p b) (p c) (p d) g' (p a') (p b') (p c') (p d') = sq4 T p g a b c d g' a' b' c' d' := rfl

theorem frc3 (a b : Nat) (k : Nat → Nat → Nat → Nat) : (frc (rn a b 0) fun p0 => frc (rn a b 1) fun p1 => frc (rn a b 2) fun p2 => k p0 p1 p2) = k (rn a b 0) (rn a b 1) (rn a b 2) := by
  rw [frc_eq (rn_lt _ _ _), frc_eq (rn_lt _ _ _), frc_eq (rn_lt _ _ _)]
section
variable {v : Nat → Nat} (hv : ∀ e, v e < 3)
include hv
theorem bk_int3 {S : List Step} {e0 e1 e2 e3 e4 e5 : Nat} (h : okSched 6 [e5, e4, e3, e2, e1, e0] S = true) (hL : [e0, e1, e2, e3, e4, e5].Nodup)
    {T : List (List Nat)} (hT : T.length ≤ 1024) (a b : Nat) {B : List (List Nat)} {g g' : Nat} (hB : ix 0 (ix [] B g) g' = gram3 T g g') :
    ((bk S v a b B g g' : Nat) : Int) = PS [e0, e1, e2, e3, e4, e5] (fun f => sq3 T (rn a b) g (f e0) (f e1) (f e2) g' (f e3) (f e4) (f e5) + Kg) v := by
  unfold bk
  rw [frc3 a b fun p0 p1 p2 => run S (pk p0 p1 p2) v (ix 0 (ix [] B g) g'), hB]
  rw [run_intZ h hL (fun j => by simp only [elt]; ac_rfl) (D := fun u => sq3 T nid g (u 5) (u 4) (u 3) g' (u 2) (u 1) (u 0) + Kg) (fun u => (sq3_K hT _ _ _ _ _ _ _ _ _).1)
    (fun u => by have := (sq3_K hT nid g (u 5) (u 4) (u 3) g' (u 2) (u 1) (u 0)).2; rw [Kg_int] at *; omega)
    (fun u u' hu => by simp only [hu 0 (by decide), hu 1 (by decide), hu 2 (by decide), hu 3 (by decide), hu 4 (by decide), hu 5 (by decide)])
    (fun x _ => pk_lt (rn_lt _ _ _) (rn_lt _ _ _) (rn_lt _ _ _) x) hv (gram3_int hT g g' v)]
  refine PS_congr3 _ (fun f hf => ?_) v hv
  show sq3 T nid g (pk _ _ _ (f e0)) (pk _ _ _ (f e1)) (pk _ _ _ (f e2)) g' (pk _ _ _ (f e3)) (pk _ _ _ (f e4)) (pk _ _ _ (f e5)) + _ = _
  simp only [pk_eq (rn a b) (hf _), sq3_nid]
theorem bk_int4 {S : List Step} {e0 e1 e2 e3 e4 e5 e6 e7 : Nat} (h : okSched 8 [e7, e6, e5, e4, e3, e2, e1, e0] S = true) (hL : [e0, e1, e2, e3, e4, e5, e6, e7].Nodup)
    {T : List (List Nat)} (hT : T.length ≤ 1024) (a b : Nat) {B : List (List Nat)} {g g' : Nat} (hB : ix 0 (ix [] B g) g' = gram4 T g g') :
    ((bk S v a b B g g' : Nat) : Int) = PS [e0, e1, e2, e3, e4, e5, e6, e7] (fun f => sq4 T (rn a b) g (f e0) (f e1) (f e2) (f e3) g' (f e4) (f e5) (f e6) (f e7) + Kg) v := by
  unfold bk
  rw [frc3 a b fun p0 p1 p2 => run S (pk p0 p1 p2) v (ix 0 (ix [] B g) g'), hB]
  rw [run_intZ h hL (fun j => by simp only [elt]; ac_rfl) (D := fun u => sq4 T nid g (u 7) (u 6) (u 5) (u 4) g' (u 3) (u 2) (u 1) (u 0) + Kg) (fun u => (sq4_K hT _ _ _ _ _ _ _ _ _ _ _).1)
    (fun u => by have := (sq4_K hT nid g (u 7) (u 6) (u 5) (u 4) g' (u 3) (u 2) (u 1) (u 0)).2; rw [Kg_int] at *; omega)
    (fun u u' hu => by simp only [hu 0 (by decide), hu 1 (by decide), hu 2 (by decide), hu 3 (by decide), hu 4 (by decide), hu 5 (by decide), hu 6 (by decide), hu 7 (by decide)])
    (fun x _ => pk_lt (rn_lt _ _ _) (rn_lt _ _ _) (rn_lt _ _ _) x) hv (gram4_int hT g g' v)]
  refine PS_congr3 _ (fun f hf => ?_) v hv
  show sq4 T nid g (pk _ _ _ (f e0)) (pk _ _ _ (f e1)) (pk _ _ _ (f e2)) (pk _ _ _ (f e3)) g' (pk _ _ _ (f e4)) (pk _ _ _ (f e5)) (pk _ _ _ (f e6)) (pk _ _ _ (f e7)) + _ = _
  simp only [pk_eq (rn a b) (hf _), sq4_nid]
/-- a table without rows -/
theorem kb_int {n : Nat} {S : List Step} {es L : List Nat} (h : okSched n es S = true) (hL : L.Nodup) (hLe : ∀ j, elt j L = elt j es) : ((run S nid v (Nat.mul Kg (ones 48 n)) : Nat) : Int) = PS L (fun _ => (Kg : Int)) v := by
  have hn : n ≤ 8 := by
    simp only [okSched, Bool.and_eq_true] at h; exact Nat.le_of_ble_eq_true h.1
  have h1 : ((Nat.mul Kg (ones 48 n) : Nat) : Int) = PS (down n) (fun _ => (Kg : Int)) v := by
    have h2 := pack_eq_PS n (fun _ => 1) hn
    rw [pack_ones] at h2
    have h3 : ∀ L : List Nat, PS L (fun _ => (1 : Int)) (fun _ => 0) = PS L (fun _ => (1 : Int)) v := fun L => PS_base (R := fun _ => False) (fun _ _ _ => rfl) L _ _ (fun _ h => h.elim)
    rw [mulN_cast, h2, PS_const (Kg : Int) (down n) v, ← h3]; rfl
  exact run_intZ h hL hLe (D := fun _ => (Kg : Int)) (fun _ => by decide) (fun _ => by decide) (fun _ _ _ => rfl) (fun _ h => h) hv h1
theorem bl_int3 {S : List Step} {e0 e1 e2 e3 e4 e5 : Nat} (h : okSched 6 [e5, e4, e3, e2, e1, e0] S = true) (hL : [e0, e1, e2, e3, e4, e5].Nodup)
    {T : List (List Nat)} (hT : T.length ≤ 1024) (a b : Nat) {g g' : Nat} (hg : g < 5) (hg' : g' < 5) :
    ((bl S v kb3 a b (gt3 T) g g' : Nat) : Int) = PS [e0, e1, e2, e3, e4, e5] (fun f => sq3 T (rn a b) g (f e0) (f e1) (f e2) g' (f e3) (f e4) (f e5) + Kg) v := by
  cases T with
  | nil =>
    have e : bl S v kb3 a b (gt3 []) g g' = run S nid v (Nat.mul Kg (ones 48 6)) := by unfold kb3; rfl
    rw [e, kb_int hv h hL (fun j => by simp only [elt]; ac_rfl)]
    exact PS_congr (fun f => (Int.zero_add _).symm) _ _
  | cons R T => exact bk_int3 hv h hL hT a b (tab5_get _ hg hg')
theorem bl_int4 {S : List Step} {e0 e1 e2 e3 e4 e5 e6 e7 : Nat} (h : okSched 8 [e7, e6, e5, e4, e3, e2, e1, e0] S = true) (hL : [e0, e1, e2, e3, e4, e5, e6, e7].Nodup)
    {T : List (List Nat)} (hT : T.length ≤ 1024) (a b : Nat) {g g' : Nat} (hg : g < 5) (hg' : g' < 5) :
    ((bl S v kb4 a b (gt4 T) g g' : Nat) : Int) = PS [e0, e1, e2, e3, e4, e5, e6, e7] (fun f => sq4 T (rn a b) g (f e0) (f e1) (f e2) (f e3) g' (f e4) (f e5) (f e6) (f e7) + Kg) v := by
  cases T with
  | nil =>
    have e : bl S v kb4 a b (gt4 []) g g' = run S nid v (Nat.mul Kg (ones 48 8)) := by unfold kb4; rfl
    rw [e, kb_int hv h hL (fun j => by simp only [elt]; ac_rfl)]
    exact PS_congr (fun f => (Int.zero_add _).symm) _ _
  | cons R T => exact bk_int4 hv h hL hT a b (tab5_get _ hg hg')
end
end BookCrossing.Flag
