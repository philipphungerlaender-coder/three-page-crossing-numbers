import BookCrossing.Cyclic.LocTest
/-!
Certificates for lists of types with a fixed root, for five instead of eight a-vertices. The definitions and proofs are those of `LocCheck` and `LocTest` with 5 in place of 8.
-/
namespace BookCrossing.Cyclic.Five
open BookCrossing BookCrossing.Check BookCrossing.Cyclic
open BookCrossing.Num (sumN sumN_congr sumN_comm sumN_mul)

/-- A certificate for a short list. `E` contains the page functions for every distance from the root, and `O` the index of the first type of every distance.
The digits have `t` bits. The values of `H` are shifted by `oh` and are at most `S`, and the values `Q` of the products have at most `u` bits. -/
structure Loc5 where
  n : Nat
  N : Nat
  t : Nat
  K : Nat
  k : Nat
  B : Int
  E : List (List Nat)
  O : List Nat
  T : Nat
  H : Nat
  oh : Nat
  S : Nat
  G : List LC
  P : List LPr
  u : Nat
namespace Loc5
variable (L : Loc5)
/-- the type with the index `i` has the distance `d` from the root and the page function with the index `c` -/
def At (i d c : Nat) : Prop := d < 5 ∧ ∃ k, (L.E.getD d [])[k]? = some c ∧ i = L.O.getD d 0 + k
/-- value of a coordinate -/
def val (r : LC) (i : Nat) : Int := (dgt L.t r.A i : Int) - r.o
def h (i : Nat) : Int := (dgt L.t L.H i : Int) - L.oh
/-- the quadratic form for two types -/
def frm (i j : Nat) : Int := lsum (fun r : LC => (r.g : Int) * (L.val r i * L.val r j)) L.G + lsum (fun p : LPr => (dgt L.t p.A i : Int) * dgt L.t p.Q j + dgt L.t p.Q i * dgt L.t p.A j) L.P
/-- the linear terms -/
def lin (i : Nat) : Int := lsum (fun r : LC => (r.g : Int) * ((r.a + r.b) * L.val r i)) L.G + lsum (fun p : LPr => -(2 * p.k) * (dgt L.t p.Q i : Int)) L.P
variable {L}
theorem frm_symm (i j : Nat) : L.frm i j = L.frm j i := by
  unfold frm
  rw [lsum_ext (fun r : LC => by rw [Int.mul_comm (L.val r i)]) L.G, lsum_ext (fun p : LPr => by rw [Int.add_comm, Int.mul_comm (dgt L.t p.Q i : Int), Int.mul_comm (dgt L.t p.A i : Int)]) L.P]
/-- all inequalities of a certificate; `c0` is the page function of the root -/
structure Ok (L : Loc5) (c0 : Nat) : Prop where
  sh : ∀ r, r ∈ L.G → r.a = r.b ∨ r.a = r.b + 1
  pair : ∀ i d c i' d' c', L.At i d c → L.At i' d' c' → L.frm i i' + (L.h i + L.h i') ≤ L.K * ((⟨d, c, []⟩ : Ent).cr 5 ⟨d', c', []⟩ : Int)
  one : ∀ i d c, L.At i d c → L.frm i i + L.lin i + L.B ≤ 2 * (((L.n : Int) - 1) * L.h i) + 2 * (L.K * (crD 5 d (uncode c0) (uncode c) : Int)) + 2 * (L.k * (dgt L.t L.T i : Int))
/-- The bound for a list of types with a root `x`. The function `ix` gives the index of a type in the short list. -/
theorem bound {c0 : Nat} (ho : L.Ok c0) {ι : Type} (J : List ι) (co : ι → ι → Int) (cx : ι → Int) (ix : ι → Nat) (ds cs : ι → Nat) (hl : J.length = L.n)
    (hat : ∀ y, y ∈ J → L.At (ix y) (ds y) (cs y)) (hco : ∀ y, y ∈ J → ∀ z, z ∈ J → co y z = ((⟨ds y, cs y, []⟩ : Ent).cr 5 ⟨ds z, cs z, []⟩ : Int))
    (hcx : ∀ y, y ∈ J → cx y = (crD 5 (ds y) (uncode c0) (uncode (cs y)) : Int)) (hP : ∀ p, p ∈ L.P → (p.k : Int) ≤ lsum (fun y => (dgt L.t p.A (ix y) : Int)) J) :
    L.B * L.n ≤ 2 * (L.K * (pairs co J + lsum cx J)) + 2 * (L.k * lsum (fun y => (dgt L.t L.T (ix y) : Int)) J) + lsum (fun r : LC => (r.g : Int) * (r.a * r.b)) L.G := by
  have h := loc_gen J co cx (fun y => (dgt L.t L.T (ix y) : Int)) (fun y => L.h (ix y)) (fun y z => L.frm (ix y) (ix z)) (fun y => L.lin (ix y)) L.K L.k L.B (lsum (fun r : LC => (r.g : Int) * (r.a * r.b)) L.G)
    (fun y z => frm_symm _ _) ?_ (fun y hy z hz => ?_) (fun y hy => ?_)
  · rw [hl] at h; exact h
  · -- the coordinates and the products
    let G : List (Coo ι) := L.G.map fun r => ⟨r.g, r.a, r.b, fun y => L.val r (ix y)⟩
    have hG : ∀ r, r ∈ G → 0 ≤ r.g ∧ (r.a = r.b ∨ r.a = r.b + 1) := fun r hr => by
      obtain ⟨s, h1, h2⟩ := List.mem_map.mp hr
      subst h2
      exact ⟨Int.natCast_nonneg _, ho.sh s h1⟩
    have g6 : 0 ≤ lsum (fun r : Coo ι => r.g * (lsum r.x J * lsum r.x J) + (r.g * ((r.a + r.b) * lsum r.x J) + r.g * (r.a * r.b))) G := lsum_nonneg fun r hr => by
      obtain ⟨h1, h2⟩ := hG r hr
      have h3 := Int.mul_nonneg h1 (near_prod (lsum r.x J) r.a r.b h2)
      have e : r.g * ((lsum r.x J + r.a) * (lsum r.x J + r.b)) = r.g * (lsum r.x J * lsum r.x J) + (r.g * ((r.a + r.b) * lsum r.x J) + r.g * (r.a * r.b)) := by grind
      rw [e] at h3; exact h3
    rw [lsum_add (fun r : Coo ι => r.g * (lsum r.x J * lsum r.x J)), lsum_add (fun r : Coo ι => r.g * ((r.a + r.b) * lsum r.x J)), ← dsum_coo, ← lsum_coo] at g6
    have d1 : ∀ P : List LPr, dsum (fun y z => lsum (fun p : LPr => (dgt L.t p.A (ix y) : Int) * dgt L.t p.Q (ix z) + dgt L.t p.Q (ix y) * dgt L.t p.A (ix z)) P) J
        + lsum (fun y => lsum (fun p : LPr => -(2 * p.k) * (dgt L.t p.Q (ix y) : Int)) P) J = lsum (fun p : LPr => 2 * ((lsum (fun y => (dgt L.t p.A (ix y) : Int)) J - p.k) * lsum (fun y => (dgt L.t p.Q (ix y) : Int)) J)) P := by
      intro P
      induction P with
      | nil => simp only [lsum]; rw [dsum_const, lsum_const]; simp
      | cons p P ih =>
        simp only [lsum]
        rw [← ih, dsum_add (fun y z => (dgt L.t p.A (ix y) : Int) * dgt L.t p.Q (ix z) + dgt L.t p.Q (ix y) * dgt L.t p.A (ix z)), dsum_add (fun y z => (dgt L.t p.A (ix y) : Int) * dgt L.t p.Q (ix z)),
          dsum_two (fun y => (dgt L.t p.A (ix y) : Int)), dsum_two (fun y => (dgt L.t p.Q (ix y) : Int)), lsum_add (fun y => -(2 * (p.k : Int)) * (dgt L.t p.Q (ix y) : Int)), lsum_smul]
        grind
    have g7 : 0 ≤ lsum (fun p : LPr => 2 * ((lsum (fun y => (dgt L.t p.A (ix y) : Int)) J - p.k) * lsum (fun y => (dgt L.t p.Q (ix y) : Int)) J)) L.P := lsum_nonneg fun p hp => by
      have h1 := hP p hp
      exact Int.mul_nonneg (by decide) (Int.mul_nonneg (by omega) (lsum_nonneg fun y _ => Int.natCast_nonneg _))
    rw [← d1] at g7
    have e1 : dsum (fun y z => L.frm (ix y) (ix z)) J = dsum (fun y z => lsum (fun r : Coo ι => r.g * (r.x y * r.x z)) G) J + dsum (fun y z => lsum (fun p : LPr => (dgt L.t p.A (ix y) : Int) * dgt L.t p.Q (ix z) + dgt L.t p.Q (ix y) * dgt L.t p.A (ix z)) L.P) J := by
      rw [← dsum_add]
      unfold frm dsum
      apply lsum_ext; intro y; apply lsum_ext; intro z
      show _ = lsum _ (L.G.map _) + _
      rw [lsum_map]
    have e2 : lsum (fun y => L.lin (ix y)) J = lsum (fun y => lsum (fun r : Coo ι => r.g * ((r.a + r.b) * r.x y)) G) J + lsum (fun y => lsum (fun p : LPr => -(2 * p.k) * (dgt L.t p.Q (ix y) : Int)) L.P) J := by
      rw [← lsum_add]
      unfold lin
      apply lsum_ext; intro y
      show _ = lsum _ (L.G.map _) + _
      rw [lsum_map]
    have e3 : lsum (fun r : Coo ι => r.g * (r.a * r.b)) G = lsum (fun r : LC => (r.g : Int) * (r.a * r.b)) L.G := lsum_map _ _ _
    rw [e3] at g6
    show 0 ≤ dsum (fun y z => L.frm (ix y) (ix z)) J + lsum (fun y => L.lin (ix y)) J + _
    rw [e1, e2]; omega
  · rw [hco y hy z hz]; exact ho.pair _ _ _ _ _ _ (hat y hy) (hat z hz)
  · rw [hcx y hy, hl]; exact ho.one _ _ _ (hat y hy)
end Loc5

/-- The bound of a certificate for a short list. The map `φ` is the identity or the reflection, and the pairs in `Z` give the conditions for the products. -/
theorem loc_case (hG : Geo 5) {L : Loc5} {c0 : Nat} (ho : L.Ok c0) (φ : Ty 5 → Ty 5) (hφ : ∀ y z, Ty.co (φ y) (φ z) = Ty.co y z) (x : Ty 5) (J : List (Ty 5)) (hl : J.length = L.n)
    (hx : ∀ i, i < 5 → uncode c0 i = rel (φ x) i) (S : Ty 5 → Int) (N : Nat) {Z : List (LPr × (Ty 5 → Int))} (hZ : ∀ p, p ∈ L.P → ∃ v, (p, v) ∈ Z) (hV : ∀ s, s ∈ Z → (s.1.k : Int) ≤ lsum s.2 J)
    (hy : ∀ y, y ∈ J → ∃ i d c, L.At i d c ∧ d = dist (φ x) (φ y) ∧ (∀ i, i < 5 → uncode c i = rel (φ y) i) ∧ ((N * dgt L.t L.T i : Nat) : Int) ≤ S y ∧ ∀ s, s ∈ Z → s.2 y ≤ (dgt L.t s.1.A i : Int)) :
    ∃ t : Int, N * t ≤ lsum S J ∧ L.B * L.n ≤ 2 * (L.K * pairs (fun x y => (Ty.co x y : Int)) (x :: J)) + 2 * (L.k * t) + lsum (fun r : LC => (r.g : Int) * (r.a * r.b)) L.G := by
  have h1 : ∀ y, ∃ a : Nat × Nat × Nat, y ∈ J → L.At a.1 a.2.1 a.2.2 ∧ a.2.1 = dist (φ x) (φ y) ∧ (∀ i, i < 5 → uncode a.2.2 i = rel (φ y) i) ∧ ((N * dgt L.t L.T a.1 : Nat) : Int) ≤ S y ∧ ∀ s, s ∈ Z → s.2 y ≤ (dgt L.t s.1.A a.1 : Int) := by
    intro y
    by_cases h : y ∈ J
    · obtain ⟨i, d, c, h2⟩ := hy y h
      exact ⟨(i, d, c), fun _ => h2⟩
    · exact ⟨(0, 0, 0), fun h' => absurd h' h⟩
  obtain ⟨F, hF⟩ := Classical.axiomOfChoice h1
  have b := Loc5.bound ho J (fun y z => (Ty.co y z : Int)) (fun y => (Ty.co x y : Int)) (fun y => (F y).1) (fun y => (F y).2.1) (fun y => (F y).2.2) hl (fun y hy => (hF y hy).1) (fun y hy z hz => ?_) (fun y hy => ?_) (fun p hp => ?_)
  · refine ⟨lsum (fun y => (dgt L.t L.T (F y).1 : Int)) J, ?_, ?_⟩
    · rw [← lsum_smul]
      exact lsum_mono fun y hy => by
        have := (hF y hy).2.2.2.1
        rw [Int.natCast_mul] at this; exact this
    · simp only [pairs]
      rw [Int.add_comm (lsum _ J)]; exact b
  · obtain ⟨_, d1, c1, _⟩ := hF y hy
    obtain ⟨_, d2, c2, _⟩ := hF z hz
    congr 1
    show _ = crT 5 (F y).2.1 (uncode (F y).2.2) (F z).2.1 (uncode (F z).2.2)
    rw [d1, d2, crT_congr _ _ c1 c2, ← hφ y z]
    exact co_crT hG (φ x) (φ y) (φ z)
  · obtain ⟨_, d1, c1, _⟩ := hF y hy
    congr 1
    have h2 := crD_eq (m := 5) (by decide) (Nat.zero_le (F y).2.1) (uncode c0) (uncode (F y).2.2) (fun i _ => uncode_lt c0 i) (fun i _ => uncode_lt _ i)
    rw [Nat.sub_zero] at h2
    have h3 := co_crT hG (φ x) (φ x) (φ y)
    rw [show dist (φ x) (φ x) = 0 from by unfold dist; rw [ite_eq_left (Nat.le_refl _)]; omega] at h3
    rw [h2, crT_congr _ _ hx c1, d1, ← hφ x y]; exact h3
  · obtain ⟨v, h2⟩ := hZ p hp
    exact Int.le_trans (hV _ h2) (lsum_mono fun y hy => (hF y hy).2.2.2.2 _ h2)

/-- the pairs of edges that cross: bit `25 e + 5 a + b` belongs to the distance `e` and to the edges `a` and `b` -/
def xt : Nat := 589406826027060993880865008867894174
noncomputable def xb (e a b : Nat) : Nat := Nat.mod (Nat.shiftRight xt (Nat.add (Nat.mul 25 e) (Nat.add (Nat.mul 5 a) b))) 2
theorem xb_test : allB (fun e => allB (fun a => allB (fun b => Nat.beq (xb e a b) (bif X 5 e a b then 1 else 0)) 5) 5) 5 = true := by decide +kernel
theorem xb_eq {a b e : Nat} (ha : a < 5) (hb : b < 5) (he : e < 5) : xb e a b = bif X 5 e a b then 1 else 0 :=
  Nat.eq_of_beq_eq_true (allB_sound (allB_sound (allB_sound xb_test e he) a ha) b hb)
theorem crel_xb (c c' : Nat) {e : Nat} (he : e < 5) : (sumN 5 fun a => sumN 5 fun b => xb e a b * onP b (uncode c a) c') = crel 5 e (uncode c) (uncode c') := by
  unfold crel
  apply sumN_congr; intro a ha
  apply sumN_congr; intro b hb
  rw [xb_eq ha hb he]
  have h : (uncode c a == uncode c' b) = Nat.beq (uncode c' b) (uncode c a) := by
    have h1 : (uncode c a == uncode c' b) = (uncode c' b == uncode c a) := Bool.beq_comm
    rw [h1]; rfl
  rw [h]
  unfold onP
  cases Nat.beq (uncode c' b) (uncode c a) <;> cases X 5 e a b <;> rfl
/-- The tables for the short list: for every distance and every edge the types whose edge is on the page 0, 1, 2 -/
noncomputable def tbl (t : Nat) (E : List (List Nat)) : List (List Nat) := (List.range 25).map fun x => (List.range 3).map fun q => pkl t (onP (Nat.mod x 5) q) (E.getD (Nat.div x 5) [])
/-- for types with the distance `d`: for every edge `a` and every page the numbers of edges that cross `a`, for all types of the list -/
noncomputable def vt (t : Nat) (l : Nat → Nat) (J : List (List Nat)) (d : Nat) : List (List Nat) := (List.range 5).map fun a => (List.range 3).map fun q =>
  catN t l (fun d' => sumK 5 fun b => Nat.mul (xb (Nat.mod (Nat.sub (Nat.add d' 5) d) 5) a b) ((J.getD (Nat.add (Nat.mul 5 d') b) []).getD q 0)) 5 0
/-- the numbers of crossings with all types of the list -/
noncomputable def crP (t : Nat) (l : Nat → Nat) (E : List (List Nat)) (d c : Nat) : Nat := catN t l (fun d' => pkl t (fun c' => crel 5 ((d' + 5 - d) % 5) (uncode c) (uncode c')) (E.getD d' [])) 5 0
theorem crN_vt (t : Nat) (l : Nat → Nat) (E : List (List Nat)) (d c : Nat) : DC.crN c (vt t l (tbl t E) d) 0 = crP t l E d c := by
  have h1 : DC.crN c (vt t l (tbl t E) d) 0 = sumG (fun a => catN t l (fun d' => sumK 5 fun b => Nat.mul (xb (Nat.mod (Nat.sub (Nat.add d' 5) d) 5) a b) (((tbl t E).getD (Nat.add (Nat.mul 5 d') b) []).getD (uncode c a) 0)) 5 0) (List.range' 0 5) := by
    unfold vt
    rw [List.range_eq_range']
    exact DC.crN_eq c (fun a q => catN t l (fun d' => sumK 5 fun b => Nat.mul (xb (Nat.mod (Nat.sub (Nat.add d' 5) d) 5) a b) (((tbl t E).getD (Nat.add (Nat.mul 5 d') b) []).getD q 0)) 5 0) 5 0
  rw [h1, ← List.range_eq_range', sumG_range, catN_sumN]
  apply catN_congr; intro d' hd'
  have hd' : d' < 5 := by omega
  have h2 : ∀ a, a < 5 → (sumK 5 fun b => Nat.mul (xb (Nat.mod (Nat.sub (Nat.add d' 5) d) 5) a b) (((tbl t E).getD (Nat.add (Nat.mul 5 d') b) []).getD (uncode c a) 0)) = pkl t (fun c' => sumN 5 fun b => xb ((d' + 5 - d) % 5) a b * onP b (uncode c a) c') (E.getD d' []) := fun a _ => by
    rw [sumK_eq, ← pkl_sumN]
    apply sumN_congr; intro b hb
    rw [← pkl_mul]
    show _ * ((tbl t E).getD (5 * d' + b) []).getD (uncode c a) 0 = _
    unfold tbl
    rw [List.getD_eq_getElem?_getD (l := List.map _ (List.range 25)), List.getElem?_map, List.getElem?_range (by omega)]
    show _ * ((List.range 3).map fun q => pkl t (onP ((5 * d' + b) % 5) q) (E.getD ((5 * d' + b) / 5) [])).getD (uncode c a) 0 = _
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range (uncode_lt c a), show (5 * d' + b) % 5 = b by omega, show (5 * d' + b) / 5 = d' by omega]; rfl
  rw [sumN_congr h2, pkl_sumN]
  exact congrArg (fun F => pkl t F (E.getD d' [])) (funext fun c' => crel_xb c c' (Nat.mod_lt _ (by decide)))

namespace Loc5
noncomputable def ev {α : Type} (L : Loc5) (F : Loc5 → α) : α :=
  force L.n fun n => force L.N fun N => force L.t fun t => force L.K fun K => force L.k fun k => force L.T fun T => force L.H fun H => force L.oh fun oh => force L.S fun S => evC L.G fun G => evP L.P fun P => force L.u fun u =>
    F ⟨n, N, t, K, k, L.B, L.E, L.O, T, H, oh, S, G, P, u⟩
theorem ev_eq {α : Type} (L : Loc5) (F : Loc5 → α) : L.ev F = F L := by
  unfold ev
  rw [force_eq, force_eq, force_eq, force_eq, force_eq, force_eq, force_eq, force_eq, force_eq, evC_eq, evP_eq, force_eq]
variable (L : Loc5)
/-- pairs of numbers -/
noncomputable def evN {α : Type} (P : List (Nat × Nat)) : (List (Nat × Nat) → α) → α :=
  List.rec (motive := fun _ => (List (Nat × Nat) → α) → α) (fun F => F []) (fun r _ ih F => force r.1 fun x => force r.2 fun y => ih fun L => F ((x, y) :: L)) P
theorem evN_eq {α : Type} : ∀ (P : List (Nat × Nat)) (F : List (Nat × Nat) → α), evN P F = F P
  | [], _ => rfl
  | r :: P, F => by
    show force r.1 (fun x => force r.2 fun y => evN P fun L => F ((x, y) :: L)) = _
    rw [force_eq, force_eq, evN_eq P]
/-- packed values of the quadratic form for the type `i`, with shifts -/
noncomputable def row (i : Nat) : Nat := Nat.add (sumR (fun r : LC => Nat.mul (Nat.mul r.g (dgt L.t r.A i)) r.A) L.G) (sumR (fun p : LPr => Nat.add (Nat.mul (dgt L.t p.A i) p.Q) (Nat.mul (dgt L.t p.Q i) p.A)) L.P)
/-- sum of the squares of the shifts -/
noncomputable def c2 : Nat := sumR (fun r : LC => Nat.mul r.g (Nat.mul r.o r.o)) L.G
/-- coefficient of the linear term of a coordinate -/
def lc (r : LC) : Int := r.g * (r.a + r.b - 2 * r.o)
/-- sum of the coordinates with the weights `g o` -/
noncomputable def go : Nat := sumR (fun r : LC => Nat.mul (Nat.mul r.g r.o) r.A) L.G
/-- the positive and the negative linear terms -/
noncomputable def ps : Nat := sumR (fun r : LC => Nat.mul (Int.toNat (lc r)) r.A) L.G
noncomputable def ng : Nat := Nat.add (sumR (fun r : LC => Nat.mul (Int.toNat (-lc r)) r.A) L.G) (sumR (fun p : LPr => Nat.mul (Nat.mul 2 p.k) p.Q) L.P)
/-- bounds for the digits -/
noncomputable def gb : Nat := sumR (fun r : LC => Nat.mul (Nat.mul r.g r.o) (Nat.pow 2 r.v)) L.G
noncomputable def rb : Nat := Nat.add (sumR (fun r : LC => Nat.mul r.g (Nat.mul (Nat.pow 2 r.v) (Nat.pow 2 r.v))) L.G) (Nat.mul L.P.length (Nat.pow 2 (Nat.succ L.u)))
noncomputable def pb : Nat := sumR (fun r : LC => Nat.mul (Int.toNat (lc r)) (Nat.pow 2 r.v)) L.G
noncomputable def nb : Nat := Nat.add (sumR (fun r : LC => Nat.mul (Int.toNat (-lc r)) (Nat.pow 2 r.v)) L.G) (sumR (fun p : LPr => Nat.mul (Nat.mul 2 p.k) (Nat.pow 2 L.u)) L.P)
/-- constant of the inequality for one type -/
noncomputable def c1 : Int := lsum (fun r : LC => (r.g : Int) * (r.o * r.o) - r.g * ((r.a + r.b) * r.o)) L.G + L.B + 2 * (((L.n : Int) - 1) * L.oh)
/-- the numbers whose multiples give the quadratic form -/
noncomputable def ml : List (Nat × Nat) := (L.G.map fun r => (r.A, Nat.mul r.g r.A)) ++ L.P.flatMap fun p => [(p.A, p.Q), (p.Q, p.A)]
/-- length of the list for the distance `d` -/
noncomputable def ln (d : Nat) : Nat := (L.E.getD d []).length
/-- facts about the data -/
noncomputable def factD : Bool := L.ev fun L => force (Nat.pow 2 L.t) fun w => force (oneN L.t L.N) fun one =>
  and (Nat.blt 0 L.t) (and (allL (fun r : LC => and (or (decide (r.a = r.b)) (decide (r.a = r.b + 1))) (digT w one r.v r.A)) L.G) (and (allL (fun p : LPr => and (digT w one 1 p.A) (digT w one L.u p.Q)) L.P)
    (and (allB (fun j => Nat.ble (dgt L.t L.H j) L.S) L.N) (and (allB (fun d => and (Nat.beq (L.O.getD d 0) (sumK d L.ln)) (Nat.ble (Nat.add (L.O.getD d 0) (L.ln d)) L.N)) 5)
      (and (Nat.blt (Nat.add (Nat.add (Nat.mul (Nat.succ L.K) 25) (Nat.mul 2 L.gb)) (Nat.mul 2 (Nat.add L.S L.oh))) (Nat.pow 2 (Nat.pred L.t))) (and (Nat.ble (Nat.add L.rb (Nat.add (Nat.mul 3 L.S) L.c2)) (Nat.pow 2 (Nat.pred L.t))) (and (Nat.blt L.pb w) (Nat.blt L.nb w))))))))
/-- The test for the type with the index `i`, the distance `d` and the page function `c`. `M` is the list `ml` and `V` the table of the distance `d`. -/
noncomputable def elE (w : Nat) (M : List (Nat × Nat)) (V : List (List Nat)) (go one top ps ng cp cn k0 h2 c0 i d c : Nat) : Bool :=
  force (Nat.mul L.t i) fun j => force (sumR (fun p : Nat × Nat => Nat.mul (dg w j p.1) p.2) M) fun R => force (dg w j L.H) fun h =>
    and (DC.okB top (Nat.sub (Nat.add (Nat.add (Nat.mul L.K (DC.crN c V 0)) go) (Nat.add (Nat.mul (Nat.add (Nat.add (dg w j go) (Nat.sub L.S h)) k0) one) top)) (Nat.add R h2)))
      (Nat.ble (Nat.add (Nat.add (Nat.add (dg w j R) (dg w j ps)) cp) (Nat.mul 2 h))
        (Nat.add (Nat.add (dg w j ng) (Nat.mul (Nat.mul 2 L.n) h)) (Nat.add (Nat.mul 2 (Nat.add (Nat.mul L.K (crD 5 d (uncode c0) (uncode c))) (Nat.mul L.k (dg w j L.T)))) cn)))
/-- The test for some ranges of the list: distance, first position and number of types -/
noncomputable def okR (c0 : Nat) (Pa : List (Nat × Nat × Nat)) : Bool := L.ev fun L => force (Nat.pow 2 L.t) fun w => evLL (tbl L.t L.E) fun J => evN L.ml fun M => evL ((List.range 5).map L.ln) fun l =>
  force L.go fun go => force (oneN L.t L.N) fun one => force (Nat.mul (Nat.pow 2 (Nat.pred L.t)) one) fun top => force L.ps fun ps => force L.ng fun ng => force (Int.toNat L.c1) fun cp => force (Int.toNat (-L.c1)) fun cn =>
    force (Nat.add (Nat.mul 2 L.oh) L.S) fun k0 => force (Nat.add L.H (Nat.mul (Nat.add L.c2 (Nat.mul 2 L.S)) one)) fun h2 =>
      allL (fun q => evLL (vt L.t (fun d => l.getD d 0) J q.1) fun V => allX (fun i c => L.elE w M V go one top ps ng cp cn k0 h2 c0 i q.1 c) (((L.E.getD q.1 []).drop q.2.1).take q.2.2) (Nat.add (L.O.getD q.1 0) q.2.1)) Pa
/-- the ranges contain all types -/
def covP (E : List (List Nat)) (Pa : List (Nat × Nat × Nat)) : Bool :=
  (List.range 5).all fun d => (List.range (E.getD d []).length).all fun k => Pa.any fun q => Nat.beq q.1 d && (Nat.ble q.2.1 k && Nat.blt k (q.2.1 + q.2.2))
variable {L}

/-! ### Soundness -/
/-- the facts that follow from the test `factD` -/
structure Fa (L : Loc5) : Prop where
  t0 : 0 < L.t
  sh : ∀ r, r ∈ L.G → r.a = r.b ∨ r.a = r.b + 1
  v : ∀ r, r ∈ L.G → ∀ j, j < L.N → dgt L.t r.A j < 2 ^ r.v
  p : ∀ p, p ∈ L.P → ∀ j, j < L.N → dgt L.t p.A j ≤ 1 ∧ dgt L.t p.Q j ≤ 2 ^ L.u
  h : ∀ j, j < L.N → dgt L.t L.H j ≤ L.S
  o : ∀ d, d < 5 → L.O.getD d 0 = sumN d L.ln ∧ L.O.getD d 0 + L.ln d ≤ L.N
  b1 : (L.K + 1) * 25 + 2 * L.gb + 2 * (L.S + L.oh) < 2 ^ (L.t - 1)
  b2 : L.rb + (3 * L.S + L.c2) ≤ 2 ^ (L.t - 1)
  b3 : L.pb < 2 ^ L.t
  b4 : L.nb < 2 ^ L.t
theorem fact_parts (hF : L.factD = true) : L.Fa := by
  unfold factD at hF
  rw [ev_eq, force_eq, force_eq] at hF
  simp only [Bool.and_eq_true] at hF
  obtain ⟨h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := hF
  have ht : 0 < L.t := Nat.le_of_ble_eq_true h2
  refine ⟨ht, fun r hr => ?_, fun r hr j hj => ?_, fun p hp j hj => ?_, fun j hj => Nat.le_of_ble_eq_true (allB_sound h5 j hj), fun d hd => ?_, Nat.le_of_ble_eq_true h7, Nat.le_of_ble_eq_true h8, Nat.le_of_ble_eq_true h9, Nat.le_of_ble_eq_true h10⟩
  · have := allL_sound h3 r hr
    rw [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_iff, decide_eq_true_iff] at this; exact this.1
  · have := allL_sound h3 r hr
    rw [Bool.and_eq_true] at this; exact digT_sound ht this.2 j hj
  · have := allL_sound h4 p hp
    rw [Bool.and_eq_true] at this
    have a1 := digT_sound ht this.1 j hj
    exact ⟨by omega, Nat.le_of_lt (digT_sound ht this.2 j hj)⟩
  · have := allB_sound h6 d hd
    rw [Bool.and_eq_true] at this
    exact ⟨by rw [Nat.eq_of_beq_eq_true this.1, sumK_eq], Nat.le_of_ble_eq_true this.2⟩
theorem ln_lt {d k c : Nat} (h : (L.E.getD d [])[k]? = some c) : k < L.ln d := by
  unfold ln
  rcases Nat.lt_or_ge k (L.E.getD d []).length with h1 | h1
  · exact h1
  · rw [List.getElem?_eq_none h1] at h; exact absurd h (by simp)
theorem At.lt (hf : L.Fa) {i d c : Nat} (h : L.At i d c) : i < L.N := by
  obtain ⟨hd, k, h1, h2⟩ := h
  have h3 := (hf.o d hd).2
  have h4 := ln_lt h1
  omega
theorem half_lt (hf : L.Fa) : 2 ^ (L.t - 1) < 2 ^ L.t := Nat.pow_lt_pow_right (by decide) (by have := hf.t0; omega)
/-- digits of the packed values -/
theorem row_eq (hf : L.Fa) {i j : Nat} (hi : i < L.N) (hj : j < L.N) :
    dgt L.t (L.row i) j = sumG (fun r : LC => r.g * dgt L.t r.A i * dgt L.t r.A j) L.G + sumG (fun p : LPr => dgt L.t p.A i * dgt L.t p.Q j + dgt L.t p.Q i * dgt L.t p.A j) L.P := by
  have hv := hf.v
  have hp := hf.p
  have h2 : sumG (fun r : LC => r.g * (2 ^ r.v * 2 ^ r.v)) L.G + L.P.length * 2 ^ (L.u + 1) < 2 ^ L.t := by
    have h3 := hf.b2
    have h4 := half_lt hf
    unfold rb at h3
    rw [sumR_eq] at h3
    have h3 : sumG (fun r : LC => r.g * (2 ^ r.v * 2 ^ r.v)) L.G + L.P.length * 2 ^ (L.u + 1) + (3 * L.S + L.c2) ≤ 2 ^ (L.t - 1) := h3
    omega
  -- all multiples in one list
  let M : List (Nat × Nat) := L.G.map (fun r => (r.g * dgt L.t r.A i, r.A)) ++ L.P.flatMap fun p => [(dgt L.t p.A i, p.Q), (dgt L.t p.Q i, p.A)]
  have sp : ∀ F : Nat × Nat → Nat, sumG F M = sumG (fun r : LC => F (r.g * dgt L.t r.A i, r.A)) L.G + sumG (fun p : LPr => F (dgt L.t p.A i, p.Q) + F (dgt L.t p.Q i, p.A)) L.P := by
    intro F
    show sumG F (L.G.map _ ++ L.P.flatMap _) = _
    have a1 : ∀ A B : List (Nat × Nat), sumG F (A ++ B) = sumG F A + sumG F B := by
      intro A B
      induction A with
      | nil => simp [sumG]
      | cons a A ih => show F a + sumG F (A ++ B) = _; rw [ih]; show _ = F a + sumG F A + _; omega
    rw [a1]
    congr 1
    · generalize L.G = G
      induction G with
      | nil => rfl
      | cons a A ih => show _ + sumG F (A.map _) = _; rw [ih]; rfl
    · generalize L.P = G
      induction G with
      | nil => rfl
      | cons a A ih => rw [List.flatMap_cons, a1, ih]; simp only [sumG]; omega
  have e : L.row i = sumG (fun q : Nat × Nat => q.1 * q.2) M := by
    rw [sp]; unfold row; rw [sumR_eq, sumR_eq]; rfl
  rw [e, dgt_sum L.t L.N (fun q : Nat × Nat => q.1) (fun q => q.2) M (fun j hj => ?_) j hj, sp]
  rw [sp]
  refine Nat.lt_of_le_of_lt (Nat.add_le_add (sumG_mono fun r hr => ?_) (Nat.le_trans (sumG_mono (G := fun _ => 2 ^ (L.u + 1)) fun p hq => ?_) ?_)) h2
  · show r.g * dgt L.t r.A i * dgt L.t r.A j ≤ _
    rw [Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.le_of_lt (hv r hr i hi)) (Nat.le_of_lt (hv r hr j hj)))
  · obtain ⟨a1, a2⟩ := hp p hq i hi
    obtain ⟨b1, b2⟩ := hp p hq j hj
    have c1 := Nat.mul_le_mul a1 b2
    have c2 := Nat.mul_le_mul a2 b1
    show dgt L.t p.A i * dgt L.t p.Q j + dgt L.t p.Q i * dgt L.t p.A j ≤ 2 ^ (L.u + 1)
    rw [Nat.pow_succ]; omega
  · generalize L.P = G
    induction G with
    | nil => simp [sumG]
    | cons a A ih => simp only [sumG, List.length_cons]; rw [Nat.succ_mul]; omega

theorem row_le (hf : L.Fa) {i j : Nat} (hi : i < L.N) (hj : j < L.N) : dgt L.t (L.row i) j ≤ L.rb := by
  have hv := hf.v
  have hp := hf.p
  rw [row_eq hf hi hj]
  unfold rb
  rw [sumR_eq]
  refine Nat.add_le_add (sumG_mono fun r hr => ?_) (Nat.le_trans (sumG_mono (G := fun _ => 2 ^ (L.u + 1)) fun p hq => ?_) (sumG_leC fun _ _ => Nat.le_refl _))
  · show r.g * dgt L.t r.A i * dgt L.t r.A j ≤ _
    rw [Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.le_of_lt (hv r hr i hi)) (Nat.le_of_lt (hv r hr j hj)))
  · obtain ⟨a1, a2⟩ := hp p hq i hi
    obtain ⟨b1, b2⟩ := hp p hq j hj
    have c1 := Nat.mul_le_mul a1 b2
    have c2 := Nat.mul_le_mul a2 b1
    show dgt L.t p.A i * dgt L.t p.Q j + dgt L.t p.Q i * dgt L.t p.A j ≤ 2 ^ (L.u + 1)
    rw [Nat.pow_succ]; omega
theorem go_dgt (hf : L.Fa) {j : Nat} (hj : j < L.N) : dgt L.t L.go j = sumG (fun r : LC => r.g * r.o * dgt L.t r.A j) L.G ∧ dgt L.t L.go j ≤ L.gb := by
  have hv := hf.v
  have hb : L.gb < 2 ^ L.t := by have := hf.b1; have := half_lt hf; omega
  have le : ∀ j, j < L.N → sumG (fun r : LC => r.g * r.o * dgt L.t r.A j) L.G ≤ L.gb := fun j hj => by
    unfold gb; rw [sumR_eq]
    exact sumG_mono fun r hr => Nat.mul_le_mul_left _ (Nat.le_of_lt (hv r hr j hj))
  have h := dgt_sum L.t L.N (fun r : LC => r.g * r.o) (fun r => r.A) L.G (fun j hj => Nat.lt_of_le_of_lt (le j hj) hb) j hj
  have e : L.go = sumG (fun r : LC => r.g * r.o * r.A) L.G := by unfold go; rw [sumR_eq]; rfl
  rw [e, h]; exact ⟨rfl, le j hj⟩
/-- the digits of the numbers of crossings -/
theorem cr_dgt (hf : L.Fa) {d c : Nat} : (∀ j, dgt L.t (crP L.t L.ln L.E d c) j ≤ 25) ∧
    ∀ d' k c', d' < 5 → (L.E.getD d' [])[k]? = some c' → dgt L.t (crP L.t L.ln L.E d c) (L.O.getD d' 0 + k) = crel 5 ((d' + 5 - d) % 5) (uncode c) (uncode c') := by
  have h4 := hf.b1
  have ht : ∀ e f f', crel 5 e f f' < 2 ^ L.t := fun e f f' => by
    have h1 := crel_le 5 e f f'
    have h2 : 2 ^ (L.t - 1) ≤ 2 ^ L.t := Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _)
    have h3 := Nat.mul_le_mul_right 25 (Nat.le_add_left 1 L.K)
    omega
  refine ⟨fun j => dgt_catN_le 5 0 j fun d' _ => ⟨pkl_lt (fun c' => ht _ _ _) _, dgt_pkl_le (fun c' => ht _ _ _) (fun c' => crel_le 5 _ _ _) _⟩, fun d' k c' hd' hk => ?_⟩
  have hk' := ln_lt hk
  have h1 := dgt_catN (t := L.t) (l := L.ln) (B := fun d' => pkl L.t (fun c' => crel 5 ((d' + 5 - d) % 5) (uncode c) (uncode c')) (L.E.getD d' [])) (O := fun d => sumN d L.ln) (fun d => rfl) 5 0 d' k
    (fun d' _ => pkl_lt (fun c' => ht _ _ _) _) (Nat.zero_le _) (by omega) hk'
  have e0 : sumN 0 L.ln = 0 := rfl
  rw [← (hf.o d' hd').1, e0, Nat.sub_zero] at h1
  unfold crP
  rw [h1]; exact dgt_pkl (fun c' => ht _ _ _) hk
/-- the linear terms of the coordinates for one type -/
theorem lin_id (t i : Nat) : ∀ G : List LC, lsum (fun r : LC => (r.g : Int) * (((dgt t r.A i : Int) - r.o) * ((dgt t r.A i : Int) - r.o))) G + lsum (fun r : LC => (r.g : Int) * ((r.a + r.b) * ((dgt t r.A i : Int) - r.o))) G + (sumG (fun r => Int.toNat (-lc r) * dgt t r.A i) G : Int)
    = (sumG (fun r : LC => r.g * dgt t r.A i * dgt t r.A i) G : Int) + (sumG (fun r => Int.toNat (lc r) * dgt t r.A i) G : Int) + lsum (fun r : LC => (r.g : Int) * (r.o * r.o) - r.g * ((r.a + r.b) * r.o)) G
  | [] => by simp [lsum, sumG]
  | r :: G => by
    have ih := lin_id t i G
    have h1 : ((Int.toNat (lc r) : Nat) : Int) - (Int.toNat (-lc r) : Nat) = lc r := by omega
    simp only [lsum, sumG, Int.natCast_add, Int.natCast_mul]
    have h2 : ((Int.toNat (lc r) : Nat) : Int) * (dgt t r.A i : Int) = (Int.toNat (-lc r) : Nat) * (dgt t r.A i : Int) + (r.g * (r.a + r.b - 2 * r.o)) * (dgt t r.A i : Int) := by
      rw [← Int.add_mul]; congr 1; show _ = _ + lc r; omega
    rw [h2]
    generalize ((Int.toNat (-lc r) : Nat) : Int) = z at *
    generalize (dgt t r.A i : Int) = x at *
    generalize lsum _ G = s1 at *
    generalize lsum _ G = s2 at *
    generalize lsum _ G = s3 at *
    generalize (sumG _ G : Int) = s4 at *
    generalize (sumG _ G : Int) = s5 at *
    generalize (sumG _ G : Int) = s6 at *
    grind
/-- the row as a sum over one list -/
theorem ml_row (i : Nat) : sumR (fun p : Nat × Nat => Nat.mul (dgt L.t p.1 i) p.2) L.ml = L.row i := by
  rw [sumR_eq]
  unfold ml row
  rw [sumG_append, sumG_map, sumG_flatMap, sumR_eq, sumR_eq]
  show _ = sumG _ L.G + sumG _ L.P
  congr 1
  apply sumG_congrM; intro r _
  show dgt L.t r.A i * (r.g * r.A) = r.g * dgt L.t r.A i * r.A
  rw [← Nat.mul_assoc, Nat.mul_comm (dgt L.t r.A i)]
/-- digits of the linear terms -/
theorem lin_dgt (hf : L.Fa) {i : Nat} (hi : i < L.N) : dgt L.t L.ps i = sumG (fun r => Int.toNat (lc r) * dgt L.t r.A i) L.G ∧
    dgt L.t L.ng i = sumG (fun r => Int.toNat (-lc r) * dgt L.t r.A i) L.G + sumG (fun p : LPr => 2 * p.k * dgt L.t p.Q i) L.P := by
  have h1 := hf.b3
  have h2 := hf.b4
  have hv := hf.v
  have hp := hf.p
  unfold pb at h1
  unfold nb at h2
  rw [sumR_eq] at h1
  rw [sumR_eq, sumR_eq] at h2
  have h2 : sumG (fun r : LC => Int.toNat (-lc r) * 2 ^ r.v) L.G + sumG (fun p : LPr => 2 * p.k * 2 ^ L.u) L.P < 2 ^ L.t := h2
  constructor
  · unfold ps
    rw [sumR_eq]
    exact dgt_sum L.t L.N (fun r => Int.toNat (lc r)) (fun r => r.A) L.G (fun j hj => Nat.lt_of_le_of_lt (sumG_mono fun r hr => Nat.mul_le_mul_left _ (Nat.le_of_lt (hv r hr j hj))) h1) i hi
  · have b1 : ∀ j, j < L.N → sumG (fun r => Int.toNat (-lc r) * dgt L.t r.A j) L.G ≤ sumG (fun r : LC => Int.toNat (-lc r) * 2 ^ r.v) L.G := fun j hj => sumG_mono fun r hr => Nat.mul_le_mul_left _ (Nat.le_of_lt (hv r hr j hj))
    have b2 : ∀ j, j < L.N → sumG (fun p : LPr => 2 * p.k * dgt L.t p.Q j) L.P ≤ sumG (fun p : LPr => 2 * p.k * 2 ^ L.u) L.P := fun j hj => sumG_mono fun p hq => Nat.mul_le_mul_left _ (hp p hq j hj).2
    have d1 := dgt_sum L.t L.N (fun r => Int.toNat (-lc r)) (fun r : LC => r.A) L.G (fun j hj => by have := b1 j hj; omega)
    have d2 := dgt_sum L.t L.N (fun p : LPr => 2 * p.k) (fun p => p.Q) L.P (fun j hj => by have := b2 j hj; omega)
    have e : L.ng = sumG (fun r : LC => Int.toNat (-lc r) * r.A) L.G + sumG (fun p : LPr => 2 * p.k * p.Q) L.P := by unfold ng; rw [sumR_eq, sumR_eq]; rfl
    rw [e, dgt_two (fun j hj => by rw [d1 j hj, d2 j hj]; have := b1 j hj; have := b2 j hj; omega) hi, d1 i hi, d2 i hi]
/-- the inequalities for one type -/
theorem elE_sound (hf : L.Fa) {c0 i d c : Nat} (hi : L.At i d c)
    (h : L.elE (2 ^ L.t) L.ml (vt L.t L.ln (tbl L.t L.E) d) L.go (oneN L.t L.N) (Nat.mul (Nat.pow 2 (Nat.pred L.t)) (oneN L.t L.N)) L.ps L.ng (Int.toNat L.c1) (Int.toNat (-L.c1)) (Nat.add (Nat.mul 2 L.oh) L.S)
      (Nat.add L.H (Nat.mul (Nat.add L.c2 (Nat.mul 2 L.S)) (oneN L.t L.N))) c0 i d c = true) :
    (∀ e j c', 2 * e ≤ 5 → L.At j ((d + e) % 5) c' → L.frm i j + (L.h i + L.h j) ≤ L.K * (crel 5 e (uncode c) (uncode c') : Int)) ∧
    L.frm i i + L.lin i + L.B ≤ 2 * (((L.n : Int) - 1) * L.h i) + 2 * (L.K * (crD 5 d (uncode c0) (uncode c) : Int)) + 2 * (L.k * (dgt L.t L.T i : Int)) := by
  have htp := hf.t0
  have h4 := hf.b1
  have h5 := hf.b2
  have iN := hi.lt hf
  unfold elE at h
  rw [force_eq, force_eq, force_eq, crN_vt, show sumR (fun p : Nat × Nat => Nat.mul (dg (2 ^ L.t) (Nat.mul L.t i) p.1) p.2) L.ml = L.row i from L.ml_row i, Bool.and_eq_true] at h
  obtain ⟨h1, h2⟩ := h
  have hH := hf.h
  have e2 : 2 ^ L.t = 2 * 2 ^ (L.t - 1) := by obtain ⟨s, hs⟩ : ∃ s, L.t = s + 1 := ⟨L.t - 1, by omega⟩; rw [hs, Nat.pow_succ, Nat.add_sub_cancel]; omega
  have go := fun {j : Nat} (hj : j < L.N) => go_dgt hf hj
  have one := fun {j : Nat} (hj : j < L.N) => show dgt L.t (oneN L.t L.N) j = 1 by rw [oneN_eq htp]; exact onesN_dgt _ htp _ j hj
  obtain ⟨cr64, crd⟩ := cr_dgt hf (d := d) (c := c)
  have Hi := hH i iN
  have hK := Nat.add_mul L.K 1 25
  -- the inequalities with all other types
  let CR : Nat := crP L.t L.ln L.E d c
  let k1 : Nat := dgt L.t L.go i + (L.S - dgt L.t L.H i) + (2 * L.oh + L.S)
  let k2 : Nat := L.c2 + 2 * L.S
  have key : ∀ j, j < L.N → dgt L.t (L.row i) j + dgt L.t L.H j + k2 ≤ L.K * dgt L.t CR j + dgt L.t L.go j + k1 := by
    have dZ : ∀ j, j < L.N → dgt L.t (L.K * CR + L.go + k1 * oneN L.t L.N) j = L.K * dgt L.t CR j + dgt L.t L.go j + k1 ∧ L.K * dgt L.t CR j + dgt L.t L.go j + k1 < 2 ^ (L.t - 1) := by
      have bd : ∀ j, j < L.N → L.K * dgt L.t CR j + dgt L.t L.go j + k1 < 2 ^ (L.t - 1) := fun j hj => by
        have b1 := Nat.mul_le_mul_left L.K (cr64 j)
        have b1 : L.K * dgt L.t CR j ≤ L.K * 25 := b1
        have b2 := (go hj).2
        have b3 := (go iN).2
        show _ + (dgt L.t L.go i + (L.S - dgt L.t L.H i) + (2 * L.oh + L.S)) < _
        omega
      intro j hj
      refine ⟨?_, bd j hj⟩
      have := dgt_sum L.t L.N (fun p : Nat × Nat => p.1) (fun p => p.2) [(L.K, CR), (1, L.go), (k1, oneN L.t L.N)] (fun j hj => by
        simp only [sumG]; rw [one hj]; have := bd j hj; omega) j hj
      simp only [sumG] at this
      rw [one hj, show L.K * CR + (1 * L.go + (k1 * oneN L.t L.N + 0)) = L.K * CR + L.go + k1 * oneN L.t L.N by omega] at this
      rw [this]; omega
    have dW : ∀ j, j < L.N → dgt L.t (L.row i + L.H + k2 * oneN L.t L.N) j = dgt L.t (L.row i) j + dgt L.t L.H j + k2 ∧ dgt L.t (L.row i) j + dgt L.t L.H j + k2 ≤ 2 ^ (L.t - 1) := by
      have bd : ∀ j, j < L.N → dgt L.t (L.row i) j + dgt L.t L.H j + k2 ≤ 2 ^ (L.t - 1) := fun j hj => by
        have b1 := row_le hf iN hj
        have b2 := hH j hj
        show _ + (L.c2 + 2 * L.S) ≤ _
        omega
      intro j hj
      refine ⟨?_, bd j hj⟩
      have := dgt_sum L.t L.N (fun p : Nat × Nat => p.1) (fun p => p.2) [(1, L.row i), (1, L.H), (k2, oneN L.t L.N)] (fun j hj => by
        simp only [sumG]; rw [one hj]; have := bd j hj; have := Nat.pow_pos (n := L.t - 1) (show 0 < 2 by decide); omega) j hj
      simp only [sumG] at this
      rw [one hj, show 1 * L.row i + (1 * L.H + (k2 * oneN L.t L.N + 0)) = L.row i + L.H + k2 * oneN L.t L.N by omega] at this
      rw [this]; omega
    intro j hj
    have h6 := ok_cmp (Z := L.K * CR + L.go + k1 * oneN L.t L.N) (W := L.row i + L.H + k2 * oneN L.t L.N) htp (by omega) (by
      have e : L.K * CR + L.go + k1 * oneN L.t L.N + 2 ^ (L.t - 1) * oneN L.t L.N - (L.row i + L.H + k2 * oneN L.t L.N) = (L.K * CR + L.go) + (k1 * oneN L.t L.N + 2 ^ (L.t - 1) * oneN L.t L.N) - (L.row i + (L.H + k2 * oneN L.t L.N)) := by rw [Nat.add_assoc, Nat.add_assoc (L.row i)]
      rw [e]; exact h1) (fun j hj => by rw [(dZ j hj).1]; exact (dZ j hj).2) (fun j hj => by rw [(dW j hj).1]; exact (dW j hj).2) hj
    rw [(dZ j hj).1, (dW j hj).1] at h6; exact h6
  constructor
  · intro e j c' he hj
    have hd := hi.1
    have jN := hj.lt hf
    have h6 := key _ jN
    have hj' := hj
    obtain ⟨hd', k, hk, rfl⟩ := hj'
    rw [show dgt L.t CR (L.O.getD ((d + e) % 5) 0 + k) = crel 5 (((d + e) % 5 + 5 - d) % 5) (uncode c) (uncode c') from crd _ k c' hd' hk, show ((d + e) % 5 + 5 - d) % 5 = e by omega, row_eq hf iN jN, (go jN).1] at h6
    generalize L.O.getD ((d + e) % 5) 0 + k = j at *
    have h7 : _ + (L.c2 + 2 * L.S) ≤ _ + (dgt L.t L.go i + (L.S - dgt L.t L.H i) + (2 * L.oh + L.S)) := h6
    rw [(go iN).1] at h7
    have h8 := Int.ofNat_le.mpr h7
    have h9 := dot_shift L.t i j L.G
    have s1 : ((L.S - dgt L.t L.H i : Nat) : Int) = (L.S : Int) - dgt L.t L.H i := Int.ofNat_sub Hi
    have s2 : (L.c2 : Int) = (sumG (fun r : LC => r.g * (r.o * r.o)) L.G : Nat) := by unfold c2; rw [sumR_eq]; rfl
    have s3 := sumG_int (fun p : LPr => dgt L.t p.A i * dgt L.t p.Q j + dgt L.t p.Q i * dgt L.t p.A j) L.P
    rw [lsum_ext (fun p : LPr => by rw [Int.natCast_add, Int.natCast_mul, Int.natCast_mul]) L.P] at s3
    simp only [Int.natCast_add, Int.natCast_mul, s1, s2, s3] at h8
    show lsum (fun r : LC => (r.g : Int) * (((dgt L.t r.A i : Int) - r.o) * ((dgt L.t r.A j : Int) - r.o))) L.G + lsum (fun p : LPr => (dgt L.t p.A i : Int) * dgt L.t p.Q j + dgt L.t p.Q i * dgt L.t p.A j) L.P
      + (((dgt L.t L.H i : Int) - L.oh) + ((dgt L.t L.H j : Int) - L.oh)) ≤ _
    omega
  · have h3 := Nat.le_of_ble_eq_true h2
    obtain ⟨m1, m2⟩ := lin_dgt hf iN
    have h3 : dgt L.t (L.row i) i + dgt L.t L.ps i + Int.toNat L.c1 + 2 * dgt L.t L.H i ≤ dgt L.t L.ng i + 2 * L.n * dgt L.t L.H i + (2 * (L.K * crD 5 d (uncode c0) (uncode c) + L.k * dgt L.t L.T i) + Int.toNat (-L.c1)) := h3
    rw [row_eq hf iN iN, m1, m2] at h3
    have h3 := Int.ofNat_le.mpr h3
    have l1 := lin_id L.t i L.G
    have l2 : lsum (fun p : LPr => (dgt L.t p.A i : Int) * dgt L.t p.Q i + dgt L.t p.Q i * dgt L.t p.A i) L.P = ((sumG (fun p : LPr => dgt L.t p.A i * dgt L.t p.Q i + dgt L.t p.Q i * dgt L.t p.A i) L.P : Nat) : Int) := by
      rw [sumG_int]; apply lsum_ext; intro p
      rw [Int.natCast_add, Int.natCast_mul, Int.natCast_mul]
    have l3 : lsum (fun p : LPr => -(2 * p.k) * (dgt L.t p.Q i : Int)) L.P = -((sumG (fun p : LPr => 2 * p.k * dgt L.t p.Q i) L.P : Nat) : Int) := by
      rw [sumG_int]
      generalize L.P = P
      induction P with
      | nil => rfl
      | cons p P ih => simp only [lsum]; rw [ih, Int.natCast_mul, Int.natCast_mul]; grind
    have l4 : ((Int.toNat L.c1 : Nat) : Int) - (Int.toNat (-L.c1) : Nat) = lsum (fun r : LC => (r.g : Int) * (r.o * r.o) - r.g * ((r.a + r.b) * r.o)) L.G + L.B + 2 * (((L.n : Int) - 1) * L.oh) := by
      show _ = L.c1; omega
    unfold frm lin h
    rw [l2, l3]
    show lsum (fun r : LC => (r.g : Int) * (((dgt L.t r.A i : Int) - r.o) * ((dgt L.t r.A i : Int) - r.o))) L.G + _ + (lsum (fun r : LC => (r.g : Int) * ((r.a + r.b) * ((dgt L.t r.A i : Int) - r.o))) L.G + _) + L.B ≤ 2 * (((L.n : Int) - 1) * ((dgt L.t L.H i : Int) - L.oh)) + _ + _
    simp only [Int.natCast_add, Int.natCast_mul] at h3
    generalize lsum _ L.G = s1 at *
    generalize lsum _ L.G = s2 at *
    generalize lsum _ L.G = s3 at *
    generalize (sumG _ L.G : Int) = s4 at *
    generalize (sumG _ L.G : Int) = s5 at *
    generalize (sumG _ L.G : Int) = s6 at *
    generalize (sumG _ L.P : Int) = s7 at *
    generalize (sumG _ L.P : Int) = s8 at *
    generalize ((Int.toNat L.c1 : Nat) : Int) = s9 at *
    generalize ((Int.toNat (-L.c1) : Nat) : Int) = s10 at *
    grind
theorem covP_sound {E : List (List Nat)} {Pa : List (Nat × Nat × Nat)} (h : covP E Pa = true) {d k c : Nat} (hd : d < 5) (hk : (E.getD d [])[k]? = some c) : ∃ q, q ∈ Pa ∧ q.1 = d ∧ q.2.1 ≤ k ∧ k < q.2.1 + q.2.2 := by
  have h1 : k < (E.getD d []).length := by
    rcases Nat.lt_or_ge k (E.getD d []).length with h | h
    · exact h
    · rw [List.getElem?_eq_none h] at hk; exact absurd hk (by simp)
  have h2 := List.all_eq_true.mp (List.all_eq_true.mp h d (List.mem_range.mpr hd)) k (List.mem_range.mpr h1)
  rw [List.any_eq_true] at h2
  obtain ⟨q, h3, h4⟩ := h2
  rw [Bool.and_eq_true, Bool.and_eq_true] at h4
  exact ⟨q, h3, Nat.eq_of_beq_eq_true h4.1, Nat.le_of_ble_eq_true h4.2.1, Nat.le_of_ble_eq_true h4.2.2⟩
theorem flip5 : Flip 5 := by decide
/-- the certificate is correct if the tests for all ranges succeed -/
theorem okR_sound {c0 : Nat} {Pa : List (Nat × Nat × Nat)} (hF : L.factD = true) (hc : covP L.E Pa = true) (h : ∀ q, q ∈ Pa → ∃ Pb, q ∈ Pb ∧ L.okR c0 Pb = true) : L.Ok c0 := by
  have hf := fact_parts hF
  have key : ∀ i d c, L.At i d c → (∀ e j c', 2 * e ≤ 5 → L.At j ((d + e) % 5) c' → L.frm i j + (L.h i + L.h j) ≤ L.K * (crel 5 e (uncode c) (uncode c') : Int)) ∧
      L.frm i i + L.lin i + L.B ≤ 2 * (((L.n : Int) - 1) * L.h i) + 2 * (L.K * (crD 5 d (uncode c0) (uncode c) : Int)) + 2 * (L.k * (dgt L.t L.T i : Int)) := fun i d c hi => by
    obtain ⟨h1, k, h2, h3⟩ := hi
    obtain ⟨q, q1, q2, q3, q4⟩ := covP_sound hc h1 h2
    obtain ⟨Pb, q5, q6⟩ := h q q1
    unfold okR at q6
    rw [ev_eq, force_eq, evLL_eq, evN_eq, evL_eq, force_eq, force_eq, force_eq, force_eq, force_eq, force_eq, force_eq, force_eq, force_eq] at q6
    have h4 := allL_sound q6 q q5
    rw [evLL_eq] at h4
    have ev : vt L.t (fun d => ((List.range 5).map L.ln).getD d 0) (tbl L.t L.E) q.1 = vt L.t L.ln (tbl L.t L.E) q.1 := by
      have e8 : ∀ d, d < 5 → ((List.range 5).map L.ln).getD d 0 = L.ln d := fun d hd => by
        rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hd]; rfl
      unfold vt
      apply List.map_congr_left; intro a _
      apply List.map_congr_left; intro p _
      exact catN_len 5 0 fun d hd => e8 d (by omega)
    rw [ev] at h4
    have h5 : (((L.E.getD q.1 []).drop q.2.1).take q.2.2)[k - q.2.1]? = some c := by
      rw [List.getElem?_take_of_lt (by omega), List.getElem?_drop, show q.2.1 + (k - q.2.1) = k by omega, q2]; exact h2
    have h6 := allX_sound h4 (k - q.2.1) c h5
    rw [show Nat.add (L.O.getD q.1 0) q.2.1 + (k - q.2.1) = i by show L.O.getD q.1 0 + q.2.1 + (k - q.2.1) = i; rw [h3, q2]; omega, q2] at h6
    exact elE_sound hf ⟨h1, k, h2, h3⟩ h6
  refine ⟨hf.sh, fun i d c i' d' c' h h' => ?_, fun i d c hi => (key i d c hi).2⟩
  rcases cr_half flip5 ⟨d, c, []⟩ ⟨d', c', []⟩ h.1 h'.1 with ⟨e, h1, h2, h3⟩ | ⟨e, h1, h2, h3⟩
  · rw [h3]
    have h2 : (d + e) % 5 = d' := h2
    subst h2; exact (key i d c h).1 e i' c' h1 h'
  · rw [h3]
    have h2 : (d' + e) % 5 = d := h2
    subst h2
    rw [frm_symm, Int.add_comm (L.h i)]; exact (key i' d' c' h').1 e i c h1 h
/-- all types of the lists -/
def allR (E : List (List Nat)) : List (Nat × Nat × Nat) := (List.range 5).map fun d => (d, 0, (E.getD d []).length)
noncomputable def okD (L : Loc5) (c0 : Nat) : Bool := and L.factD (and (covP L.E (allR L.E)) (L.okR c0 (allR L.E)))
theorem okD_sound {c0 : Nat} (h : L.okD c0 = true) : L.Ok c0 := by
  unfold okD at h
  rw [Bool.and_eq_true, Bool.and_eq_true] at h
  exact okR_sound h.1 h.2.1 fun q hq => ⟨_, hq, h.2.2⟩
end Loc5
end BookCrossing.Cyclic.Five
