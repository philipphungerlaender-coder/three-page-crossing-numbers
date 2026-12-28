import BookCrossing.Cyclic.Loc
import BookCrossing.Cyclic.Full
/-!
Certificates for short lists of types. The values of a coordinate on all types of the list are the digits of one large number, and the inner products of one type with all types of the list are the digits of a sum of such numbers.
The quadratic form may also use additional conditions. Suppose that the sum of nonnegative values `A` over a list of types is at least `k`.
Then the product of `sum A - k` and of a second linear form with nonnegative values `Q` is not negative.
-/
namespace BookCrossing.Cyclic
open BookCrossing BookCrossing.Check

/-! ### Digits -/
/-- digit `j` in base `2 ^ t` -/
def dgt (t A j : Nat) : Nat := Nat.mod (Nat.shiftRight A (Nat.mul t j)) (Nat.pow 2 t)
theorem dgt_eq (t A j : Nat) : dgt t A j = A / 2 ^ (t * j) % 2 ^ t := by
  show A >>> (t * j) % 2 ^ t = _; rw [Nat.shiftRight_eq_div_pow]
theorem dgt_lt (t A j : Nat) : dgt t A j < 2 ^ t := Nat.mod_lt _ (Nat.pow_pos (by decide))
/-- the number with the digits `F 0, …, F (N - 1)` -/
def pkN (t : Nat) (F : Nat → Nat) : Nat → Nat
  | 0 => 0
  | N + 1 => pkN t F N + 2 ^ (t * N) * F N
theorem pkN_lt {t : Nat} {F : Nat → Nat} : ∀ N, (∀ j, j < N → F j < 2 ^ t) → pkN t F N < 2 ^ (t * N)
  | 0, _ => by simp [pkN]
  | N + 1, h => by
    have h1 := pkN_lt N fun j hj => h j (by omega)
    have h2 := Nat.mul_le_mul_left (2 ^ (t * N)) (Nat.succ_le_of_lt (h N (by omega)))
    rw [Nat.mul_succ, ← Nat.pow_add] at h2
    show pkN t F N + 2 ^ (t * N) * F N < 2 ^ (t * (N + 1))
    rw [Nat.mul_succ]; omega
theorem mod_pkN (t A : Nat) : ∀ N, A % 2 ^ (t * N) = pkN t (dgt t A) N
  | 0 => by simp [pkN, Nat.mod_one]
  | N + 1 => by
    show _ = pkN t (dgt t A) N + 2 ^ (t * N) * dgt t A N
    rw [← mod_pkN t A N, dgt_eq, Nat.mul_succ, Nat.pow_add, Nat.mod_mul]
theorem dgt_mod {t A j N : Nat} (h : j < N) : dgt t (A % 2 ^ (t * N)) j = dgt t A j := by
  rw [dgt_eq, dgt_eq]
  obtain ⟨k, hk⟩ : ∃ k, t * N = t * j + (t + k) := by
    have := Nat.mul_le_mul_left t (Nat.succ_le_of_lt h)
    rw [Nat.mul_succ] at this
    exact ⟨t * N - (t * j + t), by omega⟩
  rw [hk, Nat.pow_add, Nat.mod_mul_right_div_self, Nat.pow_add, Nat.mod_mul_right_mod]
theorem dgt_pkN {t : Nat} {F : Nat → Nat} : ∀ N, (∀ j, j < N → F j < 2 ^ t) → ∀ j, j < N → dgt t (pkN t F N) j = F j
  | 0, _, j, h => absurd h (by omega)
  | N + 1, h, j, hj => by
    have h1 := pkN_lt N fun j hj => h j (by omega)
    show dgt t (pkN t F N + 2 ^ (t * N) * F N) j = F j
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with h2 | h2
    · rw [← dgt_mod h2, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h1]
      exact dgt_pkN N (fun j hj => h j (by omega)) j h2
    · subst h2
      rw [dgt_eq, Nat.add_mul_div_left _ _ (Nat.pow_pos (by decide)), Nat.div_eq_of_lt h1, Nat.zero_add, Nat.mod_eq_of_lt (h j (by omega))]
theorem pkN_add (t : Nat) (F G : Nat → Nat) : ∀ N, pkN t (fun j => F j + G j) N = pkN t F N + pkN t G N
  | 0 => rfl
  | N + 1 => by simp only [pkN]; rw [pkN_add t F G N, Nat.mul_add]; omega
theorem pkN_mul (t y : Nat) (F : Nat → Nat) : ∀ N, pkN t (fun j => y * F j) N = y * pkN t F N
  | 0 => rfl
  | N + 1 => by simp only [pkN]; rw [pkN_mul t y F N, Nat.mul_add, Nat.mul_left_comm]
theorem pkN_zero (t : Nat) : ∀ N, pkN t (fun _ => 0) N = 0
  | 0 => rfl
  | N + 1 => by simp only [pkN]; rw [pkN_zero t N]; simp
/-- digits of a sum of multiples of numbers -/
theorem dgt_sum {ι : Type} (t N : Nat) (y A : ι → Nat) (L : List ι) (h : ∀ j, j < N → sumG (fun r => y r * dgt t (A r) j) L < 2 ^ t) (j : Nat) (hj : j < N) :
    dgt t (sumG (fun r => y r * A r) L) j = sumG (fun r => y r * dgt t (A r) j) L := by
  have key : ∀ L : List ι, sumG (fun r => y r * A r) L % 2 ^ (t * N) = pkN t (fun j => sumG (fun r => y r * dgt t (A r) j) L) N % 2 ^ (t * N) := by
    intro L
    induction L with
    | nil => simp only [sumG]; rw [pkN_zero]
    | cons r L ih =>
      simp only [sumG]
      rw [pkN_add t (fun j => y r * dgt t (A r) j), pkN_mul, ← mod_pkN, Nat.add_mod, ih, Nat.add_mod (y r * (A r % 2 ^ (t * N)))]
      congr 2
      rw [Nat.mul_mod, Nat.mul_mod (y r) (A r % _), Nat.mod_mod]
  rw [← dgt_mod hj, key L, dgt_mod hj]
  exact dgt_pkN N h j hj

/-! ### The data -/
/-- a coordinate: weight, shift, bound `2 ^ v` for the digits, packed values, and the two integers of `Coo` -/
structure LC where
  g : Nat
  o : Nat
  v : Nat
  A : Nat
  a : Int
  b : Int
/-- a product: packed values `A` and `Q`, and the bound `k` for the sum of the values `A` -/
structure LPr where
  A : Nat
  Q : Nat
  k : Nat
/-- A certificate for a short list. `E` contains the page functions for every distance from the root, and `O` the index of the first type of every distance.
The digits have `t` bits. The values of `H` are shifted by `oh` and are at most `S`, and the values `Q` of the products have at most `u` bits. -/
structure LocC where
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
/-- a test for the elements of a list and their indices -/
noncomputable def allX (p : Nat → Nat → Bool) (L : List Nat) : Nat → Bool :=
  List.rec (motive := fun _ => Nat → Bool) (fun _ => true) (fun c _ ih i => and (p i c) (ih (Nat.succ i))) L
theorem allX_sound {p : Nat → Nat → Bool} : ∀ {L : List Nat} {i : Nat}, allX p L i = true → ∀ k c, L[k]? = some c → p (i + k) c = true
  | [], _, _, k, c, h => by simp at h
  | a :: L, i, h, k, c, hk => by
    have h' : (p i a && allX p L (i + 1)) = true := h
    rw [Bool.and_eq_true] at h'
    match k, hk with
    | 0, hk => simp at hk; rw [← hk]; exact h'.1
    | k + 1, hk =>
      have := allX_sound h'.2 k c (by simpa using hk)
      rw [show i + (k + 1) = i + 1 + k by omega]; exact this
/-- a test for all numbers below `n` -/
noncomputable def allB (p : Nat → Bool) (n : Nat) : Bool := Nat.rec (motive := fun _ => Bool) true (fun i ih => and (p i) ih) n
theorem allB_sound {p : Nat → Bool} : ∀ {n : Nat}, allB p n = true → ∀ i, i < n → p i = true
  | 0, _, _, h => absurd h (by omega)
  | n + 1, h, i, hi => by
    have h' : (p n && allB p n) = true := h
    rw [Bool.and_eq_true] at h'
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h1 | h1
    · exact allB_sound h'.2 i h1
    · rw [h1]; exact h'.1

theorem sumG_mono {ι : Type} {F G : ι → Nat} : ∀ {L : List ι}, (∀ a, a ∈ L → F a ≤ G a) → sumG F L ≤ sumG G L
  | [], _ => Nat.le_refl _
  | a :: L, h => Nat.add_le_add (h a (by simp)) (sumG_mono fun b hb => h b (by simp [hb]))
/-- the inner product with shifts -/
theorem dot_shift (t : Nat) (i j : Nat) : ∀ G : List LC, lsum (fun r : LC => (r.g : Int) * (((dgt t r.A i : Int) - r.o) * ((dgt t r.A j : Int) - r.o))) G + (sumG (fun r : LC => r.g * r.o * dgt t r.A i) G : Int) + (sumG (fun r : LC => r.g * r.o * dgt t r.A j) G : Int)
    = (sumG (fun r : LC => r.g * dgt t r.A i * dgt t r.A j) G : Int) + (sumG (fun r : LC => r.g * (r.o * r.o)) G : Int)
  | [] => by simp [lsum, sumG]
  | r :: G => by
    have ih := dot_shift t i j G
    simp only [lsum, sumG, Int.natCast_add, Int.natCast_mul]
    generalize (dgt t r.A i : Int) = x at *
    generalize (dgt t r.A j : Int) = y at *
    generalize lsum _ G = s at *
    generalize (sumG _ G : Int) = s1 at *
    generalize (sumG _ G : Int) = s2 at *
    generalize (sumG _ G : Int) = s3 at *
    generalize (sumG _ G : Int) = s4 at *
    grind

theorem sumG_int {ι : Type} (F : ι → Nat) : ∀ L : List ι, ((sumG F L : Nat) : Int) = lsum (fun a => (F a : Int)) L
  | [] => rfl
  | a :: L => by simp only [sumG, lsum]; rw [Int.natCast_add, sumG_int F L]

namespace LocC
variable (L : LocC)
/-- the type with the index `i` has the distance `d` from the root and the page function with the index `c` -/
def At (i d c : Nat) : Prop := d < 8 ∧ ∃ k, (L.E.getD d [])[k]? = some c ∧ i = L.O.getD d 0 + k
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
structure Ok (L : LocC) (c0 : Nat) : Prop where
  sh : ∀ r, r ∈ L.G → r.a = r.b ∨ r.a = r.b + 1
  pair : ∀ i d c i' d' c', L.At i d c → L.At i' d' c' → L.frm i i' + (L.h i + L.h i') ≤ L.K * ((⟨d, c, []⟩ : Ent).cr 8 ⟨d', c', []⟩ : Int)
  one : ∀ i d c, L.At i d c → L.frm i i + L.lin i + L.B ≤ 2 * (((L.n : Int) - 1) * L.h i) + 2 * (L.K * (crD 8 d (uncode c0) (uncode c) : Int)) + 2 * (L.k * (dgt L.t L.T i : Int))
/-- The bound for a list of types with a root `x`. The function `ix` gives the index of a type in the short list. -/
theorem bound {c0 : Nat} (ho : L.Ok c0) {ι : Type} (J : List ι) (co : ι → ι → Int) (cx : ι → Int) (ix : ι → Nat) (ds cs : ι → Nat) (hl : J.length = L.n)
    (hat : ∀ y, y ∈ J → L.At (ix y) (ds y) (cs y)) (hco : ∀ y, y ∈ J → ∀ z, z ∈ J → co y z = ((⟨ds y, cs y, []⟩ : Ent).cr 8 ⟨ds z, cs z, []⟩ : Int))
    (hcx : ∀ y, y ∈ J → cx y = (crD 8 (ds y) (uncode c0) (uncode (cs y)) : Int)) (hP : ∀ p, p ∈ L.P → (p.k : Int) ≤ lsum (fun y => (dgt L.t p.A (ix y) : Int)) J) :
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
end LocC

/-! ### Lists of types with a root -/
/-- the page function in the reversed order -/
def revc (m c : Nat) : Nat := code m fun i => uncode c (m - 1 - i)
/-- The bound of a certificate for a short list. The map `φ` is the identity or the reflection, and the pairs in `Z` give the conditions for the products. -/
theorem loc_case (hG : Geo 8) {L : LocC} {c0 : Nat} (ho : L.Ok c0) (φ : Ty 8 → Ty 8) (hφ : ∀ y z, Ty.co (φ y) (φ z) = Ty.co y z) (x : Ty 8) (J : List (Ty 8)) (hl : J.length = L.n)
    (hx : ∀ i, i < 8 → uncode c0 i = rel (φ x) i) (S : Ty 8 → Int) (N : Nat) {Z : List (LPr × (Ty 8 → Int))} (hZ : ∀ p, p ∈ L.P → ∃ v, (p, v) ∈ Z) (hV : ∀ s, s ∈ Z → (s.1.k : Int) ≤ lsum s.2 J)
    (hy : ∀ y, y ∈ J → ∃ i d c, L.At i d c ∧ d = dist (φ x) (φ y) ∧ (∀ i, i < 8 → uncode c i = rel (φ y) i) ∧ ((N * dgt L.t L.T i : Nat) : Int) ≤ S y ∧ ∀ s, s ∈ Z → s.2 y ≤ (dgt L.t s.1.A i : Int)) :
    ∃ t : Int, N * t ≤ lsum S J ∧ L.B * L.n ≤ 2 * (L.K * pairs (fun x y => (Ty.co x y : Int)) (x :: J)) + 2 * (L.k * t) + lsum (fun r : LC => (r.g : Int) * (r.a * r.b)) L.G := by
  have h1 : ∀ y, ∃ a : Nat × Nat × Nat, y ∈ J → L.At a.1 a.2.1 a.2.2 ∧ a.2.1 = dist (φ x) (φ y) ∧ (∀ i, i < 8 → uncode a.2.2 i = rel (φ y) i) ∧ ((N * dgt L.t L.T a.1 : Nat) : Int) ≤ S y ∧ ∀ s, s ∈ Z → s.2 y ≤ (dgt L.t s.1.A a.1 : Int) := by
    intro y
    by_cases h : y ∈ J
    · obtain ⟨i, d, c, h2⟩ := hy y h
      exact ⟨(i, d, c), fun _ => h2⟩
    · exact ⟨(0, 0, 0), fun h' => absurd h' h⟩
  obtain ⟨F, hF⟩ := Classical.axiomOfChoice h1
  have b := LocC.bound ho J (fun y z => (Ty.co y z : Int)) (fun y => (Ty.co x y : Int)) (fun y => (F y).1) (fun y => (F y).2.1) (fun y => (F y).2.2) hl (fun y hy => (hF y hy).1) (fun y hy z hz => ?_) (fun y hy => ?_) (fun p hp => ?_)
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
    show _ = crT 8 (F y).2.1 (uncode (F y).2.2) (F z).2.1 (uncode (F z).2.2)
    rw [d1, d2, crT_congr _ _ c1 c2, ← hφ y z]
    exact co_crT hG (φ x) (φ y) (φ z)
  · obtain ⟨_, d1, c1, _⟩ := hF y hy
    congr 1
    have h2 := crD_eq (m := 8) (by decide) (Nat.zero_le (F y).2.1) (uncode c0) (uncode (F y).2.2) (fun i _ => uncode_lt c0 i) (fun i _ => uncode_lt _ i)
    rw [Nat.sub_zero] at h2
    have h3 := co_crT hG (φ x) (φ x) (φ y)
    rw [show dist (φ x) (φ x) = 0 from by unfold dist; rw [ite_eq_left (Nat.le_refl _)]; omega] at h3
    rw [h2, crT_congr _ _ hx c1, d1, ← hφ x y]; exact h3
  · obtain ⟨v, h2⟩ := hZ p hp
    exact Int.le_trans (hV _ h2) (lsum_mono fun y hy => (hF y hy).2.2.2.2 _ h2)

namespace LocC
/-- the list of a root, directly or after the reflection -/
def El (L : LocC) (mi : Bool) (e : Nat) : List Nat := bif mi then (L.E.getD (Nat.mod (Nat.sub 8 e) 8) []).map (revc 8) else L.E.getD e []
def Ol (L : LocC) (mi : Bool) (e : Nat) : Nat := bif mi then L.O.getD (Nat.mod (Nat.sub 8 e) 8) 0 else L.O.getD e 0
end LocC
end BookCrossing.Cyclic
