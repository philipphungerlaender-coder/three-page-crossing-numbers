import BookCrossing.Order.Dual
/-! # One page

The lower bound for the number of crossings of a set of chords. -/
namespace BookCrossing.Order
variable {m n p d X : Nat}

/-! ### Lengths of lists -/
theorem length_flatMap_S {α : Type} (f : Nat → List α) : ∀ n, (((List.range n).flatMap f).length : Int) = S n fun i => ((f i).length : Int)
  | 0 => rfl
  | n + 1 => by rw [List.range_succ, List.flatMap_append, List.length_append, Int.natCast_add, length_flatMap_S f n, S_succ]; simp
theorem length_map_S {α : Type} (f : Nat → α) (n : Nat) : (((List.range n).map f).length : Int) = n := by simp
theorem S_step (g : Int) (j0 : Nat) : ∀ q : Nat, S q (fun k => if k < j0 then 1 else g) = q + (g - 1) * ((q - j0 : Nat) : Int)
  | 0 => by simp [S]
  | q + 1 => by
    rw [S_succ, S_step g j0 q]
    by_cases h : q < j0
    · rw [ite_eq_left h, show q - j0 = 0 by omega, show q + 1 - j0 = 0 by omega]; push_cast; omega
    · rw [ite_eq_right h, show q + 1 - j0 = q - j0 + 1 by omega]; push_cast; grind
/-- The points of an arc that are not among the last ones count once, the other ones `g` times. -/
theorem count_points (g : Int) (i0 j0 q : Nat) : ∀ p : Nat, S p (fun k => S q fun k' => if k < i0 ∨ k' < j0 then 1 else g) = p * q + (g - 1) * (((p - i0 : Nat) : Int) * ((q - j0 : Nat) : Int))
  | 0 => by simp [S]
  | p + 1 => by
    rw [S_succ, count_points g i0 j0 q p]
    by_cases h : p < i0
    · rw [S_ext (G := fun _ => 1) (fun k' => ite_eq_left (Or.inl h)) q, S_const, show p - i0 = 0 by omega, show p + 1 - i0 = 0 by omega]; push_cast; grind
    · rw [S_ext (G := fun k' => if k' < j0 then 1 else g) (fun k' => by simp [h]) q, S_step, show p + 1 - i0 = p - i0 + 1 by omega]; push_cast; grind

/-- the product of the numbers of missing a-vertices and b-vertices for an arc -/
def phi (K : Circ m n) (p d σ a b : Nat) : Int := ((p - K.ia σ a b : Nat) : Int) * ((d + 1 - K.jb σ a b : Nat) : Int)
/-- the sum over both arcs of all chords -/
def Phi (K : Circ m n) (p d : Nat) : Int := S 2 fun σ => S m fun a => S n fun b => phi K p d σ a b
/-- the sum over both arcs of the chords in `G` -/
def PhiOn (K : Circ m n) (p d : Nat) (G : Nat → Nat → Bool) : Int := S 2 fun σ => S m fun a => S n fun b => if G a b then phi K p d σ a b else 0
/-- the number of chords in `G` -/
def edges (m n : Nat) (G : Nat → Nat → Bool) : Int := S m fun a => S n fun b => if G a b then 1 else 0
/-- the number of crossings in `G` -/
def crs (K : Circ m n) (G : Nat → Nat → Bool) : Int :=
  S n fun b => S n fun b' => S m fun a => S m fun a' => if b < b' ∧ G a b ∧ G a' b' ∧ a ≠ a' ∧ K.J a b a' b' ≠ 0 then 1 else 0

/-! ### The first linear system -/
/-- the coefficients of the polynomials: `tag = 0, 1` for the two arcs, `tag = 2, 3` for the two families of polynomials at the chords of `G` -/
def co (n p d : Nat) (z : Nat → Int) (tag a b i j : Nat) : Int := z (cd 4 n p (d + 1) tag a b i j)
/-- the sum of the first three families and the dual of the fourth one -/
def tot0 (K : Circ m n) (p d X : Nat) (z : Nat → Int) (a b i j : Nat) : Int :=
  co n p d z 0 a b i j + co n p d z 1 a b i j + co n p d z 2 a b i j + dual K p d X (co n p d z 3) a b i j
def at' (K : Circ m n) (p d X tag σ a b k k' : Nat) (z : Nat → Int) : Int := fam p d (co n p d z tag) a b (nA K σ a b k) (X * nB K σ a b k')
def E1 (K : Circ m n) (p d X : Nat) (G : Nat → Nat → Bool) : List ((Nat → Int) → Int) :=
  (List.range 2).flatMap fun σ => (List.range m).flatMap fun a => (List.range n).flatMap fun b => (List.range p).flatMap fun k => (List.range (d + 1)).flatMap fun k' =>
    if k < K.ia σ a b ∨ k' < K.jb σ a b then [at' K p d X σ σ a b k k'] else if G a b then [at' K p d X 2 σ a b k k', at' K p d X 3 σ a b k k'] else []
def E2 (m n p d : Nat) (G : Nat → Nat → Bool) : List ((Nat → Int) → Int) :=
  (List.range m).flatMap fun a => (List.range n).flatMap fun b => if G a b then [] else (List.range p).flatMap fun i => (List.range (d + 1)).flatMap fun j =>
    [fun z => co n p d z 2 a b i j, fun z => co n p d z 3 a b i j]
def E3 (K : Circ m n) (p d X : Nat) : List ((Nat → Int) → Int) :=
  (List.range p).flatMap fun i => (List.range (d + 1)).flatMap fun j =>
    ((List.range m).flatMap fun a => (List.range (d + 2)).map fun e => fun z => S n fun b => ((X : Int) * b) ^ e * tot0 K p d X z a b i j) ++
    ((List.range (n - (d + 2))).flatMap fun b => (List.range (p + 1)).map fun e => fun z => S m fun a => (a : Int) ^ e * tot0 K p d X z a (d + 2 + b) i j)
def E4 (K : Circ m n) (p d X : Nat) (G : Nat → Nat → Bool) : List ((Nat → Int) → Int) :=
  (List.range n).flatMap fun b => (List.range n).flatMap fun b' => (List.range m).flatMap fun a => (List.range m).flatMap fun a' =>
    if b < b' ∧ G a b ∧ G a' b' ∧ a ≠ a' ∧ K.J a b a' b' ≠ 0 then [fun z => fam p d (co n p d z 2) a' b' a (X * b), fun z => fam p d (co n p d z 3) a' b' a (X * b)] else []

theorem S_sub2 (F G : Nat → Nat → Int) (m n : Nat) : S m (fun a => S n fun b => F a b - G a b) = (S m fun a => S n fun b => F a b) - S m fun a => S n fun b => G a b := by
  rw [← S_sub]; exact S_ext (fun a => S_sub (F a) (G a) n) m
theorem length_E1 (K : Circ m n) (G : Nat → Nat → Bool) : ((E1 K p d X G).length : Int) = 2 * (m * n * (p * (d + 1))) - Phi K p d + 2 * PhiOn K p d G := by
  unfold E1 Phi PhiOn
  simp only [length_flatMap_S]
  have h1 : ∀ σ a b, S p (fun k => S (d + 1) fun k' => ((if k < K.ia σ a b ∨ k' < K.jb σ a b then [at' K p d X σ σ a b k k'] else
      if G a b then [at' K p d X 2 σ a b k k', at' K p d X 3 σ a b k k'] else [] : List ((Nat → Int) → Int)).length : Int))
      = (p * (d + 1) - phi K p d σ a b) + 2 * (if G a b then phi K p d σ a b else 0) := by
    intro σ a b
    rw [S_ext (G := fun k => S (d + 1) fun k' => if k < K.ia σ a b ∨ k' < K.jb σ a b then 1 else (if G a b then 2 else 0)) (fun k => S_ext (fun k' => by
      split
      · rfl
      · split <;> rfl) (d + 1)) p, count_points]
    unfold phi
    split <;> push_cast <;> grind
  simp only [h1]
  rw [S_ext (G := fun σ => (S m fun a => S n fun b => ((p : Int) * (d + 1) - phi K p d σ a b)) + 2 * S m fun a => S n fun b => if G a b then phi K p d σ a b else 0)
    (fun σ => by rw [S_add2, S_mul2]) 2, S_add, S_mul]
  rw [S_ext (G := fun σ => (m : Int) * (n * (p * (d + 1))) - S m fun a => S n fun b => phi K p d σ a b) (fun σ => by
    rw [S_sub2, S_ext (fun a => S_const ((p : Int) * (d + 1)) n) m, S_const]) 2, S_sub, S_const]
  grind
theorem length_E2 (G : Nat → Nat → Bool) : ((E2 m n p d G).length : Int) = 2 * (m * n * (p * (d + 1))) - 2 * (p * (d + 1)) * edges m n G := by
  unfold E2 edges
  simp only [length_flatMap_S]
  have h1 : ∀ a b, ((if G a b then [] else (List.range p).flatMap fun i => (List.range (d + 1)).flatMap fun j =>
      [fun z => co n p d z 2 a b i j, fun z => co n p d z 3 a b i j] : List ((Nat → Int) → Int)).length : Int) = 2 * (p * (d + 1)) - 2 * (p * (d + 1)) * (if G a b then 1 else 0) := by
    intro a b
    split
    · simp
    · simp only [length_flatMap_S]
      have h2 : S p (fun _ => S (d + 1) fun _ => (2 : Int)) = 2 * (p * (d + 1)) := by
        rw [S_ext (G := fun _ => ((d + 1 : Nat) : Int) * 2) (fun i => S_const 2 (d + 1)) p, S_const]; push_cast; grind
      refine Eq.trans h2 ?_
      omega
  simp only [h1]
  have h3 : S m (fun a => S n fun b => 2 * ((p : Int) * (d + 1))) = 2 * (m * n * (p * (d + 1))) := by
    rw [S_ext (fun a => S_const (2 * ((p : Int) * (d + 1))) n) m, S_const]; grind
  rw [S_sub2, h3, S_mul2 (2 * ((p : Int) * (d + 1))) fun a b => if G a b then 1 else 0]
theorem length_E3 (K : Circ m n) (hn : d + 2 ≤ n) : ((E3 K p d X).length : Int) = p * (d + 1) * (m * (d + 2) + (n - (d + 2)) * (p + 1)) := by
  unfold E3
  simp only [length_flatMap_S, List.length_append, Int.natCast_add, length_map_S]
  rw [S_ext (G := fun _ => ((d + 1 : Nat) : Int) * (m * ((d + 2 : Nat) : Int) + ((n - (d + 2) : Nat) : Int) * ((p + 1 : Nat) : Int))) (fun i => by
    rw [S_const, S_const, S_const]; push_cast; rfl) p, S_const, Int.natCast_sub hn]
  push_cast; grind
theorem length_E4 (K : Circ m n) (G : Nat → Nat → Bool) : ((E4 K p d X G).length : Int) = 2 * crs K G := by
  unfold E4 crs
  simp only [length_flatMap_S]
  rw [← S_mul]
  apply S_ext; intro b
  rw [← S_mul]
  apply S_ext; intro b'
  rw [← S_mul2]
  apply S_ext; intro a
  apply S_ext; intro a'
  split <;> rfl
end BookCrossing.Order
