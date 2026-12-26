import BookCrossing.Cyclic.Geometry
import BookCrossing.Check.Sound
/-! Positive semidefinite forms that are invariant under rotations: sums of products over all rotations of functions on one-page types. -/
namespace BookCrossing.Weighted
open BookCrossing.Cyclic
open BookCrossing BookCrossing.Check

/-! ### Products of two tables -/
/-- two packed tables (fields of `b` bits, values below `2 * o`) with a weight `e` -/
structure It where
  e : Nat
  o : Nat
  X : Nat
  Y : Nat

/-- entry of the packed table `A` for the edges on page `q` -/
def tv (b m A : Nat) (f : Nat → Nat) (q : Nat) : Nat := fld b m A (part f q)
def vT (b m o A : Nat) (f : Nat → Nat) : Int := (tv b m A f 0 : Int) + ((tv b m A f 1 : Int) + (tv b m A f 2 : Int)) - 3 * (o : Int)
def vS (b m A : Nat) (f : Nat → Nat) (p q : Nat) : Int := (tv b m A f p : Int) - (tv b m A f q : Int)
def formT (b m : Nat) (f f' : Nat → Nat) (t : It) : Int := (t.e : Int) * (vT b m t.o t.X f * vT b m t.o t.Y f')
def formS (b m : Nat) (f f' : Nat → Nat) (t : It) : Int :=
  (t.e : Int) * (vS b m t.X f 0 1 * vS b m t.Y f' 0 1) + ((t.e : Int) * (vS b m t.X f 0 2 * vS b m t.Y f' 0 2) + (t.e : Int) * (vS b m t.X f 1 2 * vS b m t.Y f' 1 2))

/-- A function on one-page types: weight, half range, one packed table over the subsets for every gap. Subsets are counted from the gap. -/
structure CFn where
  e : Nat
  o : Nat
  lit : Nat → Nat
def CFn.it (φ : CFn) (r r' : Nat) : It := ⟨φ.e, φ.o, φ.lit r, φ.lit r'⟩

/-- A certificate for `m = k + 4`: common factor `M` of the crossings, threshold `lam`, digits of `c + 1` bits; functions of the first kind (squares of sums over the pages)
and of the second kind (squares of differences between pages), in `rT` and `rS` summed over all rotations, in `kT` and `kS` the same for all gaps. -/
structure CC where
  k : Nat
  c : Nat
  M : Nat
  lam : Nat
  rT : List CFn
  rS : List CFn
  kT : List CFn
  kS : List CFn

namespace CC
variable (C : CC)
def m : Nat := C.k + 4
def b : Nat := C.c + 1
/-- all products for a pair of gaps -/
def its (R K : List CFn) (g h : Nat) : List It := (R.flatMap fun φ => (List.range C.m).map fun r => φ.it ((r + g) % C.m) ((r + h) % C.m)) ++ K.map fun φ => φ.it 0 0
def iT (g h : Nat) : List It := C.its C.rT C.kT g h
def iS (g h : Nat) : List It := C.its C.rS C.kS g h
/-- the form for the distance `d` -/
def P0 (d : Nat) (f f' : Nat → Nat) : Int := lsum (formT C.b C.m f f') (C.iT 0 d) + lsum (formS C.b C.m f f') (C.iS 0 d)
/-- the form on types -/
def P (x y : Ty C.m) : Int := lsum (formT C.b C.m (rel x) (rel y)) (C.iT x.g y.g) + lsum (formS C.b C.m (rel x) (rel y)) (C.iS x.g y.g)
end CC

/-! ### Sums of integers over a range -/
def isum : Nat → (Nat → Int) → Int
  | 0, _ => 0
  | n + 1, F => isum n F + F n
theorem isum_congr {F G : Nat → Int} : ∀ {n : Nat}, (∀ i, i < n → F i = G i) → isum n F = isum n G
  | 0, _ => rfl
  | n + 1, h => by simp only [isum]; rw [isum_congr fun i hi => h i (by omega), h n (by omega)]
theorem isum_append (a : Nat) (F : Nat → Int) : ∀ b, isum (a + b) F = isum a F + isum b fun i => F (a + i)
  | 0 => by simp [isum]
  | b + 1 => by
    show isum (a + b) F + F (a + b) = isum a F + (isum b (fun i => F (a + i)) + F (a + b))
    rw [isum_append a F b]; omega
theorem isum_rot {m g : Nat} (hg : g < m) (G : Nat → Int) : isum m (fun i => G ((i + g) % m)) = isum m G := by
  have h1 := isum_append (m - g) (fun i => G ((i + g) % m)) g
  rw [Nat.sub_add_cancel (Nat.le_of_lt hg)] at h1
  have h2 := isum_append g G (m - g)
  rw [Nat.add_sub_cancel' (Nat.le_of_lt hg)] at h2
  have h3 : isum (m - g) (fun i => G ((i + g) % m)) = isum (m - g) fun i => G (g + i) := by
    apply isum_congr; intro i hi
    rw [Nat.mod_eq_of_lt (by omega), Nat.add_comm i g]
  have h4 : isum g (fun i => G ((m - g + i + g) % m)) = isum g G := by
    apply isum_congr; intro i hi
    have e : m - g + i + g = m + i := by omega
    rw [e, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
  rw [h1, h2, h3, h4]; omega
theorem lsum_range (F : Nat → Int) : ∀ n, lsum F (List.range n) = isum n F
  | 0 => rfl
  | n + 1 => by rw [List.range_succ, lsum_append, lsum_range F n]; simp [lsum, isum]
theorem lsum_flatMap {ι κ : Type} (G : κ → List ι) (F : ι → Int) : ∀ L : List κ, lsum F (L.flatMap G) = lsum (fun a => lsum F (G a)) L
  | [] => rfl
  | a :: L => by rw [List.flatMap_cons, lsum_append, lsum_flatMap G F L]; rfl

/-! ### Rotations -/
theorem rot_index {m g h r : Nat} (hg : g < m) : (r + h) % m = ((r + g) % m + (if g ≤ h then h - g else h + m - g)) % m := by
  rw [Nat.mod_add_mod]
  split
  · congr 1; omega
  · have e : r + g + (h + m - g) = r + h + m := by omega
    rw [e, Nat.add_mod_right]
namespace CC
variable {C : CC}
theorem lsum_its (F : It → Int) (R K : List CFn) (g h : Nat) :
    lsum F (C.its R K g h) = lsum (fun φ => isum C.m fun r => F (φ.it ((r + g) % C.m) ((r + h) % C.m))) R + lsum (fun φ => F (φ.it 0 0)) K := by
  unfold its
  rw [lsum_append, lsum_flatMap, lsum_map]
  congr 1
  apply lsum_ext; intro φ
  rw [lsum_map, lsum_range]
theorem lsum_its_rot (F : It → Int) (R K : List CFn) {g h : Nat} (hg : g < C.m) :
    lsum F (C.its R K g h) = lsum F (C.its R K 0 (if g ≤ h then h - g else h + C.m - g)) := by
  rw [lsum_its, lsum_its]
  congr 1
  apply lsum_ext; intro φ
  have h1 := isum_rot hg fun u => F (φ.it u ((u + (if g ≤ h then h - g else h + C.m - g)) % C.m))
  have h2 : isum C.m (fun r => F (φ.it ((r + g) % C.m) ((r + h) % C.m))) = isum C.m fun r => F (φ.it ((r + g) % C.m) (((r + g) % C.m + (if g ≤ h then h - g else h + C.m - g)) % C.m)) :=
    isum_congr fun r _ => by rw [rot_index (h := h) hg]
  rw [h2, h1]
  exact isum_congr fun r hr => by rw [Nat.add_zero, Nat.mod_eq_of_lt hr]
/-- the form depends only on the distance of the gaps -/
theorem P_eq (x y : Ty C.m) : C.P x y = C.P0 (dist x y) (rel x) (rel y) := by
  unfold P P0 iT iS
  rw [lsum_its_rot _ _ _ x.g.isLt, lsum_its_rot _ _ _ x.g.isLt]; rfl

/-! ### Symmetry and positivity -/
theorem formT_symm (b m : Nat) (f f' : Nat → Nat) (e o A B : Nat) : formT b m f f' ⟨e, o, A, B⟩ = formT b m f' f ⟨e, o, B, A⟩ := by
  simp only [formT, Int.mul_comm (vT b m o A f)]
theorem formS_symm (b m : Nat) (f f' : Nat → Nat) (e o A B : Nat) : formS b m f f' ⟨e, o, A, B⟩ = formS b m f' f ⟨e, o, B, A⟩ := by
  simp only [formS, Int.mul_comm (vS b m A f 0 1), Int.mul_comm (vS b m A f 0 2), Int.mul_comm (vS b m A f 1 2)]
theorem P_symm (x y : Ty C.m) : C.P x y = C.P y x := by
  unfold P iT iS
  rw [lsum_its, lsum_its, lsum_its, lsum_its]
  simp only [CFn.it, formT_symm C.b C.m (rel x) (rel y), formS_symm C.b C.m (rel x) (rel y)]

theorem isum_eq_lsum (F : Nat → Int) (n : Nat) : isum n F = lsum F (List.range n) := (lsum_range F n).symm
theorem dsum_lsum {ι κ : Type} (F : κ → ι → ι → Int) (T : List ι) : ∀ L : List κ, (∀ a, a ∈ L → 0 ≤ dsum (F a) T) → 0 ≤ dsum (fun x y => lsum (fun a => F a x y) L) T
  | [], _ => by simp only [lsum]; rw [dsum_const]; simp
  | a :: L, h => by
    simp only [lsum]
    rw [dsum_add (F a) fun x y => lsum (fun a => F a x y) L]
    exact Int.add_nonneg (h a (by simp)) (dsum_lsum F T L fun b hb => h b (by simp [hb]))
theorem dsum_its (F : (Nat → Nat) → (Nat → Nat) → It → Int) (R K : List CFn) (T : List (Ty C.m))
    (h : ∀ (φ : CFn) (r : Nat → Nat), 0 ≤ dsum (fun x y : Ty C.m => F (rel x) (rel y) (φ.it (r x.g) (r y.g))) T) :
    0 ≤ dsum (fun x y => lsum (F (rel x) (rel y)) (C.its R K x.g y.g)) T := by
  have e : (fun x y : Ty C.m => lsum (F (rel x) (rel y)) (C.its R K x.g y.g)) = fun x y => lsum (fun φ => isum C.m fun r => F (rel x) (rel y) (φ.it ((r + x.g) % C.m) ((r + y.g) % C.m))) R
      + lsum (fun φ => F (rel x) (rel y) (φ.it 0 0)) K := by
    funext x y; exact lsum_its _ _ _ _ _
  rw [e, dsum_add]
  refine Int.add_nonneg (dsum_lsum _ T R fun φ _ => ?_) (dsum_lsum _ T K fun φ _ => h φ fun _ => 0)
  simp only [isum_eq_lsum]
  exact dsum_lsum _ T _ fun r _ => h φ fun g => (r + g) % C.m
theorem dsum_P (T : List (Ty C.m)) : 0 ≤ dsum C.P T := by
  show 0 ≤ dsum (fun x y : Ty C.m => lsum (formT C.b C.m (rel x) (rel y)) (C.its C.rT C.kT x.g y.g) + lsum (formS C.b C.m (rel x) (rel y)) (C.its C.rS C.kS x.g y.g)) T
  rw [dsum_add]
  refine Int.add_nonneg (dsum_its (formT C.b C.m) _ _ T fun φ r => ?_) (dsum_its (formS C.b C.m) _ _ T fun φ r => ?_)
  · exact dsum_sq φ.e (fun x : Ty C.m => vT C.b C.m φ.o (φ.lit (r x.g)) (rel x)) T
  · show 0 ≤ dsum (fun x y : Ty C.m => (φ.e : Int) * (vS C.b C.m (φ.lit (r x.g)) (rel x) 0 1 * vS C.b C.m (φ.lit (r y.g)) (rel y) 0 1) + ((φ.e : Int) * (vS C.b C.m (φ.lit (r x.g)) (rel x) 0 2 * vS C.b C.m (φ.lit (r y.g)) (rel y) 0 2)
      + (φ.e : Int) * (vS C.b C.m (φ.lit (r x.g)) (rel x) 1 2 * vS C.b C.m (φ.lit (r y.g)) (rel y) 1 2))) T
    rw [dsum_add (fun x y : Ty C.m => (φ.e : Int) * (vS C.b C.m (φ.lit (r x.g)) (rel x) 0 1 * vS C.b C.m (φ.lit (r y.g)) (rel y) 0 1)), dsum_add]
    exact Int.add_nonneg (dsum_sq φ.e (fun x : Ty C.m => vS C.b C.m (φ.lit (r x.g)) (rel x) 0 1) T)
      (Int.add_nonneg (dsum_sq φ.e (fun x : Ty C.m => vS C.b C.m (φ.lit (r x.g)) (rel x) 0 2) T) (dsum_sq φ.e (fun x : Ty C.m => vS C.b C.m (φ.lit (r x.g)) (rel x) 1 2) T))

/-- lower bound for the sum over all ordered pairs of a list of types -/
theorem quad_bound (H : ∀ x y : Ty C.m, (C.lam : Int) + C.P x y ≤ C.M * (Ty.co x y : Int)) (T : List (Ty C.m)) :
    (C.lam : Int) * (T.length * T.length) ≤ C.M * dsum (fun x y => (Ty.co x y : Int)) T := by
  have h1 := dsum_mono (L := T) fun x _ y _ => H x y
  rw [dsum_add (fun _ _ => (C.lam : Int)) C.P, dsum_const, dsum_smul] at h1
  have h2 := dsum_P T
  omega
end CC
end BookCrossing.Weighted
