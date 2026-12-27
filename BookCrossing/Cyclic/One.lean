import BookCrossing.Cyclic.Near
/-!
Lists of types in which all types except for one belong to a short list. This is similar to `Near.lean`, but the average number of crossings is `7 / 3` instead of 3, there are no weights,
and small errors in the inequalities are allowed.
-/
namespace BookCrossing.Cyclic
open BookCrossing BookCrossing.Check

/-- `A` is a list of elements with vectors `v`, and `u` is the vector of a further element that has the costs `cx`; `D` and `B` are the errors -/
theorem one_sum {ι : Type} (G : List Nat) (A : List ι) (co : ι → ι → Int) (v : ι → List Int) (u : List Int) (cx : ι → Int) (K D B : Int)
    (hp : ∀ x, x ∈ A → ∀ y, y ∈ A → dot G (v x) (v y) + (7 * K - D) ≤ 3 * K * co x y) (hg : ∀ a, a ∈ A → dot G (v a) (v a) + 2 * dot G u (v a) ≤ 6 * K * cx a + B) :
    (7 * K - D) * ((A.length : Int) * A.length - A.length) ≤ 6 * K * (pairs co A + lsum cx A) + B * A.length + dot G u u := by
  let f : ι → ι → Int := fun x y => dot G (v x) (v y) + (7 * K - D)
  have g1 : pairs f A ≤ pairs (fun x y => 3 * K * co x y) A := pairs_mono' hp
  rw [pairs_smul] at g1
  have g2 := dsum_eq_pairs f (fun x y => by show dot _ _ _ + _ = dot _ _ _ + _; rw [dot_symm]) A
  have g3 : dsum f A = dsum (fun x y => dot G (v x) (v y)) A + (7 * K - D) * (A.length * A.length) := by
    show dsum (fun x y => dot G (v x) (v y) + (7 * K - D)) A = _
    rw [dsum_add (fun x y => dot G (v x) (v y)), dsum_const]
  have g4 : lsum (fun x => f x x) A = lsum (fun x => dot G (v x) (v x)) A + (7 * K - D) * A.length := by
    show lsum (fun x => dot G (v x) (v x) + (7 * K - D)) A = _
    rw [lsum_add (fun x => dot G (v x) (v x)), lsum_const]
  -- the square of the sum of all vectors
  have g5 := dsum_dot ([u] ++ A.map v) G id
  have e5 : dsum (fun x y => dot G (id x) (id y)) ([u] ++ A.map v) = dot G u u + 2 * lsum (fun a => dot G u (v a)) A + dsum (fun x y => dot G (v x) (v y)) A := by
    show dsum (dot G) ([u] ++ A.map v) = _
    rw [dsum_append (dot G) (dot_symm G), lsum_map, dsum_map]
    have e1 : dsum (dot G) [u] = dot G u u := by simp [dsum, lsum]
    have e2 : lsum (fun a => lsum (fun w => dot G w (v a)) [u]) A = lsum (fun a => dot G u (v a)) A := lsum_ext (fun a => by simp [lsum]) A
    rw [e1, e2]
  rw [e5] at g5
  have g6 := lsum_mono hg
  rw [lsum_add (fun a => dot G (v a) (v a)), lsum_smul, lsum_add (fun a => 6 * K * cx a), lsum_smul, lsum_const] at g6
  rw [g3, g4] at g2
  have e6 : (7 * K - D) * ((A.length : Int) * A.length - A.length) = (7 * K - D) * (A.length * A.length) - (7 * K - D) * A.length := Int.mul_sub _ _ _
  have e7 : 6 * K * (pairs co A + lsum cx A) = 2 * (3 * K * pairs co A) + 6 * K * lsum cx A := by grind
  rw [e6, e7]
  omega

/-! ### Checks -/
/-- two elements of the short list; `z` is the inner product of the stored vectors, `k` the number of crossings, and `C.b1` the error -/
def testA (C : NC) (x y : NX) (z k : Nat) : Bool :=
  Nat.ble (Nat.add (Nat.add z (Nat.mul (Nat.mul C.o C.o) C.r)) (Nat.mul 7 C.E)) (Nat.add (Nat.add (Nat.mul (Nat.mul 3 C.E) k) C.b1) (Nat.add (Nat.mul C.o x.s) (Nat.mul C.o y.s)))
/-- an element of the short list and another type; `C.b2` is the error -/
def testU (C : NC) (x y : NX) (z k : Nat) : Bool :=
  Nat.ble (Nat.add x.n (Nat.mul 2 (Nat.add z (Nat.mul (Nat.mul C.o C.o) C.r)))) (Nat.add (Nat.add (Nat.mul (Nat.mul 6 C.E) k) C.b2) (Nat.mul 2 (Nat.add (Nat.mul C.o x.s) (Nat.mul C.o y.s))))
variable {m : Nat}
/-- all types of the list `L` at the distance `d` and all types of the list `L'` at the distances `d + e` with `e < n` -/
noncomputable def checkL (m n : Nat) (t : NX → NX → Nat → Nat → Bool) (L L' : List (List NX)) (d : Nat) : Bool := allL (fun x => rowT m (t x) x.X L' d x.c (List.range n)) (L.getD d [])
theorem checkL_sound (hm : m * m < 128) (hF : Flip m) {t : NX → NX → Nat → Nat → Bool} {L L' : List (List NX)} (h : ∀ d, d < m → checkL m (m + 1) t L L' d = true)
    {d d' : Nat} (hd : d < m) (hd' : d' < m) {x y : NX} (hx : x ∈ L.getD d []) (hy : y ∈ L'.getD d' []) : t x y (dotN x.X y.X) ((⟨d, x.c, []⟩ : Ent).cr m ⟨d', y.c, []⟩) = true := by
  obtain ⟨i, h3, h4, h5⟩ := cr_flip hF ⟨d, x.c, []⟩ ⟨d', y.c, []⟩ hd hd'
  rw [h5]; exact rowT_sound hm (allL_sound (h d hd) x hx) (List.mem_range.mpr (by omega)) h4 hy
/-- for pairs of types of one list it suffices to test one of the two orders -/
theorem checkL_half (hm : m * m < 128) (hF : Flip m) {t : NX → NX → Nat → Nat → Bool} {L : List (List NX)} {n : Nat} (hn : m < 2 * n) (h : ∀ d, d < m → checkL m n t L L d = true)
    {d d' : Nat} (hd : d < m) (hd' : d' < m) {x y : NX} (hx : x ∈ L.getD d []) (hy : y ∈ L.getD d' []) :
    t x y (dotN x.X y.X) ((⟨d, x.c, []⟩ : Ent).cr m ⟨d', y.c, []⟩) = true ∨ t y x (dotN y.X x.X) ((⟨d, x.c, []⟩ : Ent).cr m ⟨d', y.c, []⟩) = true := by
  rcases cr_half hF ⟨d, x.c, []⟩ ⟨d', y.c, []⟩ hd hd' with ⟨e, h1, h2, h3⟩ | ⟨e, h1, h2, h3⟩
  · left; rw [h3]; exact rowT_sound hm (allL_sound (h d hd) x hx) (List.mem_range.mpr (by omega)) h2 hy
  · right; rw [h3]; exact rowT_sound hm (allL_sound (h d' hd') y hy) (List.mem_range.mpr (by omega)) h2 hx
theorem testA_sound {C : NC} {x y : NX} {k : Nat} (hx : okVec C x.X x.s x.n = true) (hy : okVec C y.X y.s y.n = true) (h : testA C x y (dotN x.X y.X) k = true) :
    dot (one C.r) (low C.o x.X) (low C.o y.X) + (7 * (C.E : Int) - C.b1) ≤ 3 * C.E * k := by
  have h1 : dotN x.X y.X + C.o * C.o * C.r + 7 * C.E ≤ 3 * C.E * k + C.b1 + (C.o * x.s + C.o * y.s) := Nat.le_of_ble_eq_true h
  rw [dot_vec hx hy]
  have h1 := Int.ofNat_le.mpr h1
  simp only [Int.natCast_add, Int.natCast_mul, Int.cast_ofNat_Int] at h1
  omega
theorem testU_sound {C : NC} {x y : NX} {k : Nat} (hx : okVec C x.X x.s x.n = true) (hy : okVec C y.X y.s y.n = true) (h : testU C x y (dotN x.X y.X) k = true) :
    dot (one C.r) (low C.o x.X) (low C.o x.X) + 2 * dot (one C.r) (low C.o y.X) (low C.o x.X) ≤ 6 * C.E * k + C.b2 := by
  have h1 : x.n + 2 * (dotN x.X y.X + C.o * C.o * C.r) ≤ 6 * C.E * k + C.b2 + 2 * (C.o * x.s + C.o * y.s) := Nat.le_of_ble_eq_true h
  rw [dot_symm (one C.r) (low C.o y.X), dot_vec hx hy, (okVec_sound hx).2.2]
  have h1 := Int.ofNat_le.mpr h1
  simp only [Int.natCast_add, Int.natCast_mul, Int.cast_ofNat_Int] at h1
  omega
end BookCrossing.Cyclic
