import BookCrossing.Cyclic.Fast
/-!
Lists of types in which all types except for one or two belong to a short list. The bound follows from a quadratic form: every type gets an integer vector,
the inner products of the vectors bound the numbers of crossings from below, and the square of the sum of all vectors is not negative.
-/
namespace BookCrossing.Cyclic
open BookCrossing BookCrossing.Check
open BookCrossing.Num (sumN sumN_congr sumN_comm)

/-! ### Two types in the reversed order -/
def Flip (m : Nat) : Prop := ∀ d, d ≤ m → ∀ i, i < m → ∀ j, j < m → X m d i j = X m (m - d) j i
instance (m : Nat) : Decidable (Flip m) := by unfold Flip; infer_instance
variable {m : Nat}
theorem crel_flip (h : Flip m) {d : Nat} (hd : d ≤ m) (f f' : Nat → Nat) : crel m d f f' = crel m (m - d) f' f := by
  unfold crel
  rw [sumN_comm]
  apply sumN_congr; intro j hj
  apply sumN_congr; intro i hi
  rw [h d hd i hi j hj, show (f i == f' j) = (f' j == f i) from BEq.comm]
/-- the number of crossings in terms of the distance from the first type to the second type; for the same gap the distance is 0 or `m` -/
theorem cr_flip (h : Flip m) (a b : Ent) (ha : a.d < m) (hb : b.d < m) : ∃ e, e ≤ m ∧ (a.d + e) % m = b.d ∧ a.cr m b = crel m e (uncode a.c) (uncode b.c) := by
  unfold Ent.cr crT
  rcases Nat.lt_trichotomy a.d b.d with c | c | c
  · exact ⟨b.d - a.d, by omega, by rw [show a.d + (b.d - a.d) = b.d by omega, Nat.mod_eq_of_lt hb], by rw [ite_eq_left c]⟩
  · rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    rcases Nat.le_total (crel m 0 (uncode a.c) (uncode b.c)) (crel m 0 (uncode b.c) (uncode a.c)) with h3 | h3
    · exact ⟨0, Nat.zero_le _, by rw [Nat.add_zero, Nat.mod_eq_of_lt ha, c], by rw [Nat.min_eq_left h3]⟩
    · exact ⟨m, Nat.le_refl _, by rw [Nat.add_mod_right, Nat.mod_eq_of_lt ha, c], by rw [Nat.min_eq_right h3, crel_rev]⟩
  · refine ⟨m - (a.d - b.d), by omega, ?_, ?_⟩
    · rw [show a.d + (m - (a.d - b.d)) = b.d + m by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hb]
    · rw [ite_eq_right (by omega), ite_eq_left c]; exact crel_flip h (by omega) _ _
/-- the same with a distance of at most `m / 2` from one of the two types to the other one -/
theorem cr_half (h : Flip m) (a b : Ent) (ha : a.d < m) (hb : b.d < m) :
    (∃ e, 2 * e ≤ m ∧ (a.d + e) % m = b.d ∧ a.cr m b = crel m e (uncode a.c) (uncode b.c)) ∨ (∃ e, 2 * e ≤ m ∧ (b.d + e) % m = a.d ∧ a.cr m b = crel m e (uncode b.c) (uncode a.c)) := by
  obtain ⟨e, h1, h2, h3⟩ := cr_flip h a b ha hb
  by_cases c : 2 * e ≤ m
  · exact .inl ⟨e, c, h2, h3⟩
  · refine .inr ⟨m - e, by omega, ?_, by rw [h3]; exact crel_flip h h1 _ _⟩
    rw [← h2, Nat.mod_add_mod, show a.d + e + (m - e) = a.d + m by omega, Nat.add_mod_right, Nat.mod_eq_of_lt ha]

/-! ### Inner products -/
def one (r : Nat) : List Nat := List.replicate r 1
theorem scale_one : ∀ X : List Nat, scale (one X.length) X = X
  | [] => rfl
  | x :: X => by show Nat.mul 1 x :: scale (one X.length) X = x :: X; rw [scale_one X]; exact congrArg (· :: X) (Nat.one_mul x)
theorem sumL_one : ∀ r, sumL (one r) = r
  | 0 => rfl
  | r + 1 => by show 1 + sumL (one r) = r + 1; rw [sumL_one r]; omega
/-- inner product of two vectors that are stored with the shift `o` -/
theorem dot_one {r : Nat} (o : Nat) {X Y : List Nat} (hX : X.length = r) (hY : Y.length = r) :
    dot (one r) (low o X) (low o Y) = (dotN X Y : Int) - o * (sumL X : Int) - o * (sumL Y : Int) + o * o * (r : Int) := by
  have h := dot_low o (one r) X Y (by rw [hX, one, List.length_replicate]) (by rw [hY, one, List.length_replicate])
  have e1 : scale (one r) X = X := by rw [← hX]; exact scale_one X
  have e2 : scale (one r) Y = Y := by rw [← hY]; exact scale_one Y
  rw [e1, e2, sumL_one] at h; exact h

/-! ### The bound -/
theorem dsum_append {ι : Type} (F : ι → ι → Int) (sym : ∀ x y, F x y = F y x) (A B : List ι) : dsum F (A ++ B) = dsum F A + 2 * lsum (fun b => lsum (fun a => F a b) A) B + dsum F B := by
  have h1 : dsum F (A ++ B) = lsum (fun a => lsum (F a) A + lsum (F a) B) A + lsum (fun b => lsum (F b) A + lsum (F b) B) B := by
    unfold dsum
    rw [lsum_append, lsum_ext (fun a => lsum_append (F a) A B) A, lsum_ext (fun b => lsum_append (F b) A B) B]
  have h2 : lsum (fun b => lsum (F b) A) B = lsum (fun b => lsum (fun a => F a b) A) B := lsum_ext (fun b => lsum_ext (fun a => sym b a) A) B
  have h3 : lsum (fun a => lsum (F a) B) A = lsum (fun b => lsum (fun a => F a b) A) B := lsum_comm F B A
  rw [h1, lsum_add, lsum_add, h2, h3]; unfold dsum; omega

/-- `A` is a list of elements with vectors `v` and weights `w`, `U` is a list of further vectors -/
theorem near_sum {ι : Type} (G : List Nat) (A : List ι) (co : ι → ι → Int) (v : ι → List Int) (w g : ι → Int) (U : List (List Int)) (E b t : Int) (hw : ∀ a, a ∈ A → 0 ≤ w a) (ht : t + 1 ≤ A.length)
    (hp : ∀ x, x ∈ A → ∀ y, y ∈ A → 2 * dot G (v x) (v y) + (w x + (w y + 6 * E)) ≤ 2 * E * co x y)
    (hg : ∀ a, a ∈ A → b + dot G (v a) (v a) + 2 * lsum (fun u => dot G u (v a)) U ≤ 6 * E + t * w a + g a) :
    3 * (E * (A.length * A.length)) + b * A.length ≤ 2 * (E * pairs co A) + lsum g A + 9 * (E * A.length) + dsum (dot G) U := by
  let f : ι → ι → Int := fun x y => 2 * dot G (v x) (v y) + (w x + (w y + 6 * E))
  have g1 : pairs f A ≤ pairs (fun x y => 2 * E * co x y) A := pairs_mono' hp
  rw [pairs_smul] at g1
  have g2 := dsum_eq_pairs f (fun x y => by show 2 * dot _ _ _ + _ = 2 * dot _ _ _ + _; rw [dot_symm]; omega) A
  have a1 : dsum (fun x _ => w x) A = A.length * lsum w A := by
    show lsum (fun x => lsum (fun _ => w x) A) A = _
    rw [lsum_ext fun x => lsum_const (w x) A, lsum_smul_right, Int.mul_comm]
  have a2 : dsum (fun _ y => w y) A = A.length * lsum w A := by
    show lsum (fun _ => lsum w A) A = _
    rw [lsum_const, Int.mul_comm]
  have g3 : dsum f A = 2 * dsum (fun x y => dot G (v x) (v y)) A + (2 * (A.length * lsum w A) + 6 * E * (A.length * A.length)) := by
    show dsum (fun x y => 2 * dot G (v x) (v y) + (w x + (w y + 6 * E))) A = _
    rw [dsum_add (fun x y => 2 * dot G (v x) (v y)), dsum_smul, dsum_add (fun x _ => w x), dsum_add (fun _ y => w y) (fun _ _ => 6 * E), dsum_const, a1, a2]; omega
  have g4 : lsum (fun x => f x x) A = 2 * lsum (fun x => dot G (v x) (v x)) A + (2 * lsum w A + 6 * E * A.length) := by
    rw [← lsum_const, ← lsum_smul, ← lsum_smul, ← lsum_add, ← lsum_add]
    apply lsum_ext; intro x
    show 2 * dot G (v x) (v x) + (w x + (w x + 6 * E)) = _
    omega
  -- the square of the sum of all vectors
  have g5 := dsum_dot (U ++ A.map v) G id
  have e5 : dsum (fun x y => dot G (id x) (id y)) (U ++ A.map v) = dsum (dot G) U + 2 * lsum (fun a => lsum (fun u => dot G u (v a)) U) A + dsum (fun x y => dot G (v x) (v y)) A := by
    show dsum (dot G) (U ++ A.map v) = _
    rw [dsum_append (dot G) (dot_symm G), lsum_map, dsum_map]
  rw [e5] at g5
  have g6 := lsum_mono hg
  rw [lsum_add (fun a => b + dot G (v a) (v a)), lsum_add (fun _ => b), lsum_const, lsum_smul, lsum_add (fun a => 6 * E + t * w a) g, lsum_add (fun _ => 6 * E), lsum_const, lsum_smul] at g6
  have g7 : 0 ≤ lsum w A := lsum_nonneg hw
  have g8 := Int.mul_nonneg (show 0 ≤ (A.length : Int) - 1 - t by omega) g7
  have e8 : ((A.length : Int) - 1 - t) * lsum w A = A.length * lsum w A - lsum w A - t * lsum w A := by grind
  rw [e8] at g8
  rw [g3, g4] at g2
  have e1 : 6 * E * ((A.length : Int) * A.length) = 6 * (E * (A.length * A.length)) := by grind
  have e2 : 6 * E * (A.length : Int) = 6 * (E * A.length) := by grind
  have e3 : 2 * E * pairs co A = 2 * (E * pairs co A) := by grind
  rw [e1, e2] at g2; rw [e2] at g6; rw [e3] at g1
  omega

/-! ### Checks -/
/-- an element of the short list that remains after the reduction: index, weight, vector (stored with a shift), sum of its entries, square of its length -/
structure NA where
  i : Nat
  w : Nat
  s : Nat
  n : Nat
  X : List Nat
/-- another type: index of the page function, sum of the entries, square of the length, vector -/
structure NX where
  c : Nat
  s : Nat
  n : Nat
  X : List Nat
/-- the constants of a form: scale, shift, dimension, and lower bounds `b` and upper bounds `K` for the three cases -/
structure NC where
  E : Nat
  o : Nat
  r : Nat
  b1 : Nat
  K1 : Nat
  b2 : Nat
  K2 : Nat
  b3 : Nat
  K3 : Nat
noncomputable def okVec (C : NC) (X : List Nat) (s n : Nat) : Bool :=
  and (Nat.beq X.length C.r) (and (Nat.beq (sumL X) s) (Nat.beq (Nat.add n (Nat.mul 2 (Nat.mul C.o s))) (Nat.add (dotN X X) (Nat.mul (Nat.mul C.o C.o) C.r))))
theorem okVec_sound {C : NC} {X : List Nat} {s n : Nat} (h : okVec C X s n = true) : X.length = C.r ∧ sumL X = s ∧ dot (one C.r) (low C.o X) (low C.o X) = n := by
  unfold okVec at h
  rw [Bool.and_eq_true, Bool.and_eq_true] at h
  obtain ⟨h1, h2, h3⟩ := h
  have h1 := Nat.eq_of_beq_eq_true h1
  have h2 := Nat.eq_of_beq_eq_true h2
  have h3 : n + 2 * (C.o * s) = dotN X X + C.o * C.o * C.r := Nat.eq_of_beq_eq_true h3
  refine ⟨h1, h2, ?_⟩
  rw [dot_one C.o h1 h1, h2]
  have h4 : ((n + 2 * (C.o * s) : Nat) : Int) = ((dotN X X + C.o * C.o * C.r : Nat) : Int) := congrArg Nat.cast h3
  simp only [Int.natCast_add, Int.natCast_mul] at h4
  omega
theorem dot_vec {C : NC} {X Y : List Nat} {s n s' n' : Nat} (h : okVec C X s n = true) (h' : okVec C Y s' n' = true) :
    dot (one C.r) (low C.o X) (low C.o Y) = (dotN X Y : Int) - C.o * (s : Int) - C.o * (s' : Int) + C.o * C.o * (C.r : Int) := by
  obtain ⟨h1, h2, -⟩ := okVec_sound h
  obtain ⟨h3, h4, -⟩ := okVec_sound h'
  rw [dot_one C.o h1 h3, h2, h4]

/-- pairs from the short list; `D` is a lower bound for the number of crossings -/
noncomputable def pairA (C : NC) (D : Nat → Nat → Nat) (a b : NA) : Bool :=
  Nat.ble (Nat.add (Nat.mul 2 (Nat.add (dotN a.X b.X) (Nat.mul (Nat.mul C.o C.o) C.r))) (Nat.add a.w (Nat.add b.w (Nat.mul 6 C.E)))) (Nat.add (Nat.mul (Nat.mul 2 C.E) (D a.i b.i)) (Nat.mul 2 (Nat.add (Nat.mul C.o a.s) (Nat.mul C.o b.s))))
/-- an element of the short list and a type of the first kind with `k` crossings; `z` is the inner product of the stored vectors -/
def testX (C : NC) (a : NA) (s z k : Nat) : Bool :=
  and (Nat.ble (Nat.add (Nat.add (Nat.add C.b1 a.n) (Nat.mul 2 (Nat.mul (Nat.mul C.o C.o) C.r))) (Nat.mul 2 z))
      (Nat.add (Nat.add (Nat.mul 2 a.w) (Nat.mul 2 (Nat.mul C.o a.s))) (Nat.add (Nat.mul (Nat.mul 2 C.E) k) (Nat.mul 2 (Nat.mul C.o s)))))
    (Nat.ble (Nat.add (Nat.add (Nat.add C.b2 (Nat.mul 6 C.E)) (Nat.add a.n (Nat.mul 4 (Nat.mul (Nat.mul C.o C.o) C.r)))) (Nat.mul 4 z))
      (Nat.add (Nat.add a.w (Nat.mul 4 (Nat.mul C.o a.s))) (Nat.add (Nat.mul (Nat.mul 4 C.E) k) (Nat.mul 4 (Nat.mul C.o s)))))
/-- the same for a type of the second kind -/
def testY (C : NC) (a : NA) (s z k : Nat) : Bool :=
  Nat.ble (Nat.add (Nat.add (Nat.add C.b3 a.n) (Nat.mul 2 (Nat.mul (Nat.mul C.o C.o) C.r))) (Nat.mul 2 z))
      (Nat.add (Nat.add (Nat.mul 2 a.w) (Nat.mul 2 (Nat.mul C.o a.s))) (Nat.add (Nat.mul (Nat.mul 2 C.E) k) (Nat.mul 2 (Nat.mul C.o s))))
/-- two types of the first kind -/
def testXX (C : NC) (x y : NX) (z k : Nat) : Bool :=
  or (Nat.ble (Nat.add (Nat.add x.n y.n) (Nat.mul 2 (Nat.add z (Nat.mul (Nat.mul C.o C.o) C.r)))) (Nat.add C.K2 (Nat.mul 2 (Nat.add (Nat.mul C.o x.s) (Nat.mul C.o y.s)))))
    (Nat.ble (Nat.add (Nat.add x.n y.n) (Nat.mul 2 (Nat.add z (Nat.mul (Nat.mul C.o C.o) C.r)))) (Nat.add (Nat.add C.K2 (Nat.mul 2 (Nat.add (Nat.mul C.o x.s) (Nat.mul C.o y.s)))) (Nat.mul (Nat.mul 2 C.E) k)))
/-- a test for all elements of a list -/
noncomputable def allL {ι : Type} (p : ι → Bool) (L : List ι) : Bool := List.rec (motive := fun _ => Bool) true (fun a _ ih => and (p a) ih) L
theorem allL_sound {ι : Type} {p : ι → Bool} : ∀ {L : List ι}, allL p L = true → ∀ a, a ∈ L → p a = true
  | [], _, _, h => by simp at h
  | b :: L, h, a, ha => by
    have h' : (p b && allL p L) = true := h
    rw [Bool.and_eq_true] at h'
    rcases List.mem_cons.mp ha with e | e
    · rw [e]; exact h'.1
    · exact allL_sound h'.2 a e
variable (m)
/-- all types of a list (given for every distance) against the type `f` at the distance `d`; the test gets the type, its inner product and its number of crossings -/
noncomputable def rowT (t : NX → Nat → Nat → Bool) (X : List Nat) (L : List (List NX)) (d f : Nat) (es : List Nat) : Bool :=
  allL (fun e => allL (fun x => t x (dotN X x.X) (crF m e (uncode f) (uncode x.c))) (L.getD (Nat.mod (Nat.add d e) m) [])) es
/-- all types of a list against all elements of the short list -/
noncomputable def checkA (t : NA → NX → Nat → Nat → Bool) (V : List NA) (F : List (Ent × Nat)) (L : List (List NX)) : Bool :=
  allL (fun a => allL (fun f => or (not (Nat.beq f.2 a.i)) (rowT m (t a) a.X L f.1.d f.1.c (List.range (Nat.succ m)))) F) V
/-- all pairs of types of a list, the first one from a part of the list for the distance `d` -/
noncomputable def checkXX (C : NC) (L : List (List NX)) (d : Nat) (M : List NX) : Bool :=
  allL (fun x => rowT m (testXX C x) x.X L d x.c (List.range (Nat.succ (Nat.div m 2)))) M
/-- the entries of a list of types: correct sums and lengths, lengths at most `K` -/
noncomputable def okList (C : NC) (K : Nat) (L : List (List NX)) : Bool := allL (fun M => allL (fun x => and (okVec C x.X x.s x.n) (Nat.ble x.n K)) M) L
variable {m}
theorem mem_getD {α : Type} {L : List (List α)} {d : Nat} {x : α} (h : x ∈ L.getD d []) : L.getD d [] ∈ L := by
  rw [List.getD_eq_getElem?_getD] at h ⊢
  cases h1 : L[d]? with
  | none => rw [h1] at h; simp at h
  | some M => exact List.mem_of_getElem? h1
theorem okList_sound {C : NC} {K : Nat} {L : List (List NX)} (h : okList C K L = true) {d : Nat} {x : NX} (hx : x ∈ L.getD d []) : okVec C x.X x.s x.n = true ∧ x.n ≤ K := by
  have h1 := allL_sound (allL_sound h _ (mem_getD hx)) x hx
  rw [Bool.and_eq_true] at h1
  exact ⟨h1.1, Nat.le_of_ble_eq_true h1.2⟩
theorem rowT_sound (hm : m * m < 128) {t : NX → Nat → Nat → Bool} {X : List Nat} {L : List (List NX)} {d f : Nat} {es : List Nat} (h : rowT m t X L d f es = true) {e d' : Nat} (he : e ∈ es) (h1 : (d + e) % m = d') {x : NX} (hx : x ∈ L.getD d' []) :
    t x (dotN X x.X) (crel m e (uncode f) (uncode x.c)) = true := by
  have h2 : allL (fun x : NX => t x (dotN X x.X) (crF m e (uncode f) (uncode x.c))) (L.getD ((d + e) % m) []) = true := allL_sound h e he
  rw [h1] at h2
  have h3 := allL_sound h2 x hx
  rw [crF_eq hm e _ _ fun i _ => uncode_lt f i] at h3; exact h3
theorem checkA_sound (hm : m * m < 128) (hF : Flip m) {t : NA → NX → Nat → Nat → Bool} {V : List NA} {F : List (Ent × Nat)} {L : List (List NX)}
    (h : checkA m t V F L = true) {a : NA} (ha : a ∈ V) {f : Ent × Nat} (hf : f ∈ F) (e : f.2 = a.i) (h1 : f.1.d < m) {d : Nat} (hd : d < m) {x : NX} (hx : x ∈ L.getD d []) :
    t a x (dotN a.X x.X) (f.1.cr m ⟨d, x.c, []⟩) = true := by
  have h2 := allL_sound (allL_sound h a ha) f hf
  rw [e, Nat.beq_refl] at h2
  have h2 : rowT m (t a) a.X L f.1.d f.1.c (List.range (Nat.succ m)) = true := h2
  obtain ⟨i, h3, h4, h5⟩ := cr_flip hF f.1 ⟨d, x.c, []⟩ h1 hd
  rw [h5]; exact rowT_sound hm h2 (List.mem_range.mpr (by omega)) h4 hx

/-- a type of the first kind and an element of the short list -/
theorem testX_sound {C : NC} {a : NA} {X : List Nat} {s n k : Nat} (ha : okVec C a.X a.s a.n = true) (hx : okVec C X s n = true) (h : testX C a s (dotN a.X X) k = true) :
    (C.b1 : Int) + dot (one C.r) (low C.o a.X) (low C.o a.X) + 2 * dot (one C.r) (low C.o X) (low C.o a.X) ≤ 2 * a.w + 2 * C.E * k ∧
    (C.b2 : Int) + 6 * C.E + dot (one C.r) (low C.o a.X) (low C.o a.X) + 4 * dot (one C.r) (low C.o X) (low C.o a.X) ≤ a.w + 4 * C.E * k := by
  unfold testX at h
  rw [Bool.and_eq_true] at h
  have h1 : C.b1 + a.n + 2 * (C.o * C.o * C.r) + 2 * dotN a.X X ≤ 2 * a.w + 2 * (C.o * a.s) + (2 * C.E * k + 2 * (C.o * s)) := Nat.le_of_ble_eq_true h.1
  have h2 : C.b2 + 6 * C.E + (a.n + 4 * (C.o * C.o * C.r)) + 4 * dotN a.X X ≤ a.w + 4 * (C.o * a.s) + (4 * C.E * k + 4 * (C.o * s)) := Nat.le_of_ble_eq_true h.2
  rw [dot_symm (one C.r) (low C.o X), dot_vec ha hx, (okVec_sound ha).2.2]
  have h1 := Int.ofNat_le.mpr h1
  have h2 := Int.ofNat_le.mpr h2
  simp only [Int.natCast_add, Int.natCast_mul, Int.cast_ofNat_Int] at h1 h2
  constructor <;> omega
theorem testY_sound {C : NC} {a : NA} {X : List Nat} {s n k : Nat} (ha : okVec C a.X a.s a.n = true) (hx : okVec C X s n = true) (h : testY C a s (dotN a.X X) k = true) :
    (C.b3 : Int) + dot (one C.r) (low C.o a.X) (low C.o a.X) + 2 * dot (one C.r) (low C.o X) (low C.o a.X) ≤ 2 * a.w + 2 * C.E * k := by
  unfold testY at h
  have h1 : C.b3 + a.n + 2 * (C.o * C.o * C.r) + 2 * dotN a.X X ≤ 2 * a.w + 2 * (C.o * a.s) + (2 * C.E * k + 2 * (C.o * s)) := Nat.le_of_ble_eq_true h
  rw [dot_symm (one C.r) (low C.o X), dot_vec ha hx, (okVec_sound ha).2.2]
  have h1 := Int.ofNat_le.mpr h1
  simp only [Int.natCast_add, Int.natCast_mul, Int.cast_ofNat_Int] at h1
  omega
/-- two elements of the short list -/
theorem pairA_sound {C : NC} {D : Nat → Nat → Nat} (sym : ∀ i j, D i j = D j i) {V : List NA} (hV : ∀ a, a ∈ V → okVec C a.X a.s a.n = true) (h : allP (pairA C D) V = true) {a b : NA} (ha : a ∈ V) (hb : b ∈ V) :
    2 * dot (one C.r) (low C.o a.X) (low C.o b.X) + ((a.w : Int) + (b.w + 6 * C.E)) ≤ 2 * C.E * (D a.i b.i : Int) := by
  refine allP_sound' (pairA C D) (fun a b => a ∈ V → b ∈ V → 2 * dot (one C.r) (low C.o a.X) (low C.o b.X) + ((a.w : Int) + (b.w + 6 * C.E)) ≤ 2 * C.E * (D a.i b.i : Int)) (fun a b h ha hb => ?_) (fun a b h ha hb => ?_) V h a ha b hb ha hb
  · have h1 : 2 * (dotN a.X b.X + C.o * C.o * C.r) + (a.w + (b.w + 6 * C.E)) ≤ 2 * C.E * D a.i b.i + 2 * (C.o * a.s + C.o * b.s) := Nat.le_of_ble_eq_true h
    rw [dot_vec (hV a ha) (hV b hb)]
    have h1 := Int.ofNat_le.mpr h1
    simp only [Int.natCast_add, Int.natCast_mul, Int.cast_ofNat_Int] at h1
    omega
  · have h1 := h hb ha
    rw [dot_symm, sym]; omega
/-- two types of the first kind -/
theorem checkXX_sound (hm : m * m < 128) (hF : Flip m) {C : NC} {K : Nat} {L : List (List NX)} (hL : okList C K L = true) (h : ∀ d, d < m → ∀ x, x ∈ L.getD d [] → rowT m (testXX C x) x.X L d x.c (List.range (Nat.succ (Nat.div m 2))) = true)
    {d d' : Nat} (hd : d < m) (hd' : d' < m) {x y : NX} (hx : x ∈ L.getD d []) (hy : y ∈ L.getD d' []) :
    dot (one C.r) (low C.o x.X) (low C.o x.X) + dot (one C.r) (low C.o y.X) (low C.o y.X) + 2 * dot (one C.r) (low C.o x.X) (low C.o y.X) ≤ C.K2 + 2 * C.E * ((⟨d, x.c, []⟩ : Ent).cr m ⟨d', y.c, []⟩ : Int) := by
  -- one order
  have key : ∀ (d d' e : Nat) (x y : NX), d < m → x ∈ L.getD d [] → y ∈ L.getD d' [] → 2 * e ≤ m → (d + e) % m = d' →
      dot (one C.r) (low C.o x.X) (low C.o x.X) + dot (one C.r) (low C.o y.X) (low C.o y.X) + 2 * dot (one C.r) (low C.o x.X) (low C.o y.X) ≤ C.K2 + 2 * C.E * (crel m e (uncode x.c) (uncode y.c) : Int) := by
    intro d d' e x y hd hx hy he e'
    have h3 := rowT_sound hm (h d hd x hx) (List.mem_range.mpr (show e < m / 2 + 1 by omega)) e' hy
    obtain ⟨o2, o3⟩ := okList_sound hL hx
    obtain ⟨p2, p3⟩ := okList_sound hL hy
    unfold testXX at h3
    rw [Bool.or_eq_true] at h3
    have h4 : x.n + y.n + 2 * (dotN x.X y.X + C.o * C.o * C.r) ≤ C.K2 + 2 * (C.o * x.s + C.o * y.s) + 2 * C.E * crel m e (uncode x.c) (uncode y.c) := by
      rcases h3 with h3 | h3
      · have h4 : x.n + y.n + 2 * (dotN x.X y.X + C.o * C.o * C.r) ≤ C.K2 + 2 * (C.o * x.s + C.o * y.s) := Nat.le_of_ble_eq_true h3
        exact Nat.le_trans h4 (Nat.le_add_right _ _)
      · exact Nat.le_of_ble_eq_true h3
    rw [dot_vec o2 p2, (okVec_sound o2).2.2, (okVec_sound p2).2.2]
    have h4 := Int.ofNat_le.mpr h4
    simp only [Int.natCast_add, Int.natCast_mul, Int.cast_ofNat_Int] at h4
    omega
  rcases cr_half hF ⟨d, x.c, []⟩ ⟨d', y.c, []⟩ hd hd' with ⟨e, h1, h2, h3⟩ | ⟨e, h1, h2, h3⟩
  · rw [h3]; exact key d d' e x y hd hx hy h1 h2
  · rw [h3]
    have := key d' d e y x hd' hy hx h1 h2
    rw [dot_symm (one C.r) (low C.o x.X) (low C.o y.X)]
    show _ ≤ (C.K2 : Int) + 2 * C.E * (crel m e (uncode y.c) (uncode x.c) : Int)
    omega
end BookCrossing.Cyclic
