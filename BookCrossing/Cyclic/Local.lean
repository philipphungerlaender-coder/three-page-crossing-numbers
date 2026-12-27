import BookCrossing.Cyclic.Words
/-! Lists of types that are given relative to a fixed type. -/
namespace BookCrossing.Cyclic
open BookCrossing BookCrossing.Check

/-- a type, given by the distance of its gap from a fixed gap and the index of its page function, with the values of some functions -/
structure Ent where
  d : Nat
  c : Nat
  v : List Int

/-- `∑ g * a * b` -/
def dot : List Nat → List Int → List Int → Int
  | [], _, _ => 0
  | g :: G, a, b => (g : Int) * (a.headD 0 * b.headD 0) + dot G a.tail b.tail
theorem dot_symm : ∀ (G : List Nat) (a b : List Int), dot G a b = dot G b a
  | [], _, _ => rfl
  | g :: G, a, b => by simp only [dot]; rw [Int.mul_comm (a.headD 0), dot_symm G]
theorem dsum_dot {ι : Type} (T : List ι) : ∀ (G : List Nat) (r : ι → List Int), 0 ≤ dsum (fun x y => dot G (r x) (r y)) T
  | [], _ => by simp only [dot]; rw [dsum_const]; simp
  | g :: G, r => by
    simp only [dot]
    rw [dsum_add (fun x y => (g : Int) * ((r x).headD 0 * (r y).headD 0)) fun x y => dot G (r x).tail (r y).tail]
    exact Int.add_nonneg (dsum_sq g (fun x => (r x).headD 0) T) (dsum_dot T G fun x => (r x).tail)

/-- crossings of two types given by distances and page functions -/
def crT (m d : Nat) (f : Nat → Nat) (d' : Nat) (f' : Nat → Nat) : Nat :=
  if d < d' then crel m (d' - d) f f' else if d' < d then crel m (d - d') f' f else min (crel m 0 f f') (crel m 0 f' f)
def Ent.cr (m : Nat) (a b : Ent) : Nat := crT m a.d (uncode a.c) b.d (uncode b.c)

theorem crT_symm (m d d' : Nat) (f f' : Nat → Nat) : crT m d f d' f' = crT m d' f' d f := by
  unfold crT
  rcases Nat.lt_trichotomy d d' with h | h | h
  · rw [ite_eq_left h, ite_eq_right (by omega), ite_eq_left h]
  · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), Nat.min_comm]
  · rw [ite_eq_right (by omega), ite_eq_left h, ite_eq_left h]
/-- a test for all unordered pairs of a list, including pairs of equal elements -/
noncomputable def allP {ι : Type} (p : ι → ι → Bool) (L : List ι) : Bool :=
  List.rec (motive := fun _ => Bool) true (fun a L ih => and (p a a) (and (List.rec (motive := fun _ => Bool) true (fun b _ ih' => and (p a b) ih') L) ih)) L
theorem allP_sound {ι : Type} (p : ι → ι → Bool) (sym : ∀ a b, p a b = true → p b a = true) : ∀ L : List ι, allP p L = true → ∀ a, a ∈ L → ∀ b, b ∈ L → p a b = true
  | [], _, _, ha, _, _ => by simp at ha
  | c :: L, h, a, ha, b, hb => by
    have row : ∀ M : List ι, (List.rec (motive := fun _ => Bool) true (fun b _ ih' => and (p c b) ih') M : Bool) = true → ∀ b, b ∈ M → p c b = true := by
      intro M
      induction M with
      | nil => intro _ b hb; simp at hb
      | cons x M ih =>
        intro h b hb
        have h' : (p c x && (List.rec (motive := fun _ => Bool) true (fun b _ ih' => and (p c b) ih') M : Bool)) = true := h
        rw [Bool.and_eq_true] at h'
        rcases List.mem_cons.mp hb with e | e
        · rw [e]; exact h'.1
        · exact ih h'.2 b e
    have h' : (p c c && ((List.rec (motive := fun _ => Bool) true (fun b _ ih' => and (p c b) ih') L : Bool) && allP p L)) = true := h
    rw [Bool.and_eq_true, Bool.and_eq_true] at h'
    rcases List.mem_cons.mp ha with e | e <;> rcases List.mem_cons.mp hb with e' | e'
    · rw [e, e']; exact h'.1
    · rw [e]; exact row L h'.2.1 b e'
    · rw [e']; exact sym _ _ (row L h'.2.1 a e)
    · exact allP_sound p sym L h'.2.2 a e b e'
theorem pairs_mono' {ι : Type} {F G : ι → ι → Int} : ∀ {L : List ι}, (∀ a, a ∈ L → ∀ b, b ∈ L → F a b ≤ G a b) → pairs F L ≤ pairs G L
  | [], _ => Int.le_refl _
  | a :: L, h => by
    simp only [pairs]
    exact Int.add_le_add (lsum_mono fun b hb => h a (by simp) b (by simp [hb])) (pairs_mono' fun x hx y hy => h x (by simp [hx]) y (by simp [hy]))
theorem pairs_smul {ι : Type} (c : Int) (F : ι → ι → Int) : ∀ L : List ι, pairs (fun a b => c * F a b) L = c * pairs F L
  | [] => by simp [pairs]
  | a :: L => by simp only [pairs]; rw [lsum_smul, pairs_smul c F L, Int.mul_add]
/-! ### Types relative to a fixed type -/
variable {m : Nat}
theorem crT_act (w : List Bool) (d d' : Nat) {f f' : Nat → Nat} (hf : ∀ i, i < m → f i < 3) (hf' : ∀ i, i < m → f' i < 3) :
    crT m d (fun i => act w (f i)) d' (fun i => act w (f' i)) = crT m d f d' f' := by
  unfold crT; rw [crel_act w _ hf hf', crel_act w _ hf' hf, crel_act w _ hf hf', crel_act w _ hf' hf]
theorem crT_congr (d d' : Nat) {f g f' g' : Nat → Nat} (h : ∀ i, i < m → f i = g i) (h' : ∀ i, i < m → f' i = g' i) : crT m d f d' f' = crT m d g d' g' := by
  unfold crT; rw [crel_congr _ h h', crel_congr _ h' h, crel_congr _ h h', crel_congr _ h' h]
/-- distances from a third type determine the number of crossings -/
theorem co_crT (hG : Geo m) (x y z : Ty m) : Ty.co y z = crT m (dist x y) (rel y) (dist x z) (rel z) := by
  have hx := x.g.isLt; have hy := y.g.isLt; have hz := z.g.isLt
  have key : dist y z = if dist x y ≤ dist x z then dist x z - dist x y else dist x z + m - dist x y := by unfold dist; (repeat' split) <;> omega
  have key' : dist z y = if dist x z ≤ dist x y then dist x y - dist x z else dist x y + m - dist x z := by unfold dist; (repeat' split) <;> omega
  have l1 := dist_lt x y; have l2 := dist_lt x z
  unfold crT
  rcases Nat.lt_trichotomy (dist x y) (dist x z) with h | h | h
  · rw [ite_eq_left h]
    rw [ite_eq_left (Nat.le_of_lt h)] at key
    rw [co_rel hG y z (by omega), key]
  · rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    rw [ite_eq_left (Nat.le_of_eq h)] at key
    exact co_rel0 hG y z (by omega)
  · rw [ite_eq_right (by omega), ite_eq_left h]
    rw [ite_eq_left (Nat.le_of_lt h)] at key'
    rw [Ty.co_symm, co_rel hG z y (by omega), key']
theorem co_ent (hG : Geo m) (w : List Bool) (x y z : Ty m) (a b : Ent) (h1 : a.d = dist x y) (h2 : a.c = code m fun i => act w (rel y i)) (h3 : b.d = dist x z) (h4 : b.c = code m fun i => act w (rel z i)) :
    Ty.co y z = a.cr m b := by
  unfold Ent.cr
  rw [h1, h2, h3, h4, crT_congr _ _ (uncode_code fun i hi => act_lt w (rel_lt y i hi)) (uncode_code fun i hi => act_lt w (rel_lt z i hi)), crT_act w _ _ (rel_lt y) (rel_lt z)]
  exact co_crT hG x y z

end BookCrossing.Cyclic
