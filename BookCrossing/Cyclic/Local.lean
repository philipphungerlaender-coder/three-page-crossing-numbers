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

/-! ### Slack in the rows of a type -/
namespace CC
variable (C : CC)
/-- slack for page functions at the distance `d`; at the distance `m` the two vertices are in the same gap in the reversed order -/
def sl (d : Nat) (f f' : Nat → Nat) : Int := C.M * (crel C.m d f f' : Int) - C.lam - C.P0 d f f'
/-- all types at the distance `d` have slack at least `S` or are in the list -/
noncomputable def near (S a : Nat) (F : List Ent) (d : Nat) : Bool :=
  allC C.b (fun c x => or (Nat.ble (Nat.add (Nat.pow 2 C.c) S) x) (F.any fun e => and (Nat.beq e.c c) (Nat.beq e.d (Nat.mod d C.m)))) C.m 0 (C.row d (uncode a))
variable {C}
theorem D_sl (ho : C.Ok) {d : Nat} (hc : C.cap d = true) (f f' : Nat → Nat) (hf : ∀ i, i < C.m → f i < 3) : (C.D d f f' : Int) = ((2 ^ C.c : Nat) : Int) + C.sl d f f' := by
  rw [D_int ho hc f f' hf]
  have : ((2 ^ C.c : Nat) : Int) = 2 ^ C.c := by simp
  rw [this]; unfold sl; omega
theorem near_sound (ho : C.Ok) {S a d : Nat} {F : List Ent} (hc : C.cap d = true) (h : C.near S a F d = true) (f' : Nat → Nat) (hf' : ∀ i, i < C.m → f' i < 3) :
    (S : Int) ≤ C.sl d (uncode a) f' ∨ ∃ e, e ∈ F ∧ e.d = d % C.m ∧ e.c = code C.m f' := by
  have h1 := allC_sound C.b _ C.m 0 _ h f' hf'
  rw [Nat.zero_add, dig_row ho hc _ f' (fun i _ => uncode_lt a i) hf'] at h1
  have h2 := D_sl ho hc (uncode a) f' fun i _ => uncode_lt a i
  have h1' : (Nat.ble (2 ^ C.c + S) (C.D d (uncode a) f') || F.any fun e => Nat.beq e.c (code C.m f') && Nat.beq e.d (d % C.m)) = true := h1
  rw [Bool.or_eq_true] at h1'
  rcases h1' with h3 | h3
  · left; have := Nat.le_of_ble_eq_true h3; omega
  · right
    rw [List.any_eq_true] at h3
    obtain ⟨e, he, h4⟩ := h3
    rw [Bool.and_eq_true] at h4
    exact ⟨e, he, Nat.eq_of_beq_eq_true h4.2, Nat.eq_of_beq_eq_true h4.1⟩
theorem sl_act (d : Nat) (w : List Bool) {f f' : Nat → Nat} (hf : ∀ i, i < C.m → f i < 3) (hf' : ∀ i, i < C.m → f' i < 3) :
    C.sl d (fun i => act w (f i)) (fun i => act w (f' i)) = C.sl d f f' := by unfold sl; rw [crel_act w d hf hf', P0_act d w hf hf']
theorem sl_congr (d : Nat) {f g f' g' : Nat → Nat} (h : ∀ i, i < C.m → f i = g i) (h' : ∀ i, i < C.m → f' i = g' i) : C.sl d f f' = C.sl d g g' := by
  unfold sl; rw [crel_congr d h h', P0_congr d h h']
theorem gap_sl (hG : Geo C.m) (x y : Ty C.m) : ∃ d, d ≤ C.m ∧ d % C.m = dist x y ∧ C.gapF x y = C.sl d (rel x) (rel y) := by
  have l := dist_lt x y
  unfold gapF sl
  by_cases h : dist x y = 0
  · rcases Nat.le_total (crel C.m 0 (rel x) (rel y)) (crel C.m 0 (rel y) (rel x)) with h3 | h3
    · refine ⟨0, Nat.zero_le _, by rw [Nat.zero_mod, h], ?_⟩
      rw [co_rel0 hG x y h, P_eq, h, Nat.min_eq_left h3]
    · refine ⟨C.m, Nat.le_refl _, by rw [Nat.mod_self, h], ?_⟩
      rw [co_rel0 hG x y h, P_eq, h, Nat.min_eq_right h3, crel_rev, P0_full]
  · exact ⟨dist x y, Nat.le_of_lt l, Nat.mod_eq_of_lt l, by rw [co_rel hG x y h, P_eq]⟩
theorem near_types (ho : C.Ok) (hG : Geo C.m) {S a : Nat} {F : List Ent} (hc : ∀ d, d ≤ C.m → C.cap d = true) (h : ∀ d, d ≤ C.m → C.near S a F d = true)
    (x : Ty C.m) (w : List Bool) (hw : ∀ i, i < C.m → act w (rel x i) = uncode a i) (y : Ty C.m) :
    (S : Int) ≤ C.gapF x y ∨ ∃ e, e ∈ F ∧ e.d = dist x y ∧ e.c = code C.m fun i => act w (rel y i) := by
  obtain ⟨d, h1, h2, h3⟩ := gap_sl hG x y
  rw [h3, ← sl_act d w (rel_lt x) (rel_lt y), sl_congr d hw fun _ _ => rfl, ← h2]
  exact near_sound ho (hc d h1) (h d h1) _ fun i hi => act_lt w (rel_lt y i hi)
end CC
end BookCrossing.Cyclic
