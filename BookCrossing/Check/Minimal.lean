import BookCrossing.Sums
/-! Lists of given length with the least double sum. -/
namespace BookCrossing
variable {ι : Type} (F : ι → ι → Int)

/-- no list of the same length has a smaller double sum -/
def IsMin (T : List ι) : Prop := ∀ T' : List ι, T'.length = T.length → dsum F T ≤ dsum F T'

theorem lsum_nonneg {G : ι → Int} (h : ∀ a, 0 ≤ G a) (L : List ι) : 0 ≤ lsum G L := by
  have := lsum_mono (L := L) (F := fun _ => 0) (G := G) fun a _ => h a
  rw [lsum_const] at this; omega
theorem dsum_nonneg (h : ∀ a b, 0 ≤ F a b) (L : List ι) : 0 ≤ dsum F L := lsum_nonneg (fun a => lsum_nonneg (h a) L) L

theorem exists_isMin (h : ∀ a b, 0 ≤ F a b) (T : List ι) : ∃ T' : List ι, T'.length = T.length ∧ IsMin F T' := by
  have key : ∀ N : Nat, ∀ T : List ι, (dsum F T).toNat ≤ N → ∃ T' : List ι, T'.length = T.length ∧ IsMin F T' := by
    intro N
    induction N with
    | zero =>
      intro T hT
      refine ⟨T, rfl, fun T' _ => ?_⟩
      have := dsum_nonneg F h T'; omega
    | succ N ih =>
      intro T hT
      by_cases c : IsMin F T
      · exact ⟨T, rfl, c⟩
      · have : ∃ T' : List ι, T'.length = T.length ∧ dsum F T' < dsum F T := Classical.byContradiction fun hn =>
          c fun T' hl => Int.not_lt.mp fun hlt => hn ⟨T', hl, hlt⟩
        obtain ⟨T', hl, hlt⟩ := this
        have h0 := dsum_nonneg F h T'
        obtain ⟨T'', h1, h2⟩ := ih T' (by omega)
        exact ⟨T'', h1.trans hl, h2⟩
  exact key _ T (Nat.le_refl _)

variable (sym : ∀ a b, F a b = F b a)
include sym

theorem dsum_insert (a : ι) (L1 L2 : List ι) : dsum F (L1 ++ a :: L2) = dsum F (L1 ++ L2) + 2 * lsum (F a) (L1 ++ L2) + F a a := by
  have ins : ∀ G : ι → Int, lsum G (L1 ++ a :: L2) = G a + lsum G (L1 ++ L2) := by
    intro G; rw [lsum_append, lsum_append]; simp only [lsum]; omega
  simp only [dsum]
  rw [ins, ins, lsum_ext (fun x => ins (F x)), lsum_add, lsum_ext (fun x => sym x a)]
  omega

/-- change of the double sum when one element is replaced -/
theorem dsum_replace (a b : ι) (L1 L2 : List ι) :
    dsum F (L1 ++ b :: L2) = dsum F (L1 ++ a :: L2) + 2 * (lsum (F b) (L1 ++ a :: L2) - lsum (F a) (L1 ++ a :: L2)) + (F a a + F b b - 2 * F a b) := by
  have ins : ∀ G : ι → Int, lsum G (L1 ++ a :: L2) = G a + lsum G (L1 ++ L2) := by
    intro G; rw [lsum_append, lsum_append]; simp only [lsum]; omega
  rw [dsum_insert F sym, dsum_insert F sym, ins, ins, sym b a]; omega

theorem IsMin.replace {T : List ι} (hT : IsMin F T) {a : ι} (ha : a ∈ T) (b : ι) : 2 * lsum (F a) T ≤ 2 * lsum (F b) T + (F a a + F b b - 2 * F a b) := by
  obtain ⟨L1, L2, rfl⟩ := List.append_of_mem ha
  have h1 := hT (L1 ++ b :: L2) (by simp)
  rw [dsum_replace F sym a b] at h1; omega

/-- two elements of a minimal list -/
theorem IsMin.pair {T : List ι} (hT : IsMin F T) {a b : ι} (ha : a ∈ T) (hb : b ∈ T) : 2 * F a b ≤ F a a + F b b := by
  have h1 := hT.replace F sym ha b
  have h2 := hT.replace F sym hb a
  rw [sym b a] at h2; omega

/-- the row sums of the elements of a minimal list are nearly equal -/
theorem IsMin.row {T : List ι} (nn : ∀ a b, 0 ≤ F a b) (s : Int) (hs : ∀ a, F a a ≤ s) (hT : IsMin F T) {a : ι} (ha : a ∈ T) (b : ι) :
    lsum (F a) T ≤ lsum (F b) T + s := by
  have h1 := hT.replace F sym ha b
  have := nn a b; have := hs a; have := hs b
  omega

theorem IsMin.sum_row {T : List ι} (nn : ∀ a b, 0 ≤ F a b) (s : Int) (hs : ∀ a, F a a ≤ s) (hT : IsMin F T) {b : ι} (hb : b ∈ T) :
    dsum F T ≤ T.length * (lsum (F b) T + s) ∧ T.length * (lsum (F b) T - s) ≤ dsum F T := by
  have h1 := lsum_mono (L := T) (F := fun a => lsum (F a) T) (G := fun _ => lsum (F b) T + s) fun a ha => hT.row F sym nn s hs ha b
  have h2 := lsum_mono (L := T) (F := fun _ => lsum (F b) T - s) (G := fun a => lsum (F a) T) fun a ha => by have := hT.row F sym nn s hs hb a; omega
  rw [lsum_const] at h1 h2
  constructor
  · rw [Int.mul_comm]; exact h1
  · rw [Int.mul_comm]; exact h2

omit sym in
/-- From the inequality `w X + V U ≥ 0` with `n V` close to `X` and `n w + U` positive. -/
theorem local_arith {n X V U w A B : Int} (hn : 0 < n) (hw : 0 < w) (hA : A < w) (hB : 0 ≤ B) (h : 0 ≤ w * X + V * U) (h1 : n * V ≤ X + B * n) (h2 : X ≤ n * V + B * n)
    (h3 : -(A * n) ≤ U) (h4 : U ≤ w * n) : -(B * w * n) ≤ X * (w - A) := by
  rcases (show X < 0 ∨ 0 ≤ X by omega) with hX | hX
  · -- `|n V - X| ≤ B n`, `|U| ≤ w n`
    have a1 : (n * V - X) * U ≤ B * n * (w * n) := by
      have b1 : 0 ≤ B * n := Int.mul_nonneg hB (Int.le_of_lt hn)
      have b2 : 0 ≤ w * n := Int.mul_nonneg (Int.le_of_lt hw) (Int.le_of_lt hn)
      have b3 : -(w * n) ≤ U := by
        have : A * n ≤ w * n := Int.mul_le_mul_of_nonneg_right (Int.le_of_lt hA) (Int.le_of_lt hn)
        omega
      have p := Int.mul_nonneg (a := B * n - (n * V - X)) (b := w * n + U) (by omega) (by omega)
      have q := Int.mul_nonneg (a := B * n + (n * V - X)) (b := w * n - U) (by omega) (by omega)
      have e : (B * n - (n * V - X)) * (w * n + U) + (B * n + (n * V - X)) * (w * n - U) = 2 * (B * n * (w * n)) - 2 * ((n * V - X) * U) := by grind
      omega
    have a2 : 0 ≤ n * (w * X + V * U) := Int.mul_nonneg (Int.le_of_lt hn) h
    have e1 : n * (w * X + V * U) = X * (n * w + U) + (n * V - X) * U := by grind
    have a3 : X * (n * w + U) ≤ X * (n * w - A * n) := by
      have := Int.mul_nonneg_of_nonpos_of_nonpos (a := X) (b := (n * w - A * n) - (n * w + U)) (Int.le_of_lt hX) (by omega)
      have e : X * ((n * w - A * n) - (n * w + U)) = X * (n * w - A * n) - X * (n * w + U) := by grind
      omega
    have a4 : 0 ≤ n * (X * (w - A) + B * w * n) := by
      have e : n * (X * (w - A) + B * w * n) = X * (n * w - A * n) + B * n * (w * n) := by grind
      omega
    have a5 : 0 ≤ X * (w - A) + B * w * n := by
      rcases (show X * (w - A) + B * w * n < 0 ∨ 0 ≤ X * (w - A) + B * w * n by omega) with c | c
      · have := Int.mul_neg_of_pos_of_neg hn c; omega
      · exact c
    omega
  · have p := Int.mul_nonneg hX (b := w - A) (by omega)
    have q := Int.mul_nonneg (Int.mul_nonneg hB (Int.le_of_lt hw)) (Int.le_of_lt hn)
    omega

omit sym in
/-- An asymptotic bound for minimal lists gives an exact bound for all lists. -/
theorem blow_up (nn : ∀ a b, 0 ≤ F a b) (a l C : Int) (ha : 0 < a) (hC : 0 ≤ C)
    (H : ∀ T : List ι, IsMin F T → -(C * T.length) ≤ a * dsum F T - l * (T.length * T.length)) (T : List ι) : l * (T.length * T.length) ≤ a * dsum F T := by
  rcases (show a * dsum F T < l * (T.length * T.length) ∨ l * (T.length * T.length) ≤ a * dsum F T by omega) with h | h
  · exfalso
    let k : Nat := (C * T.length).toNat + 1
    have hk : (k : Int) = C * T.length + 1 := by
      have := Int.mul_nonneg hC (Int.natCast_nonneg T.length)
      show (((C * T.length).toNat + 1 : Nat) : Int) = _
      omega
    obtain ⟨T', h1, h2⟩ := exists_isMin F nn (rep T k)
    have h3 := H T' h2
    have h4 := h2 (rep T k) h1.symm
    rw [dsum_rep] at h4
    rw [h1, length_rep, Int.natCast_mul] at h3
    have h5 : a * dsum F T' ≤ a * ((k * k : Int) * dsum F T) := Int.mul_le_mul_of_nonneg_left h4 (Int.le_of_lt ha)
    generalize hX : a * dsum F T - l * (T.length * T.length) = X at *
    have hX1 : X ≤ -1 := by omega
    have e : a * ((k * k : Int) * dsum F T) - l * ((k : Int) * T.length * ((k : Int) * T.length)) = k * (k * X) := by rw [← hX]; grind
    have h6 : -(C * ((k : Int) * T.length)) ≤ k * (k * X) := by omega
    have kpos : (0 : Int) < k := by omega
    have e2 : (k : Int) * (k * X + C * T.length) = k * (k * X) + C * ((k : Int) * T.length) := by grind
    have h7 : 0 ≤ (k : Int) * X + C * T.length := by
      rcases (show (k : Int) * X + C * T.length < 0 ∨ 0 ≤ (k : Int) * X + C * T.length by omega) with c | c
      · have := Int.mul_neg_of_pos_of_neg kpos c; omega
      · exact c
    have h8 : (k : Int) * X ≤ k * (-1) := Int.mul_le_mul_of_nonneg_left hX1 (Int.le_of_lt kpos)
    omega
  · exact h
end BookCrossing
