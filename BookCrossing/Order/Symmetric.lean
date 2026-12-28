import BookCrossing.Order.Alternating
/-! # Orders of the vertices with a rotational symmetry -/
namespace BookCrossing.Order
open BookCrossing
variable {m n k p d : Nat}

/-- a sum over shifted arguments -/
theorem S_shift (F : Nat → Int) (w : Int) (h : ∀ a, F (a + m) = F a + w) : ∀ s : Nat, S m (fun a => F (a + s)) = S m F + s * w
  | 0 => by simp
  | s + 1 => by
    have h1 := S_succ' (fun a => F (a + s)) m
    have h2 : S m (fun a => F (a + 1 + s)) = S m fun a => F (a + (s + 1)) := S_ext (fun a => by rw [Nat.add_assoc, Nat.add_comm 1 s]) m
    rw [S_succ, S_shift F w h s, Nat.zero_add, Nat.add_comm m s, h, h2] at h1
    push_cast; grind
/-- the number of b-vertices before the a-vertex `a` -/
def Circ.da (K : Circ m n) (a : Nat) : Nat := K.d (K.pa a)
theorem Circ.da_per (K : Circ m n) (a : Nat) : K.da (a + m) = K.da a + n := by unfold da; rw [K.pa_per, K.d_per]
theorem Circ.da_mono (K : Circ m n) {a a' : Nat} (h : a ≤ a') : K.da a ≤ K.da a' := by
  rcases Nat.eq_or_lt_of_le h with e | h1
  · subst e; exact Nat.le_refl _
  · exact K.d_mono (Nat.le_of_lt (K.pa_mono.2 h1))

/-- the terms of the arcs from an a-vertex to the following b-vertices -/
theorem phi_first (K : Circ m n) {a b : Nat} (ha : a < m) :
    phi K p d 0 a b = (fun j => ((p - (K.c (K.pb (K.da a + j)) - (a + 1)) : Nat) : Int) * ((d + 1 - j : Nat) : Int)) (if K.da a ≤ b then b - K.da a else b + n - K.da a) := by
  have h1 := K.c_pa a
  have h2 := K.tot (K.pa a)
  have h3 := K.tot (K.pa a + 1)
  have h4 := K.d_pb b
  have h5 := K.pa_ne_pb a b
  have h6 : K.pb b < K.pa a ↔ b < K.da a := K.pb_lt
  have h7 : K.da a ≤ n := Circ.d_le (Nat.le_of_lt (K.pa_bound ha))
  have h8 : K.d (K.pa a + 1) = K.da a := by show _ = K.d (K.pa a); omega
  unfold phi Circ.ia Circ.jb Circ.en Circ.st
  simp only [ite_true]
  by_cases h : K.da a ≤ b
  · rw [ite_eq_left (c := K.pa a < K.pb b) (by omega), ite_eq_left h, Nat.add_sub_cancel' h, h1.2, h8, h4.1]
  · rw [ite_eq_right (c := K.pa a < K.pb b) (by omega), ite_eq_right h, Nat.add_sub_cancel' (by omega), h1.2, h8, K.pb_per, K.d_per, h4.1]

/-! ### The two parts change their places -/
def Circ.swap (K : Circ m n) : Circ n m where
  c := K.d
  d := K.c
  pa := K.pb
  pb := K.pa
  tot t := by rw [Nat.add_comm]; exact K.tot t
  step t := (K.step t).symm
  c_pa := K.d_pb
  d_pb := K.c_pa
  c_per t := by rw [Nat.add_comm n m]; exact K.d_per t
theorem phi_swap (K : Circ m n) (p d a b : Nat) : phi K (p + 1) d 1 a b = phi K.swap (d + 1) p 0 b a := by
  unfold phi Circ.ia Circ.jb Circ.en Circ.st
  simp only [ite_true, Nat.one_ne_zero, ite_false]
  rw [Int.mul_comm, Nat.add_comm m n]; rfl

theorem S_split {l r : Nat} (hl : l ≤ r) (hr : r ≤ n) : S n (fun w => if w < l ∨ r ≤ w then 1 else 0) = ((l + n - r : Nat) : Int) := by
  have h1 := S_count l r n
  have h2 : S n (fun w => if w < l ∨ r ≤ w then 1 else 0) + S n (fun w => if l ≤ w ∧ w < r then 1 else 0) = n := by
    rw [← S_add, S_ext (G := fun _ => 1) fun w => by split <;> split <;> omega, S_const, Int.mul_one]
  omega
/-! ### Counting the vertices in an arc -/
/-- the distance from `y` to `b` if the numbers below `n` are put on a circle -/
def cyc (y n b : Nat) : Nat := if y ≤ b then b - y else b + n - y
/-- the number of b-vertices that we pass if we walk from the a-vertex `a` to the a-vertex `a'` -/
def gap (K : Circ m n) (a a' : Nat) : Nat := if a ≤ a' then K.da a' - K.da a else K.da a' + n - K.da a
theorem gap_cyc (K : Circ m n) {r a : Nat} (hr : r < m) : gap K r a = K.da (r + cyc r m a) - K.da r := by
  unfold gap cyc
  split
  · rw [Nat.add_sub_cancel' (by assumption)]
  · rw [Nat.add_sub_cancel' (by omega), K.da_per]
theorem arc_a {D : BookDrawing m n k} {K : Circ m n} {x y : Nat → Nat} (hS : Sorted D K x y) {a a' : Nat} (ha : a < m) (hb : a' < m) :
    (sumFin m fun l => if Before (D.a ⟨x a, hS.ha a ha⟩) (D.a l) (D.a ⟨x a', hS.ha a' hb⟩) then 1 else 0) = cyc a m a' := by
  have cA : ((sumFin m fun l => if Before (D.a ⟨x a, hS.ha a ha⟩) (D.a l) (D.a ⟨x a', hS.ha a' hb⟩) then 1 else 0 : Nat) : Int) = S m fun l => if Before (K.pa a) (K.pa l) (K.pa a') then 1 else 0 := by
    rw [sumFin_S _ (fun l => if Before (posA D (x a)) (posA D l) (posA D (x a')) then 1 else 0) fun l => by rw [posA_eq D (hS.ha a ha), posA_eq D l.isLt, posA_eq D (hS.ha a' hb)]; split <;> rfl, ← hS.sa]
    refine S_congr fun l hl => ?_
    have := hS.aa a l ha hl; have := hS.aa l a hl ha; have := hS.aa l a' hl hb; have := hS.aa a' a hb ha
    have e : Before (posA D (x a)) (posA D (x l)) (posA D (x a')) ↔ Before (K.pa a) (K.pa l) (K.pa a') := by unfold Before; omega
    by_cases h2 : Before (K.pa a) (K.pa l) (K.pa a')
    · rw [ite_eq_left h2, ite_eq_left (e.2 h2)]
    · rw [ite_eq_right h2, ite_eq_right (mt e.1 h2)]
  have m1 : K.pa a' < K.pa a ↔ a' < a := K.pa_mono
  unfold cyc
  by_cases h3 : a ≤ a'
  · rw [S_ext (G := fun l => if a ≤ l ∧ l < a' then 1 else 0) (fun l => by
      have := K.pa_mono (a := l) (a' := a); have := K.pa_mono (a := l) (a' := a')
      unfold Before; split <;> split <;> omega) m, S_count] at cA
    rw [ite_eq_left h3]; omega
  · rw [S_ext (G := fun l => if l < a' ∨ a ≤ l then 1 else 0) (fun l => by
      have := K.pa_mono (a := l) (a' := a); have := K.pa_mono (a := l) (a' := a')
      unfold Before; split <;> split <;> omega) m, S_split (by omega) (by omega)] at cA
    rw [ite_eq_right h3]; omega
theorem arc_b {D : BookDrawing m n k} {K : Circ m n} {x y : Nat → Nat} (hS : Sorted D K x y) {a a' : Nat} (ha : a < m) (hb : a' < m) :
    (sumFin n fun p => if Before (D.a ⟨x a, hS.ha a ha⟩) (D.b p) (D.a ⟨x a', hS.ha a' hb⟩) then 1 else 0) = gap K a a' := by
  have d1 : K.da a ≤ n := Circ.d_le (Nat.le_of_lt (K.pa_bound ha))
  have d2 : K.da a' ≤ n := Circ.d_le (Nat.le_of_lt (K.pa_bound hb))
  have cB : ((sumFin n fun p => if Before (D.a ⟨x a, hS.ha a ha⟩) (D.b p) (D.a ⟨x a', hS.ha a' hb⟩) then 1 else 0 : Nat) : Int) = S n fun b => if Before (K.pa a) (K.pb b) (K.pa a') then 1 else 0 := by
    rw [sumFin_S _ (fun l => if Before (posA D (x a)) (posB D l) (posA D (x a')) then 1 else 0) fun l => by rw [posA_eq D (hS.ha a ha), posB_eq D l.isLt, posA_eq D (hS.ha a' hb)]; split <;> rfl, ← hS.sb]
    refine S_congr fun l hl => ?_
    have := hS.ab a l ha hl; have := hS.ab a' l hb hl; have := hS.aa a' a hb ha
    have := K.pa_ne_pb a l; have := K.pa_ne_pb a' l; have := posA_ne D (hS.ha a ha) (hS.hb l hl); have := posA_ne D (hS.ha a' hb) (hS.hb l hl)
    have e : Before (posA D (x a)) (posB D (y l)) (posA D (x a')) ↔ Before (K.pa a) (K.pb l) (K.pa a') := by unfold Before; omega
    by_cases h2 : Before (K.pa a) (K.pb l) (K.pa a')
    · rw [ite_eq_left h2, ite_eq_left (e.2 h2)]
    · rw [ite_eq_right h2, ite_eq_right (mt e.1 h2)]
  have m1 : K.pa a' < K.pa a ↔ a' < a := K.pa_mono
  unfold gap
  by_cases h3 : a ≤ a'
  · have h4 := K.da_mono h3
    rw [S_ext (G := fun b => if K.da a ≤ b ∧ b < K.da a' then 1 else 0) (fun b => by
      have : K.pb b < K.pa a ↔ b < K.da a := K.pb_lt
      have : K.pb b < K.pa a' ↔ b < K.da a' := K.pb_lt
      unfold Before; split <;> split <;> omega) n, S_count] at cB
    rw [ite_eq_left h3]; omega
  · have h4 := K.da_mono (show a' ≤ a by omega)
    rw [S_ext (G := fun b => if b < K.da a' ∨ K.da a ≤ b then 1 else 0) (fun b => by
      have : K.pb b < K.pa a ↔ b < K.da a := K.pb_lt
      have : K.pb b < K.pa a' ↔ b < K.da a' := K.pb_lt
      unfold Before; split <;> split <;> omega) n, S_split h4 d1] at cB
    rw [ite_eq_right h3]; omega
/-- the number of b-vertices that come before a b-vertex if we start at an a-vertex -/
theorem arc_ab {D : BookDrawing m n k} {K : Circ m n} {x y : Nat → Nat} (hS : Sorted D K x y) {a b : Nat} (ha : a < m) (hb : b < n) :
    (sumFin n fun p => if Before (D.a ⟨x a, hS.ha a ha⟩) (D.b p) (D.b ⟨y b, hS.hb b hb⟩) then 1 else 0) = cyc (K.da a) n b := by
  have d1 : K.da a ≤ n := Circ.d_le (Nat.le_of_lt (K.pa_bound ha))
  have cB : ((sumFin n fun p => if Before (D.a ⟨x a, hS.ha a ha⟩) (D.b p) (D.b ⟨y b, hS.hb b hb⟩) then 1 else 0 : Nat) : Int) = S n fun l => if Before (K.pa a) (K.pb l) (K.pb b) then 1 else 0 := by
    rw [sumFin_S _ (fun l => if Before (posA D (x a)) (posB D l) (posB D (y b)) then 1 else 0) fun l => by rw [posA_eq D (hS.ha a ha), posB_eq D l.isLt, posB_eq D (hS.hb b hb)]; split <;> rfl, ← hS.sb]
    refine S_congr fun l hl => ?_
    have := hS.ab a l ha hl; have := hS.ab a b ha hb; have := hS.bb l b hl hb
    have := K.pa_ne_pb a l; have := K.pa_ne_pb a b; have := posA_ne D (hS.ha a ha) (hS.hb l hl); have := posA_ne D (hS.ha a ha) (hS.hb b hb)
    have e : Before (posA D (x a)) (posB D (y l)) (posB D (y b)) ↔ Before (K.pa a) (K.pb l) (K.pb b) := by unfold Before; omega
    by_cases h2 : Before (K.pa a) (K.pb l) (K.pb b)
    · rw [ite_eq_left h2, ite_eq_left (e.2 h2)]
    · rw [ite_eq_right h2, ite_eq_right (mt e.1 h2)]
  have l1 : ∀ l, K.pb l < K.pa a ↔ l < K.da a := fun l => K.pb_lt
  have l2 : ∀ l, K.pb l < K.pb b ↔ l < b := fun l => K.pb_mono
  have h5 := l1 b
  have h6 := K.pa_ne_pb a b
  unfold cyc
  by_cases h3 : K.da a ≤ b
  · rw [S_ext (G := fun l => if K.da a ≤ l ∧ l < b then 1 else 0) (fun l => by
      have := l1 l; have := l2 l; have := K.pa_ne_pb a l
      unfold Before; split <;> split <;> omega) n, S_count] at cB
    rw [ite_eq_left h3]; omega
  · rw [S_ext (G := fun l => if l < b ∨ K.da a ≤ l then 1 else 0) (fun l => by
      have := l1 l; have := l2 l; have := K.pa_ne_pb a l
      unfold Before; split <;> split <;> omega) n, S_split (by omega) d1] at cB
    rw [ite_eq_right h3]; omega
theorem periodic_da {D : BookDrawing m n k} (h : Periodic D) {K : Circ m n} {x y : Nat → Nat} (hS : Sorted D K x y) (hpm : m / k < m) {a : Nat} (ha : a < m) : K.da (a + m / k) = K.da a + n / k := by
  obtain ⟨a', ha'⟩ : ∃ a', a' = if a + m / k < m then a + m / k else a + m / k - m := ⟨_, rfl⟩
  have h0 : a' < m ∧ cyc a m a' = m / k := by
    generalize m / k = p at *
    unfold cyc
    by_cases h1 : a + p < m
    · rw [ite_eq_left h1] at ha'; rw [ite_eq_left (by omega)]; omega
    · rw [ite_eq_right h1] at ha'; rw [ite_eq_right (by omega)]; omega
  have h1 := h ⟨x a, hS.ha a ha⟩ ⟨x a', hS.ha a' h0.1⟩
  rw [arc_a hS ha h0.1, arc_b hS ha h0.1, gap_cyc K ha, h0.2] at h1
  have h2 := K.da_mono (Nat.le_add_right a (m / k))
  have h3 := h1 rfl
  omega
end BookCrossing.Order
