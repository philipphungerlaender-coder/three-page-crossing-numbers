import BookCrossing.Order.Classes
import BookCrossing.Order.Ranges
/-! # The order of the vertices in the drawing of de Klerk, Pasechnik and Salazar -/
namespace BookCrossing.Order
open BookCrossing
variable {m n k p d : Nat}

/-! ### Blocks -/
/-- the number of vertices in the first `e` classes -/
def below (g : Nat → Nat) (m e : Nat) : Nat := (S m fun i => if g i < e then 1 else 0).toNat
theorem below_eq (g : Nat → Nat) (m e : Nat) : ((below g m e : Nat) : Int) = S m fun i => if g i < e then 1 else 0 :=
  Int.toNat_of_nonneg (S_nonneg fun i _ => by split <;> decide)
theorem below_succ (g : Nat → Nat) (m e : Nat) : ((below g m (e + 1) : Nat) : Int) = below g m e + S m fun i => if g i = e then 1 else 0 := by
  rw [below_eq, below_eq, ← S_add]
  exact S_ext (fun i => by split <;> split <;> split <;> omega) m
theorem below_le (g : Nat → Nat) (m e : Nat) : below g m e ≤ m := by
  have h1 := S_mono (n := m) (F := fun i => if g i < e then 1 else 0) (G := fun _ => 1) fun i _ => by split <;> decide
  rw [← below_eq, S_const] at h1; omega
/-- If the classes of the vertices increase, then the first `e` classes contain the first `below g m e` vertices. -/
theorem lt_below {g : Nat → Nat} (hg : ∀ a a', a < m → a' < m → a ≤ a' → g a ≤ g a') (e : Nat) {a : Nat} (ha : a < m) : g a < e ↔ a < below g m e := by
  have h1 := below_eq g m e
  have h0 : ∀ i, i < m → (0 : Int) ≤ if g i < e then 1 else 0 := fun i _ => by split <;> decide
  constructor
  · intro h
    have h3 := S_part (l := 0) (p := a + 1) (by omega) h0
    rw [S_congr (G := fun _ => 1) fun i hi => ite_eq_left (by have := hg (0 + i) a (by omega) ha (by omega); omega), S_const] at h3
    omega
  · intro h
    refine Classical.byContradiction fun h2 => ?_
    obtain ⟨r, rfl⟩ : ∃ r, m = a + r := ⟨m - a, by omega⟩
    rw [S_append, S_eq_zero (n := r) fun i hi => ite_eq_right (by have := hg a (a + i) ha (by omega) (by omega); omega)] at h1
    have h3 := S_mono (n := a) (F := fun i => if g i < e then 1 else 0) (G := fun _ => 1) fun i _ => by split <;> decide
    rw [S_const] at h3; omega
theorem eq_of_lt_iff {x y n : Nat} (hx : x ≤ n) (hy : y ≤ n) (h : ∀ b, b < n → (b < x ↔ b < y)) : x = y := by
  rcases Nat.lt_trichotomy x y with h1 | h1 | h1
  · have := h x (by omega); omega
  · exact h1
  · have := h y (by omega); omega

/-- The vertices form the blocks `A₀, B₀, A₁, B₁, …` in this order: `A e` and `B e` are the numbers of a-vertices and b-vertices in the first `e` blocks, and all blocks have at least `p` or `d + 1` vertices. -/
structure Blocks (K : Circ m n) (k p d : Nat) (A B : Nat → Nat) : Prop where
  A0 : A 0 = 0
  B0 : B 0 = 0
  Ak : A k = m
  Bk : B k = n
  hA : ∀ e, e < k → A e + p ≤ A (e + 1)
  hB : ∀ e, e < k → B e + (d + 1) ≤ B (e + 1)
  dA : ∀ e a, e < k → A e ≤ a → a < A (e + 1) → K.d (K.pa a) = B e
  cB : ∀ e b, e < k → B e ≤ b → b < B (e + 1) → K.c (K.pb b) = A (e + 1)

theorem Circ.c_le {K : Circ m n} {t : Nat} (h : t ≤ m + n) : K.c t ≤ m := by
  have h1 := K.c_mono (show t ≤ 0 + (m + n) by omega); rw [K.c_per, K.zero.1] at h1; omega
theorem Circ.d_le {K : Circ m n} {t : Nat} (h : t ≤ m + n) : K.d t ≤ n := by
  have h1 := K.d_mono (show t ≤ 0 + (m + n) by omega); rw [K.d_per, K.zero.2] at h1; omega

theorem exists_blocks {D : BookDrawing m n k} {K : Circ m n} {x y : Nat → Nat} (hS : Sorted D K x y) (α : Fin m → Fin k) (β : Fin n → Fin k) (h : ∀ i p, D.a i < D.b p ↔ α i ≤ β p)
    (hp : 0 < p) (hα : ∀ c, p ≤ classSize α c) (hβ : ∀ c, d + 1 ≤ classSize β c) : ∃ A B, Blocks K k p d A B := by
  -- the classes of the vertices in their order
  have h1 : ∀ a b, a < m → b < n → (K.pa a < K.pb b ↔ cls α (x a) ≤ cls β (y b)) := fun a b ha hb => by
    rw [hS.ab a b ha hb, posA_eq D (hS.ha a ha), posB_eq D (hS.hb b hb), h, cls_eq α (hS.ha a ha), cls_eq β (hS.hb b hb)]; exact Iff.rfl
  have sA : ∀ c, c < k → (p : Int) ≤ S m fun a => if cls α (x a) = c then 1 else 0 := fun c hc => by
    rw [hS.sa fun i => if cls α i = c then 1 else 0, ← classSize_S α hc]; exact Int.ofNat_le.2 (hα _)
  have sB : ∀ c, c < k → ((d + 1 : Nat) : Int) ≤ S n fun b => if cls β (y b) = c then 1 else 0 := fun c hc => by
    rw [hS.sb fun i => if cls β i = c then 1 else 0, ← classSize_S β hc]; exact Int.ofNat_le.2 (hβ _)
  have exA : ∀ c, c < k → ∃ a, a < m ∧ cls α (x a) = c := fun c hc => Classical.byContradiction fun h2 => by
    have h3 := sA c hc
    rw [S_eq_zero fun a ha => ite_eq_right fun h4 => h2 ⟨a, ha, h4⟩] at h3; omega
  have exB : ∀ c, c < k → ∃ b, b < n ∧ cls β (y b) = c := fun c hc => Classical.byContradiction fun h2 => by
    have h3 := sB c hc
    rw [S_eq_zero fun a ha => ite_eq_right fun h4 => h2 ⟨a, ha, h4⟩] at h3; omega
  have gA : ∀ a a', a < m → a' < m → a ≤ a' → cls α (x a) ≤ cls α (x a') := fun a a' ha ha' hle => Classical.byContradiction fun h2 => by
    obtain ⟨b, hb, e⟩ := exB (cls α (x a')) (cls_lt α (hS.ha a' ha'))
    have h3 := (h1 a' b ha' hb).2 (by omega)
    have h4 := mt (h1 a b ha hb).1 (by omega)
    have h5 := K.pa_ne_pb a b
    have h6 := K.pa_mono.1 (show K.pa a' < K.pa a by omega)
    omega
  have gB : ∀ b b', b < n → b' < n → b ≤ b' → cls β (y b) ≤ cls β (y b') := fun b b' hb hb' hle => Classical.byContradiction fun h2 => by
    obtain ⟨a, ha, e⟩ := exA (cls β (y b)) (cls_lt β (hS.hb b hb))
    have h3 := (h1 a b ha hb).2 (by omega)
    have h4 := mt (h1 a b' ha hb').1 (by omega)
    have h5 := K.pa_ne_pb a b'
    have h6 := K.pb_mono.1 (show K.pb b' < K.pb b by omega)
    omega
  have full : ∀ (g : Nat → Nat) (l : Nat), (∀ i, i < l → g i < k) → below g l k = l := fun g l hg => by
    have h2 := below_eq g l k
    rw [S_congr (G := fun _ => 1) fun i hi => ite_eq_left (hg i hi), S_const] at h2; omega
  have none : ∀ (g : Nat → Nat) (l : Nat), below g l 0 = 0 := fun g l => by
    have h2 := below_eq g l 0
    rw [S_eq_zero fun i _ => ite_eq_right (Nat.not_lt_zero _)] at h2; omega
  refine ⟨below (fun a => cls α (x a)) m, below (fun b => cls β (y b)) n, none _ _, none _ _, full _ _ fun a ha => cls_lt α (hS.ha a ha), full _ _ fun b hb => cls_lt β (hS.hb b hb),
    fun e he => ?_, fun e he => ?_, fun e a he h2 h3 => ?_, fun e b he h2 h3 => ?_⟩
  · have h2 := below_succ (fun a => cls α (x a)) m e
    have h3 := sA e he
    omega
  · have h2 := below_succ (fun b => cls β (y b)) n e
    have h3 := sB e he
    omega
  · have ha : a < m := Nat.lt_of_lt_of_le h3 (below_le _ _ _)
    have h4 := (lt_below gA (e + 1) ha).2 h3
    have h5 := mt (lt_below gA e ha).1 (by omega)
    refine eq_of_lt_iff (Circ.d_le (Nat.le_of_lt (K.pa_bound ha))) (below_le _ _ _) fun b hb => ?_
    rw [← K.pb_lt, ← lt_below gB e hb]
    have h6 := h1 a b ha hb
    have h7 := K.pa_ne_pb a b
    omega
  · have hb : b < n := Nat.lt_of_lt_of_le h3 (below_le _ _ _)
    have h4 := (lt_below gB (e + 1) hb).2 h3
    have h5 := mt (lt_below gB e hb).1 (by omega)
    refine eq_of_lt_iff (Circ.c_le (Nat.le_of_lt (K.pb_bound hb))) (below_le _ _ _) fun a ha => ?_
    rw [← K.pa_lt, ← lt_below gA (e + 1) ha]
    have h6 := h1 a b ha hb
    omega

/-! ### The terms of neighbouring blocks -/
theorem Blocks.phi_zero {K : Circ m n} {A B : Nat → Nat} (h : Blocks K k p d A B) {e u v : Nat} (he : e < k) (hu : u < p) (hv : v < d + 1) :
    phi K p d 0 (A (e + 1) - p + u) (B e + v) = ((u : Int) + 1) * (((d : Int) + 1) - v) := by
  have h1 := h.hA e he
  have h2 := h.hB e he
  have h3 := h.dA e (A (e + 1) - p + u) he (by omega) (by omega)
  have h4 := h.cB e (B e + v) he (by omega) (by omega)
  have h5 := K.c_pa (A (e + 1) - p + u)
  have h6 := K.d_pb (B e + v)
  have h7 := K.tot (K.pa (A (e + 1) - p + u))
  have h8 := K.tot (K.pa (A (e + 1) - p + u) + 1)
  have h9 : K.pa (A (e + 1) - p + u) < K.pb (B e + v) := K.pa_lt.2 (by omega)
  unfold phi Circ.ia Circ.jb Circ.en Circ.st
  simp only [ite_true]
  rw [ite_eq_left h9, h4, h6.1, h5.2, show K.d (K.pa (A (e + 1) - p + u) + 1) = B e by omega]
  congr 1 <;> omega
theorem Blocks.phi_one {K : Circ m n} {A B : Nat → Nat} (h : Blocks K k p d A B) {e u v : Nat} (he : e < k) (hu : u < p) (hv : v < d + 1) :
    phi K p d 1 ((if e + 1 = k then 0 else A (e + 1)) + u) (B (e + 1) - (d + 1) + v) = ((p : Int) - u) * ((v : Int) + 1) := by
  have h2 := h.hB e he
  have h4 := h.cB e (B (e + 1) - (d + 1) + v) he (by omega) (by omega)
  have h6 := K.d_pb (B (e + 1) - (d + 1) + v)
  have h7 := K.tot (K.pb (B (e + 1) - (d + 1) + v))
  have h8 := K.tot (K.pb (B (e + 1) - (d + 1) + v) + 1)
  unfold phi Circ.ia Circ.jb Circ.en Circ.st
  simp only [Nat.one_ne_zero, ite_false]
  by_cases hk : e + 1 = k
  · rw [ite_eq_left hk, Nat.zero_add]
    have h1 := h.hA 0 (by omega)
    have h0 := h.A0
    have h3 := h.dA 0 u (by omega) (by omega) (by omega)
    have h5 := K.c_pa u
    have h9 : ¬ K.pb (B (e + 1) - (d + 1) + v) < K.pa u := fun h10 => by have := K.pb_lt.1 h10; rw [h3, h.B0] at this; omega
    have h10 := h.Ak
    have h11 := h.Bk
    rw [← hk] at h10 h11
    rw [ite_eq_right h9, K.c_per, K.d_per, h5.1, h3, h.B0, h6.2, show K.c (K.pb (B (e + 1) - (d + 1) + v) + 1) = m by omega]
    congr 1 <;> omega
  · rw [ite_eq_right hk]
    have h1 := h.hA (e + 1) (by omega)
    have h3 := h.dA (e + 1) (A (e + 1) + u) (by omega) (by omega) (by omega)
    have h5 := K.c_pa (A (e + 1) + u)
    have h9 : K.pb (B (e + 1) - (d + 1) + v) < K.pa (A (e + 1) + u) := K.pb_lt.2 (by omega)
    rw [ite_eq_left h9, h5.1, h3, h6.2, show K.c (K.pb (B (e + 1) - (d + 1) + v) + 1) = A (e + 1) by omega]
    congr 1 <;> omega

theorem S_up : ∀ p : Nat, 2 * S p (fun u => (u : Int) + 1) = p * (p + 1)
  | 0 => rfl
  | p + 1 => by rw [S_succ, Int.mul_add, S_up p]; push_cast; grind
theorem S_down (p : Nat) : 2 * S p (fun u => (p : Int) - u) = p * (p + 1) := by
  have h1 : S p (fun u => (p : Int) - u) + S p (fun u => (u : Int) + 1) = p * (p + 1) := by rw [← S_add, S_ext (G := fun _ => (p : Int) + 1) fun u => by omega, S_const]
  have := S_up p
  omega
theorem Blocks.Phi_ge {K : Circ m n} {A B : Nat → Nat} (h : Blocks K k p d A B) : k * ((p * (p + 1)) * ((d + 1) * (d + 2))) ≤ 2 * Phi K p d := by
  have pos : ∀ σ a b, 0 ≤ phi K p d σ a b := fun σ a b => Int.mul_nonneg (by omega) (by omega)
  have mA : ∀ e, e ≤ k → A e ≤ m := fun e he => by
    have h1 : ∀ i, e + i ≤ k → A e ≤ A (e + i) := fun i => by
      induction i with
      | zero => exact fun _ => Nat.le_refl _
      | succ i ih => exact fun h2 => by have := ih (by omega); have := h.hA (e + i) (by omega); rw [← Nat.add_assoc]; omega
    have h2 := h1 (k - e) (by omega)
    rw [Nat.add_sub_cancel' he, h.Ak] at h2; exact h2
  have mB : ∀ e, e ≤ k → B e ≤ n := fun e he => by
    have h1 : ∀ i, e + i ≤ k → B e ≤ B (e + i) := fun i => by
      induction i with
      | zero => exact fun _ => Nat.le_refl _
      | succ i ih => exact fun h2 => by have := ih (by omega); have := h.hB (e + i) (by omega); rw [← Nat.add_assoc]; omega
    have h2 := h1 (k - e) (by omega)
    rw [Nat.add_sub_cancel' he, h.Bk] at h2; exact h2
  have h0 : k * (S p (fun u => (u : Int) + 1) * S (d + 1) fun v => ((d : Int) + 1) - v) ≤ S m fun a => S n fun b => phi K p d 0 a b := by
    have h1 := S_parts (F := fun a => S n fun b => phi K p d 0 a b) (r := A) (l := fun e => A (e + 1) - p) (p := p) k (fun e he => by have := h.hA e he; omega) fun i _ => S_nonneg fun b _ => pos _ _ _
    rw [h.Ak] at h1
    refine Int.le_trans ?_ h1
    rw [← S_const]
    refine S_mono fun e he => ?_
    rw [← S_product]
    refine S_mono fun u hu => ?_
    have h2 := S_part (F := fun b => phi K p d 0 (A (e + 1) - p + u) b) (l := B e) (p := d + 1) (n := n) (by have := h.hB e he; have := mB (e + 1) he; omega) fun b _ => pos _ _ _
    exact Int.le_trans (S_mono fun v hv => Int.le_of_eq (h.phi_zero he hu hv).symm) h2
  have h1 : k * (S (d + 1) (fun v => (v : Int) + 1) * S p fun u => (p : Int) - u) ≤ S m fun a => S n fun b => phi K p d 1 a b := by
    rw [S_comm]
    have h1 := S_parts (F := fun b => S m fun a => phi K p d 1 a b) (r := B) (l := fun e => B (e + 1) - (d + 1)) (p := d + 1) k (fun e he => by have := h.hB e he; omega) fun i _ => S_nonneg fun a _ => pos _ _ _
    rw [h.Bk] at h1
    refine Int.le_trans ?_ h1
    rw [← S_const]
    refine S_mono fun e he => ?_
    rw [← S_product]
    refine S_mono fun v hv => ?_
    have h2 := S_part (F := fun a => phi K p d 1 a (B (e + 1) - (d + 1) + v)) (l := if e + 1 = k then 0 else A (e + 1)) (p := p) (n := m) (by
      split
      · have := h.hA e he; have := mA (e + 1) he; omega
      · have := h.hA (e + 1) (by omega); have := mA (e + 1 + 1) (by omega); omega) fun a _ => pos _ _ _
    exact Int.le_trans (S_mono fun u hu => Int.le_of_eq (by rw [h.phi_one he hu hv, Int.mul_comm])) h2
  have e1 := S_up p
  have e2 := S_down p
  have e3 := S_up (d + 1)
  have e4 := S_down (d + 1)
  push_cast at e3 e4
  have e5 : Phi K p d = (S m fun a => S n fun b => phi K p d 0 a b) + S m fun a => S n fun b => phi K p d 1 a b := by
    show (0 : Int) + _ + _ = _; rw [Int.zero_add]
  rw [e5]
  generalize S p (fun u => (u : Int) + 1) = x at *
  generalize S p (fun u => (p : Int) - u) = x' at *
  generalize S (d + 1) (fun u => (u : Int) + 1) = y at *
  generalize S (d + 1) (fun u => (d : Int) + 1 - u) = y' at *
  have h6 : 4 * (k * (x * y')) = k * ((p * (p + 1)) * ((d + 1) * (d + 2))) := by
    rw [← e1, show ((d : Int) + 1) * (d + 2) = 2 * y' by rw [e4]; grind]; grind
  have h7 : 4 * (k * (y * x')) = k * ((p * (p + 1)) * ((d + 1) * (d + 2))) := by
    rw [← e2, show ((d : Int) + 1) * (d + 2) = 2 * y by rw [e3]; grind]; grind
  omega

/-- If the sum `Φ` is as large as for the drawing of de Klerk, Pasechnik and Salazar, then there are at least as many crossings as in this drawing. -/
theorem bound_of_Phi (hk : 2 ≤ k) (D : BookDrawing m n k) {K : Circ m n} {x y : Nat → Nat} (hS : Sorted D K x y) (hp : p < m) (hd : d + 1 < n)
    (h : k * ((p * (p + 1)) * ((d + 1) * (d + 2))) ≤ 2 * Phi K p d) : p * (2 * m - k * (p + 1)) * ((d + 1) * (2 * n - k * (d + 2))) ≤ 4 * (crossings D : Int) := by
  have h5 := drawing_bound D hp hd hS
  generalize Phi K p d = Φ at *
  obtain ⟨e, rfl⟩ : ∃ e, k = e + 2 := ⟨k - 2, by omega⟩
  have h7 := Int.mul_le_mul_of_nonneg_left h (show (0 : Int) ≤ e by omega)
  push_cast at h5 h7 ⊢
  grind

/-- **The drawing of de Klerk, Pasechnik and Salazar is optimal for its order of the vertices.** -/
theorem class_bound (hk : 2 ≤ k) (D : BookDrawing m n k) (α : Fin m → Fin k) (β : Fin n → Fin k) (h : ∀ i p, D.a i < D.b p ↔ α i ≤ β p) (p q : Nat) (hp : k * p ≤ m) (hq : k * q ≤ n)
    (hα : ∀ c, p ≤ classSize α c) (hβ : ∀ c, q ≤ classSize β c) : p * (2 * m - k * (p + 1)) * (q * (2 * n - k * (q + 1))) ≤ 4 * (crossings D : Int) := by
  rcases Nat.eq_zero_or_pos p with h1 | h1
  · subst h1; simp; omega
  rcases Nat.eq_zero_or_pos q with h2 | h2
  · subst h2; simp; omega
  obtain ⟨d, rfl⟩ : ∃ d, q = d + 1 := ⟨q - 1, by omega⟩
  have h3 : 2 * p ≤ k * p := Nat.mul_le_mul_right p hk
  have h4 : 2 * (d + 1) ≤ k * (d + 1) := Nat.mul_le_mul_right (d + 1) hk
  obtain ⟨K, x, y, hS⟩ := exists_sorted D (by omega) (by omega)
  obtain ⟨A, B, hB⟩ := exists_blocks hS α β h h1 hα hβ
  have h5 := bound_of_Phi hk D hS (p := p) (d := d) (by omega) (by omega) hB.Phi_ge
  push_cast at h5 ⊢
  exact h5
end BookCrossing.Order
