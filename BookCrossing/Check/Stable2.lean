import BookCrossing.Check.Stable
/-! Long lists with the least sum over all pairs: stability from a certificate that uses the optimality condition of one type `τ`.

`Base` contains the general facts about the matrix `F`, `LC` a certificate for lists that contain `τ`. If such a list is long, every element that occurs often has slack 0 with all elements (`LC.Ok.freq`).
`LC.Ok.core` combines this with finite checks: the list can be replaced by a list from a small set `S`. -/
namespace BookCrossing
variable {ι : Type}
open PC.Ok (ind ind_pos ind_neg ind_nonneg cnt num cnt_nonneg num_nonneg num_add num_le le_lsum_mem dsum_append)

/-- compatible elements -/
def Cm (F : ι → ι → Int) (x y : ι) : Prop := 2 * F x y ≤ F x x + F y y

/-- minimal lists whose sum over all pairs is not much larger than the lower bound -/
def Low (F : ι → ι → Int) (a l K : Int) (T : List ι) : Prop := IsMinP F T ∧ a * (2 * pairs F T) ≤ l * (T.length * T.length) + K * T.length

theorem IsMinP.replace {F : ι → ι → Int} (sym : ∀ a b, F a b = F b a) {T : List ι} (hT : IsMinP F T) {a : ι} (ha : a ∈ T) (b : ι) :
    lsum (F a) T - F a a ≤ lsum (F b) T - F a b := by
  obtain ⟨L1, L2, rfl⟩ := List.append_of_mem ha
  have h1 := hT (L1 ++ b :: L2) (by simp)
  have h2 := dsum_replace F sym a b L1 L2
  have h3 := dsum_eq_pairs F sym (L1 ++ a :: L2)
  have h4 := dsum_eq_pairs F sym (L1 ++ b :: L2)
  have d : lsum (fun x => F x x) (L1 ++ b :: L2) - F b b = lsum (fun x => F x x) (L1 ++ a :: L2) - F a a := by
    rw [lsum_append, lsum_append]; simp only [lsum]; omega
  omega
theorem IsMinP.comp {F : ι → ι → Int} (sym : ∀ a b, F a b = F b a) {T : List ι} (hT : IsMinP F T) {a b : ι} (ha : a ∈ T) (hb : b ∈ T) : Cm F a b := by
  have h1 := hT.replace sym ha b
  have h2 := hT.replace sym hb a
  rw [sym b a] at h2; unfold Cm; omega
theorem IsMinP.map {F : ι → ι → Int} {σ : ι → ι} (hσ : ∀ x y, F (σ x) (σ y) = F x y) {T : List ι} (hT : IsMinP F T) : IsMinP F (T.map σ) := by
  intro T' hl
  rw [List.length_map] at hl
  have e : pairs F (T.map σ) = pairs F T := by
    rw [pairs_map]
    have : (fun a b => F (σ a) (σ b)) = F := by funext a b; exact hσ a b
    rw [this]
  rw [e]; exact hT T' hl
theorem Low.map {F : ι → ι → Int} {a l K : Int} {σ : ι → ι} (hσ : ∀ x y, F (σ x) (σ y) = F x y) {T : List ι} (hT : Low F a l K T) : Low F a l K (T.map σ) := by
  refine ⟨hT.1.map hσ, ?_⟩
  have e : pairs F (T.map σ) = pairs F T := by
    rw [pairs_map]
    have : (fun a b => F (σ a) (σ b)) = F := by funext a b; exact hσ a b
    rw [this]
  rw [e, List.length_map]; exact hT.2

theorem pairs_mono_mem {F G : ι → ι → Int} : ∀ {T : List ι}, (∀ y, y ∈ T → ∀ z, z ∈ T → F y z ≤ G y z) → pairs F T ≤ pairs G T
  | [], _ => Int.le_refl _
  | x :: T, h => by
    simp only [pairs]
    exact Int.add_le_add (lsum_mono fun z hz => h x (by simp) z (by simp [hz])) (pairs_mono_mem fun y hy z hz => h y (by simp [hy]) z (by simp [hz]))
theorem pairs_append_le {F : ι → ι → Int} (nn : ∀ a b, 0 ≤ F a b) : ∀ L L' : List ι, pairs F L ≤ pairs F (L ++ L')
  | [], L' => pairs_nonneg F nn L'
  | x :: L, L' => by
    simp only [List.cons_append, pairs]
    have h1 := pairs_append_le nn L L'
    have h2 := lsum_nonneg (nn x) L'
    rw [lsum_append]; omega

/-- general facts about the matrix `F` -/
structure Base (F : ι → ι → Int) (s a l : Int) : Prop where
  sym : ∀ x y, F x y = F y x
  nn : ∀ x y, 0 ≤ F x y
  self : ∀ x, F x x ≤ s
  s0 : 0 ≤ s
  a0 : 0 < a
  all : ∀ T : List ι, l * (T.length * T.length) ≤ a * dsum F T

namespace Base
variable {F : ι → ι → Int} {s a l : Int} (h : Base F s a l)

/-- If some list `L` attains the lower bound, then minimal lists are low. -/
theorem low {L : List ι} (h : Base F s a l) (l0 : 0 ≤ l) (hL : 0 < L.length) (hv : a * dsum F L = l * (L.length * L.length)) {T : List ι} (hT : IsMinP F T) :
    Low F a l (l * (2 * L.length + L.length * L.length)) T := by
  refine ⟨hT, ?_⟩
  by_cases hn : T.length = 0
  · have : T = [] := List.eq_nil_of_length_eq_zero hn
    subst this; simp [pairs]
  obtain ⟨k, hk⟩ : ∃ k, k = T.length / L.length + 1 := ⟨_, rfl⟩
  have k1 : T.length ≤ k * L.length := by
    have := Nat.lt_div_mul_add (a := T.length) hL
    rw [hk, Nat.add_mul]; omega
  have k2 : k * L.length ≤ T.length + L.length := by
    have := Nat.div_mul_le_self T.length L.length
    rw [hk, Nat.add_mul]; omega
  have h1 := hT ((rep L k).take T.length) (by rw [List.length_take, length_rep]; omega)
  have h2 := pairs_append_le h.nn ((rep L k).take T.length) ((rep L k).drop T.length)
  rw [List.take_append_drop] at h2
  have h3 := dsum_eq_pairs F h.sym (rep L k)
  have h4 : 0 ≤ lsum (fun x => F x x) (rep L k) := lsum_nonneg (fun x => h.nn x x) _
  rw [dsum_rep] at h3
  have h5 : a * (2 * pairs F T) ≤ a * ((k * k : Int) * dsum F L) := Int.mul_le_mul_of_nonneg_left (by omega) (Int.le_of_lt h.a0)
  have e1 : a * ((k * k : Int) * dsum F L) = (k * k : Int) * (a * dsum F L) := by grind
  have e2 : (k * k : Int) * (l * (L.length * L.length)) = l * (((k * L.length : Nat) : Int) * ((k * L.length : Nat) : Int)) := by rw [Int.natCast_mul]; grind
  rw [e1, hv, e2] at h5
  have k3 : ((k * L.length : Nat) : Int) ≤ T.length + L.length := by omega
  have k4 : (0 : Int) ≤ ((k * L.length : Nat) : Int) := Int.natCast_nonneg _
  generalize ((k * L.length : Nat) : Int) = m at *
  have n0 : (1 : Int) ≤ T.length := by omega
  have L0 : (0 : Int) ≤ L.length := Int.natCast_nonneg _
  generalize (T.length : Int) = n at *
  generalize (L.length : Int) = w at *
  have h6 : m * m ≤ (n + w) * (n + w) := Int.mul_le_mul k3 k3 k4 (by omega)
  have h7 : w * w ≤ w * w * n := by
    have := Int.mul_le_mul_of_nonneg_left n0 (Int.mul_nonneg L0 L0); omega
  have h8 : m * m ≤ n * n + (2 * w + w * w) * n := by
    have e : (n + w) * (n + w) = n * n + 2 * w * n + w * w := by grind
    have e' : (2 * w + w * w) * n = 2 * w * n + w * w * n := by grind
    omega
  have h9 := Int.mul_le_mul_of_nonneg_left h8 l0
  have e3 : l * (n * n + (2 * w + w * w) * n) = l * (n * n) + l * (2 * w + w * w) * n := by grind
  omega

include h
theorem as0 : 0 ≤ a * s := Int.mul_nonneg (Int.le_of_lt h.a0) h.s0
omit h in
theorem lsum_D (x : ι) (T : List ι) : lsum (fun y => a * F x y - l) T = a * lsum (F x) T - l * T.length := by
  have e : lsum (fun y => a * F x y - l) T = lsum (fun y => a * F x y + -l) T := lsum_ext (fun y => by omega) T
  rw [e, lsum_add, lsum_smul, lsum_const, Int.neg_mul]; omega
omit h in
theorem dsum_D (T : List ι) : dsum (fun x y => a * F x y - l) T = a * dsum F T - l * (T.length * T.length) := by
  unfold dsum
  rw [lsum_ext (fun x => lsum_D x T)]
  have e : lsum (fun x => a * lsum (F x) T - l * T.length) T = lsum (fun x => a * lsum (F x) T + -(l * T.length)) T := lsum_ext (fun x => by omega) T
  rw [e, lsum_add, lsum_smul, lsum_const]; grind

theorem tau {K : Int} {T : List ι} (hT : Low F a l K T) : 0 ≤ dsum (fun x y => a * F x y - l) T ∧ dsum (fun x y => a * F x y - l) T ≤ (K + a * s) * T.length := by
  have h1 := dsum_eq_pairs F h.sym T
  have h2 := lsum_mono (L := T) (F := fun x => F x x) (G := fun _ => s) fun x _ => h.self x
  rw [lsum_const] at h2
  have h3 := Int.mul_le_mul_of_nonneg_left h2 (Int.le_of_lt h.a0)
  have h4 := hT.2
  have h5 := h.all T
  rw [dsum_D]
  refine ⟨by omega, ?_⟩
  rw [h1, Int.mul_add, Int.add_mul, Int.mul_assoc a s]; omega

theorem row {K : Int} {T : List ι} (hT : Low F a l K T) {x : ι} (hx : x ∈ T) :
    -(a * s) ≤ lsum (fun y => a * F x y - l) T ∧ lsum (fun y => a * F x y - l) T ≤ K + 2 * (a * s) := by
  have pos : (0 : Int) < T.length := by
    have := List.length_pos_of_mem hx; omega
  have h1 := lsum_mono (L := T) (F := fun _ => lsum (F x) T - s) (G := fun y => lsum (F y) T) fun y _ => by
    have := hT.1.row F h.sym h.nn s h.self hx y; omega
  have h2 := lsum_mono (L := T) (F := fun y => lsum (F y) T) (G := fun _ => lsum (F x) T + s) fun y hy => hT.1.row F h.sym h.nn s h.self hy x
  rw [lsum_const] at h1 h2
  have h3 := h.tau hT
  rw [dsum_D] at h3
  have h5 : lsum (fun y => lsum (F y) T) T = dsum F T := rfl
  rw [h5] at h1 h2
  rw [lsum_D]
  generalize lsum (F x) T = R at *
  generalize dsum F T = S at *
  generalize (T.length : Int) = n at *
  have a1 := Int.mul_le_mul_of_nonneg_left h1 (Int.le_of_lt h.a0)
  have a2 := Int.mul_le_mul_of_nonneg_left h2 (Int.le_of_lt h.a0)
  have e1 : a * ((R - s) * n) = a * R * n - a * s * n := by grind
  have e2 : a * ((R + s) * n) = a * R * n + a * s * n := by grind
  rw [e1] at a1; rw [e2] at a2
  have k1 : (a * R - l * n) * n = a * R * n - l * (n * n) := by grind
  have h3' := h3.2
  rw [Int.add_mul] at h3'
  constructor
  · apply Int.le_of_mul_le_mul_right _ pos
    rw [k1, Int.neg_mul]; omega
  · apply Int.le_of_mul_le_mul_right _ pos
    have e3 : (K + 2 * (a * s)) * n = K * n + 2 * (a * s * n) := by grind
    rw [k1, e3]; omega

omit h in
/-- some element is at least as frequent as the mean over the set `E` of all elements -/
theorem frequent {E : List ι} (hE : ∀ x, x ∈ E) {T : List ι} (hT : 0 < T.length) : ∃ x, (T.length : Int) ≤ E.length * cnt x T := by
  apply Classical.byContradiction; intro hc
  have epos : (0 : Int) < E.length := by
    cases T with
    | nil => simp at hT
    | cons x L => have := List.length_pos_of_mem (hE x); omega
  have h1 := num_le hE (fun _ => True) T E.length (T.length - 1) (by omega) (by omega) fun x _ => by
    apply Classical.byContradiction; intro hc'
    exact hc ⟨x, by omega⟩
  have h2 : num (fun _ : ι => True) T = T.length := by
    unfold num
    rw [lsum_ext (G := fun _ => (1 : Int)) fun x => ind_pos trivial, lsum_const, Int.one_mul]
  rw [h2, Int.mul_comm _ (E.length : Int)] at h1
  have := Int.le_of_mul_le_mul_left h1 epos
  omega
omit h in
theorem mem_of_cnt {x : ι} {T : List ι} (hx : 0 < cnt x T) : x ∈ T := by
  apply Classical.byContradiction; intro hc
  have : cnt x T = 0 := by
    unfold cnt
    rw [lsum_congr (G := fun _ => (0 : Int)) fun y hy => ind_neg fun (e : y = x) => hc (e ▸ hy), lsum_const, Int.zero_mul]
  omega

/-- A certificate for lists without elements of `O` with positive slack on the diagonal: a long low list contains an element of `O`. -/
theorem exists_mem {E : List ι} (hE : ∀ x, x ∈ E) (O : ι → Prop) (Q : ι → ι → Int) (c : Int) (hc : 0 < c) (Qnn : ∀ T, 0 ≤ dsum Q T)
    (hs : ∀ x y, ¬ O x → ¬ O y → Q x y ≤ c * (a * F x y - l)) (hd : ∀ x, ¬ O x → Q x x + 1 ≤ c * (a * F x x - l)) (K : Int) (hK : 0 ≤ K) :
    ∃ N : Nat, ∀ T : List ι, Low F a l K T → N ≤ T.length → ∃ x, x ∈ T ∧ O x := by
  have as0 := h.as0
  have e0 : (0 : Int) ≤ E.length := Int.natCast_nonneg _
  have k0 : 0 ≤ c * (K + a * s) := Int.mul_nonneg (Int.le_of_lt hc) (by omega)
  refine ⟨((E.length * E.length : Int) * (c * (K + a * s)) + 1).toNat, fun T hT hn => ?_⟩
  have p0 := Int.mul_nonneg (Int.mul_nonneg e0 e0) k0
  apply Classical.byContradiction; intro hcon
  have hO : ∀ x, x ∈ T → ¬ O x := fun x hx ho => hcon ⟨x, hx, ho⟩
  have npos : (0 : Int) < T.length := by omega
  obtain ⟨x, hx⟩ := frequent hE (T := T) (by omega)
  have cpos : 0 < cnt x T := by
    apply Classical.byContradiction; intro hc'
    have := cnt_nonneg x T
    have : cnt x T = 0 := by omega
    rw [this, Int.mul_zero] at hx; omega
  have hxT := mem_of_cnt cpos
  -- the sum of the slacks
  have h1 : cnt x T * cnt x T ≤ dsum (fun y z => c * (a * F y z - l) - Q y z) T := by
    unfold cnt
    rw [← lsum_mul]
    apply lsum_mono; intro y hy
    apply lsum_mono; intro z hz
    have h0 := hs y z (hO y hy) (hO z hz)
    show _ ≤ c * (a * F y z - l) - Q y z
    by_cases c1 : y = x
    · by_cases c2 : z = x
      · rw [ind_pos c1, ind_pos c2, c1, c2]
        have := hd x (hO x hxT); omega
      · rw [ind_neg c2]; omega
    · rw [ind_neg c1]; omega
  have h2 : dsum (fun y z => c * (a * F y z - l) - Q y z) T = c * dsum (fun y z => a * F y z - l) T + (-1) * dsum Q T := by
    rw [← dsum_smul, ← dsum_smul, ← dsum_add]
    unfold dsum; apply lsum_ext; intro y; apply lsum_ext; intro z
    show c * (a * F y z - l) - Q y z = c * (a * F y z - l) + -1 * Q y z
    omega
  have h3 := Qnn T
  have h4 := Int.mul_le_mul_of_nonneg_left (h.tau hT).2 (Int.le_of_lt hc)
  rw [h2] at h1
  have h5 : cnt x T * cnt x T ≤ c * (K + a * s) * T.length := by rw [Int.mul_assoc]; omega
  have hn' : (E.length * E.length : Int) * (c * (K + a * s)) + 1 ≤ T.length := by omega
  generalize cnt x T = m at *
  generalize (T.length : Int) = n at *
  generalize (E.length : Int) = e at *
  generalize c * (K + a * s) = k at *
  have h6 : n * n ≤ (e * m) * (e * m) := Int.mul_le_mul hx hx (Int.le_of_lt npos) (Int.mul_nonneg e0 (Int.le_of_lt cpos))
  have h7 := Int.mul_le_mul_of_nonneg_left h5 (Int.mul_nonneg e0 e0)
  have e1 : (e * m) * (e * m) = e * e * (m * m) := by grind
  have e2 : e * e * (k * n) = e * e * k * n := by grind
  have h8 := Int.mul_le_mul_of_nonneg_right hn' (Int.le_of_lt npos)
  rw [Int.add_mul] at h8
  omega
end Base

/-! ### A certificate that uses the condition of first order for one element -/
/-- `F` is the matrix of the crossings, `Q` a positive semidefinite matrix, `U` the multiplier of the condition for `τ`; the other numbers are the scale and bounds. -/
structure LC (ι : Type) where
  F : ι → ι → Int
  Q : ι → ι → Int
  U : ι → Int
  τ : ι
  (s a l κ w u v Pm : Int)
namespace LC
variable (C : LC ι)
def D (x y : ι) : Int := C.a * C.F x y - C.l
def V (x : ι) : Int := C.D C.τ x
/-- slack of a pair -/
def sl (x y : ι) : Int := C.κ * (C.w * C.D x y + (C.V x * C.U y + C.U x * C.V y)) - C.Q x y

structure Ok : Prop where
  base : Base C.F C.s C.a C.l
  κ0 : 0 < C.κ
  w0 : 0 ≤ C.w
  Qsym : ∀ x y, C.Q x y = C.Q y x
  Qnn : ∀ T, 0 ≤ dsum C.Q T
  hU : ∀ x, -C.u ≤ C.U x ∧ C.U x ≤ C.u
  hV : ∀ x, -C.v ≤ C.V x ∧ C.V x ≤ C.v
  V0 : ∀ x, C.V x ≠ 0
  Vτ : 1 ≤ C.V C.τ
  slack : ∀ x y, Cm C.F C.τ x → Cm C.F C.τ y → Cm C.F x y → 0 ≤ C.sl x y
  hPm : ∀ x, C.Q x x ≤ C.Pm
  Pm0 : 0 ≤ C.Pm

variable {C}
namespace Ok
variable (h : C.Ok)
include h
theorem slsym (x y : ι) : C.sl x y = C.sl y x := by
  unfold sl D; rw [h.base.sym x y, h.Qsym x y, Int.mul_comm (C.U x) (C.V y), Int.mul_comm (C.V x) (C.U y), Int.add_comm (C.U y * C.V x)]
/-- the squares in the row of an element -/
theorem rowQ (T : List ι) (y : ι) (k : Nat) : 0 ≤ dsum C.Q T + 2 * (k * lsum (C.Q y) T) + k * k * C.Q y y := by
  have h1 := h.Qnn (List.replicate k y ++ T)
  rw [dsum_append C.Q h.Qsym, lsum_repl] at h1
  have e : dsum C.Q (List.replicate k y) = k * k * C.Q y y := by unfold dsum; rw [lsum_repl, lsum_repl]; grind
  rw [e] at h1; omega
omit h in
theorem lsum_sl (y : ι) (T : List ι) : lsum (C.sl y) T = C.κ * (C.w * lsum (C.D y) T + (C.V y * lsum C.U T + C.U y * lsum C.V T)) - lsum (C.Q y) T := by
  have e : lsum (C.sl y) T = lsum (fun z => C.κ * (C.w * C.D y z + (C.V y * C.U z + C.U y * C.V z)) + (-1) * C.Q y z) T := lsum_ext (fun z => by unfold sl; omega) T
  rw [e, lsum_add, lsum_smul, lsum_smul, lsum_add, lsum_add, lsum_smul, lsum_smul, lsum_smul]; omega
omit h in
theorem dsum_sl (T : List ι) : dsum C.sl T = C.κ * (C.w * dsum C.D T + 2 * (lsum C.V T * lsum C.U T)) - dsum C.Q T := by
  have e : dsum C.sl T = lsum (fun y => C.κ * (C.w * lsum (C.D y) T + (lsum C.U T * C.V y + lsum C.V T * C.U y)) + (-1) * lsum (C.Q y) T) T := by
    unfold dsum; apply lsum_ext; intro y; rw [lsum_sl]; grind
  rw [e, lsum_add, lsum_smul, lsum_smul, lsum_add, lsum_add, lsum_smul, lsum_smul, lsum_smul]
  unfold dsum
  generalize lsum C.U T = G; generalize lsum C.V T = V'; grind

/-- In a long low list that contains `τ`, an element that occurs often has slack 0 with all elements. -/
theorem freq (K : Int) (hK : 0 ≤ K) (e : Nat) : ∃ N : Nat, ∀ T : List ι, Low C.F C.a C.l K T → C.τ ∈ T → N ≤ T.length →
    ∀ x, x ∈ T → (T.length : Int) ≤ e * cnt x T → ∀ y, y ∈ T → C.sl x y ≤ 0 := by
  -- constants
  have as0 := h.base.as0; have κ0 := h.κ0; have w0 := h.w0; have P0 := h.Pm0
  have u0 : 0 ≤ C.u := by have := h.hU C.τ; omega
  have v0 : 0 ≤ C.v := by have := h.hV C.τ; omega
  have e0 : (0 : Int) ≤ e := Int.natCast_nonneg _
  obtain ⟨K1, hK1⟩ : ∃ K1, K1 = K + 2 * (C.a * C.s) := ⟨_, rfl⟩
  have K10 : 0 ≤ K1 := by omega
  obtain ⟨H, hH⟩ : ∃ H, H = (e : Int) * (C.v + 1) := ⟨_, rfl⟩
  have H0 : 0 ≤ H := by rw [hH]; exact Int.mul_nonneg e0 (by omega)
  obtain ⟨c1, hc1⟩ : ∃ c1, c1 = C.κ * (C.w * K1 + C.u * K1) := ⟨_, rfl⟩
  have c10 : 0 ≤ c1 := by rw [hc1]; exact Int.mul_nonneg (Int.le_of_lt κ0) (Int.add_nonneg (Int.mul_nonneg w0 K10) (Int.mul_nonneg u0 K10))
  obtain ⟨K2, hK2⟩ : ∃ K2, K2 = C.κ * (C.w * (K + C.a * C.s) + 2 * (K1 * C.u)) := ⟨_, rfl⟩
  have K20 : 0 ≤ K2 := by
    rw [hK2]; exact Int.mul_nonneg (Int.le_of_lt κ0) (Int.add_nonneg (Int.mul_nonneg w0 (by omega)) (by have := Int.mul_nonneg K10 u0; omega))
  have HK := Int.mul_nonneg H0 K20
  have HP := Int.mul_nonneg H0 P0
  have HC := Int.mul_nonneg H0 c10
  obtain ⟨d2, hd2⟩ : ∃ d2 : Nat, (d2 : Int) = 2 * (H * C.Pm) + 1 := ⟨(2 * (H * C.Pm) + 1).toNat, by omega⟩
  have n3 : 0 ≤ (d2 : Int) * (2 * (H * K2) + 1) := Int.mul_nonneg (Int.natCast_nonneg _) (by omega)
  refine ⟨(K1 + 1 + 4 * (H * c1) + d2 * (2 * (H * K2) + 1)).toNat, fun T hT hτ hn x hx hf y hy => ?_⟩
  have hn' : K1 + 1 + 4 * (H * c1) + d2 * (2 * (H * K2) + 1) ≤ (T.length : Int) := by omega
  -- all elements are compatible
  have comp : ∀ x, x ∈ T → ∀ y, y ∈ T → 0 ≤ C.sl x y := fun x hx y hy =>
    h.slack x y (hT.1.comp h.base.sym hτ hx) (hT.1.comp h.base.sym hτ hy) (hT.1.comp h.base.sym hx hy)
  apply Classical.byContradiction; intro hcon
  -- the sums
  have f1 : 0 ≤ dsum C.D T ∧ dsum C.D T ≤ (K + C.a * C.s) * T.length := h.base.tau hT
  have f2 : ∀ y, y ∈ T → -K1 ≤ lsum (C.D y) T ∧ lsum (C.D y) T ≤ K1 := fun y hy => by
    have r : -(C.a * C.s) ≤ lsum (C.D y) T ∧ lsum (C.D y) T ≤ K + 2 * (C.a * C.s) := h.base.row hT hy
    omega
  have f3 : -K1 ≤ lsum C.V T ∧ lsum C.V T ≤ K1 := f2 C.τ hτ
  have f4 := lsum_abs_le (T := T) (g := C.U) (B := C.u) fun x _ => h.hU x
  -- the squares
  have q1 : dsum C.Q T ≤ K2 * T.length := by
    have g1 : 0 ≤ dsum C.sl T := by
      have := lsum_mono (L := T) (F := fun _ => 0) (G := fun x => lsum (C.sl x) T) fun x hx => by
        have := lsum_mono (L := T) (F := fun _ => 0) (G := C.sl x) fun y hy => comp x hx y hy
        rw [lsum_const] at this; omega
      rw [lsum_const] at this; unfold dsum; omega
    rw [dsum_sl] at g1
    have g2 := (mul_abs_le f3.1 f3.2 f4.1 f4.2).2
    have g3 := Int.mul_le_mul_of_nonneg_left f1.2 w0
    have g4 := Int.mul_le_mul_of_nonneg_left (show C.w * dsum C.D T + 2 * (lsum C.V T * lsum C.U T) ≤ C.w * ((K + C.a * C.s) * T.length) + 2 * (K1 * (T.length * C.u)) by omega) (Int.le_of_lt κ0)
    have g5 : K2 * T.length = C.κ * (C.w * ((K + C.a * C.s) * T.length) + 2 * (K1 * (T.length * C.u))) := by rw [hK2]; grind
    omega
  -- the number of copies
  obtain ⟨k, hk⟩ : ∃ k : Nat, k = T.length / d2 := ⟨_, rfl⟩
  have d2pos : 0 < d2 := by omega
  have k1 : (d2 : Int) * k ≤ T.length := by
    have := Nat.mul_div_le T.length d2
    rw [← hk] at this; exact_mod_cast this
  have k2 : 2 * (H * K2) + 1 ≤ k := by
    have a1 : d2 * (2 * (H * K2) + 1).toNat ≤ T.length := by
      have b1 : ((d2 * (2 * (H * K2) + 1).toNat : Nat) : Int) ≤ (T.length : Nat) := by
        rw [Int.natCast_mul, Int.toNat_of_nonneg (by omega)]; omega
      exact Int.ofNat_le.mp b1
    have a2 := (Nat.le_div_iff_mul_le d2pos).mpr (by rw [Nat.mul_comm]; exact a1)
    rw [← hk] at a2; omega
  have kpos : (0 : Int) < k := by omega
  obtain ⟨M2, hM2⟩ : ∃ M2, M2 = K2 * T.length + k * k * C.Pm := ⟨_, rfl⟩
  have q2 : ∀ z, -(2 * (k * lsum (C.Q z) T)) ≤ M2 := fun z => by
    have r1 := h.rowQ T z k
    have r2 := Int.mul_le_mul_of_nonneg_left (h.hPm z) (Int.mul_nonneg (Int.le_of_lt kpos) (Int.le_of_lt kpos))
    omega
  obtain ⟨G, hG⟩ : ∃ G, G = lsum C.U T := ⟨_, rfl⟩
  -- the terms that are bounded
  have c2 : ∀ z, z ∈ T → C.κ * (C.w * lsum (C.D z) T + C.U z * lsum C.V T) ≤ c1 := fun z hz => by
    rw [hc1]
    apply Int.mul_le_mul_of_nonneg_left _ (Int.le_of_lt κ0)
    have g1 := Int.mul_le_mul_of_nonneg_left (f2 z hz).2 w0
    have g2 := (mul_abs_le (h.hU z).1 (h.hU z).2 f3.1 f3.2).2
    omega
  have row : ∀ z, lsum (C.sl z) T = C.κ * (C.w * lsum (C.D z) T + C.U z * lsum C.V T) + C.κ * (C.V z * G) - lsum (C.Q z) T := fun z => by
    rw [lsum_sl, ← hG]; grind
  have pos : ∀ z, z ∈ T → 0 ≤ lsum (C.sl z) T := fun z hz => by
    have := lsum_mono (L := T) (F := fun _ => 0) (G := C.sl z) fun y hy => comp z hz y hy
    rw [lsum_const] at this; omega
  -- a lower bound for `V z * G`
  have b1 : ∀ z, z ∈ T → -(2 * (k * c1) + M2) ≤ 2 * (k * (C.κ * (C.V z * G))) := fun z hz => by
    have g1 := pos z hz
    rw [row z] at g1
    have g2 := Int.mul_le_mul_of_nonneg_left (show lsum (C.Q z) T - c1 ≤ C.κ * (C.V z * G) by have := c2 z hz; omega) (Int.le_of_lt kpos)
    rw [Int.mul_sub] at g2
    have := q2 z; omega
  have M20 : 0 ≤ M2 := by
    rw [hM2]; exact Int.add_nonneg (Int.mul_nonneg K20 (Int.natCast_nonneg _)) (Int.mul_nonneg (Int.mul_nonneg (Int.le_of_lt kpos) (Int.le_of_lt kpos)) P0)
  have kc := Int.mul_nonneg (Int.le_of_lt kpos) c10
  have kκ := Int.mul_nonneg (Int.le_of_lt kpos) (Int.le_of_lt κ0)
  -- an element with negative `V`
  have neg : ∃ z, z ∈ T ∧ C.V z ≤ -1 := by
    apply Classical.byContradiction; intro hc
    have := lsum_mono (L := T) (F := fun _ => 1) (G := C.V) fun z hz => by
      have := h.V0 z
      apply Classical.byContradiction; intro hc'
      exact hc ⟨z, hz, by omega⟩
    rw [lsum_const] at this; omega
  have b2 : ∀ z, 2 * (k * (C.κ * (C.V z * G))) ≤ C.v * (2 * (k * c1) + M2) := fun z => by
    have hv := h.hV z
    rcases Int.le_total 0 G with g0 | g0
    · obtain ⟨z0, hz0, c0⟩ := neg
      have g1 := b1 z0 hz0
      have p := Int.mul_nonneg kκ g0
      have g2 := Int.mul_le_mul_of_nonneg_right c0 p
      have e1 : (k : Int) * (C.κ * (C.V z0 * G)) = C.V z0 * (k * C.κ * G) := by grind
      rw [e1] at g1
      have g3 : 2 * (k * C.κ * G) ≤ 2 * (k * c1) + M2 := by omega
      have g4 := Int.mul_le_mul_of_nonneg_left g3 v0
      have g5 := Int.mul_le_mul_of_nonneg_right hv.2 p
      have e2 : (k : Int) * (C.κ * (C.V z * G)) = C.V z * (k * C.κ * G) := by grind
      have e3 : C.v * (2 * (k * C.κ * G)) = 2 * (C.v * (k * C.κ * G)) := by grind
      rw [e2]; omega
    · have g1 := b1 C.τ hτ
      have p := Int.mul_nonneg kκ (show 0 ≤ -G by omega)
      have g2 := Int.mul_le_mul_of_nonneg_right h.Vτ p
      have e1 : (k : Int) * (C.κ * (C.V C.τ * G)) = -(C.V C.τ * (k * C.κ * -G)) := by grind
      rw [e1] at g1
      have g3 : 2 * (k * C.κ * -G) ≤ 2 * (k * c1) + M2 := by omega
      have g4 := Int.mul_le_mul_of_nonneg_left g3 v0
      have g5 := Int.mul_le_mul_of_nonneg_right (show -C.V z ≤ C.v by omega) p
      have e2 : (k : Int) * (C.κ * (C.V z * G)) = -C.V z * (k * C.κ * -G) := by grind
      have e3 : C.v * (2 * (k * C.κ * -G)) = 2 * (C.v * (k * C.κ * -G)) := by grind
      rw [e2]; omega
  -- the row of `y`
  have r1 : cnt x T ≤ lsum (C.sl y) T := by
    apply lsum_mono; intro t ht
    by_cases c : t = x
    · rw [ind_pos c, c, h.slsym y x]; omega
    · rw [ind_neg c]; exact comp y hy t ht
  rw [row y] at r1
  have r2 := Int.mul_le_mul_of_nonneg_left (show cnt x T ≤ c1 + C.κ * (C.V y * G) - lsum (C.Q y) T by have := c2 y hy; omega) (Int.le_of_lt kpos)
  have r3 : 2 * (k * cnt x T) ≤ (C.v + 1) * (2 * (k * c1) + M2) := by
    have e1 : (k : Int) * (c1 + C.κ * (C.V y * G) - lsum (C.Q y) T) = k * c1 + k * (C.κ * (C.V y * G)) - k * lsum (C.Q y) T := by grind
    have e2 : (C.v + 1) * (2 * (k * c1) + M2) = C.v * (2 * (k * c1) + M2) + (2 * (k * c1) + M2) := by grind
    have := b2 y; have := q2 y
    rw [e1] at r2; rw [e2]; omega
  have r4 := Int.mul_le_mul_of_nonneg_left hf (Int.le_of_lt kpos)
  have r5 := Int.mul_le_mul_of_nonneg_left r3 e0
  have t1 := Int.mul_le_mul_of_nonneg_left (show 4 * (H * c1) ≤ (T.length : Int) by omega) (Int.le_of_lt kpos)
  have t2 := Int.mul_le_mul_of_nonneg_left k2 (Int.natCast_nonneg T.length)
  have t3 := Int.mul_le_mul_of_nonneg_left k1 (Int.le_of_lt kpos)
  rw [hd2] at t3
  have npos : (0 : Int) < T.length := by omega
  generalize cnt x T = m at *
  generalize (T.length : Int) = n at *
  have s1 : (e : Int) * (2 * (k * m)) = 2 * (k * (e * m)) := by grind
  have s2 : (e : Int) * ((C.v + 1) * (2 * (k * c1) + M2)) = 2 * (k * (H * c1)) + H * K2 * n + k * k * (H * C.Pm) := by rw [hH, hM2]; grind
  have s3 : (k : Int) * (4 * (H * c1)) = 4 * (k * (H * c1)) := by grind
  have s4 : n * (2 * (H * K2) + 1) = 2 * (H * K2 * n) + n := by grind
  have s5 : (k : Int) * ((2 * (H * C.Pm) + 1) * k) = 2 * (k * k * (H * C.Pm)) + k * k := by grind
  have s6 : n * (k : Int) = k * n := Int.mul_comm _ _
  have s7 := Int.mul_pos kpos kpos
  have s8 := Int.mul_pos kpos npos
  rw [s1, s2] at r5; rw [s3] at t1; rw [s4, s6] at t2; rw [s5] at t3
  omega
end Ok

/-- finite facts about the elements with slack 0 -/
structure Short (C : LC ι) (E S : List ι) : Prop where
  hE : ∀ x, x ∈ E
  /-- an element with slack 0 with itself belongs to one of two sets -/
  sets : ∃ A B : ι → Prop, (∀ x, Cm C.F C.τ x → C.sl x x ≤ 0 → A x ∨ B x) ∧
    -- a better lower bound for lists from the first set
    (∃ c0 μ : Int, 0 < c0 ∧ 0 ≤ μ ∧ 100 * (c0 * C.l) < 81 * (C.a * μ) ∧ ∀ T, μ * (num A T * num A T) ≤ c0 * dsum C.F T) ∧
    -- the elements that have slack 0 with an element of the second set can be replaced
    ∀ x, B x → ∃ ρ : ι → ι, ∀ y, Cm C.F C.τ y → Cm C.F x y → C.sl x y ≤ 0 → ρ y ∈ S ∧ ∀ z, Cm C.F C.τ z → Cm C.F x z → C.sl x z ≤ 0 → C.F (ρ y) (ρ z) ≤ C.F y z

/-- A long low list that contains `τ` can be replaced by a list from `S`. -/
theorem Ok.core (h : C.Ok) {E S : List ι} (hs : Short C E S) (K : Int) (hK : 0 ≤ K) : ∃ N : Nat, ∀ T : List ι, Low C.F C.a C.l K T → C.τ ∈ T → N ≤ T.length →
    ∃ T' : List ι, T'.length = T.length ∧ (∀ t, t ∈ T' → t ∈ S) ∧ pairs C.F T' ≤ pairs C.F T := by
  obtain ⟨A, B, hd, ⟨c0, μ, c00, μ0, hμ, hf⟩, hr⟩ := hs.sets
  obtain ⟨N, hN⟩ := h.freq K hK (10 * E.length)
  have as0 := h.base.as0
  have k0 : 0 ≤ 100 * (c0 * (K + C.a * C.s)) := by have := Int.mul_nonneg (Int.le_of_lt c00) (show 0 ≤ K + C.a * C.s by omega); omega
  refine ⟨N + (100 * (c0 * (K + C.a * C.s)) + 1).toNat, fun T hT hτ hn => ?_⟩
  have h1 := hN T hT hτ (by omega)
  have npos : (0 : Int) < T.length := by omega
  by_cases hB : ∃ x, x ∈ T ∧ B x ∧ (T.length : Int) ≤ (10 * E.length : Nat) * cnt x T
  · obtain ⟨x, hx, bx, fx⟩ := hB
    obtain ⟨ρ, hρ⟩ := hr x bx
    have g : ∀ y, y ∈ T → Cm C.F C.τ y ∧ Cm C.F x y ∧ C.sl x y ≤ 0 := fun y hy => ⟨hT.1.comp h.base.sym hτ hy, hT.1.comp h.base.sym hx hy, h1 x hx fx y hy⟩
    refine ⟨T.map ρ, List.length_map _, fun t ht => ?_, ?_⟩
    · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp ht
      obtain ⟨g1, g2, g3⟩ := g y hy
      exact (hρ y g1 g2 g3).1
    · rw [pairs_map]
      apply pairs_mono_mem; intro y hy z hz
      obtain ⟨g1, g2, g3⟩ := g y hy
      obtain ⟨g4, g5, g6⟩ := g z hz
      exact (hρ y g1 g2 g3).2 z g4 g5 g6
  · -- otherwise almost all elements belong to the first set
    exfalso
    have e0 : (0 : Int) ≤ E.length := Int.natCast_nonneg _
    have epos : (0 : Int) < E.length := by have := List.length_pos_of_mem (hs.hE C.τ); omega
    have a1 := num_le hs.hE (fun x => ¬ ((T.length : Int) ≤ (10 * E.length : Nat) * cnt x T)) T (10 * E.length : Nat) T.length (Int.natCast_nonneg _) (Int.le_of_lt npos) fun x hx => by omega
    have a2 : 10 * num (fun x => ¬ ((T.length : Int) ≤ (10 * E.length : Nat) * cnt x T)) T ≤ T.length := by
      apply Int.le_of_mul_le_mul_left _ epos
      have e1 : ((10 * E.length : Nat) : Int) * num (fun x => ¬ ((T.length : Int) ≤ (10 * E.length : Nat) * cnt x T)) T = E.length * (10 * num (fun x => ¬ ((T.length : Int) ≤ (10 * E.length : Nat) * cnt x T)) T) := by
        rw [Int.natCast_mul]; grind
      rw [Int.mul_comm (E.length : Int) (T.length : Int)]; omega
    have a3 := num_add (fun x => (T.length : Int) ≤ (10 * E.length : Nat) * cnt x T) T
    have a4 : num (fun x => (T.length : Int) ≤ (10 * E.length : Nat) * cnt x T) T ≤ num A T := by
      apply lsum_mono; intro y hy
      by_cases c : (T.length : Int) ≤ (10 * E.length : Nat) * cnt y T
      · rw [ind_pos c]
        have g1 := h1 y hy c y hy
        rcases hd y (hT.1.comp h.base.sym hτ hy) g1 with g2 | g2
        · rw [ind_pos g2]; exact Int.le_refl _
        · exact absurd ⟨y, hy, g2, c⟩ hB
      · rw [ind_neg c]; exact ind_nonneg _
    have a5 : 9 * (T.length : Int) ≤ 10 * num A T := by omega
    have a6 := hf T
    have a7 := (h.base.tau hT).2
    rw [Base.dsum_D] at a7
    have hn' : 100 * (c0 * (K + C.a * C.s)) + 1 ≤ (T.length : Int) := by omega
    clear a1 a2 a3 a4 hN h1 hB
    generalize num A T = m at *
    generalize dsum C.F T = Z at *
    generalize (T.length : Int) = n at *
    generalize K + C.a * C.s = k at *
    have b1 : 81 * (n * n) ≤ 100 * (m * m) := by
      have := Int.mul_le_mul a5 a5 (by omega) (by omega)
      have e1 : 9 * n * (9 * n) = 81 * (n * n) := by grind
      have e2 : 10 * m * (10 * m) = 100 * (m * m) := by grind
      omega
    have aμ := Int.mul_nonneg (Int.le_of_lt h.base.a0) μ0
    have b2 := Int.mul_le_mul_of_nonneg_left b1 aμ
    have b3 := Int.mul_le_mul_of_nonneg_left a6 (Int.le_of_lt h.base.a0)
    have b4 := Int.mul_le_mul_of_nonneg_left (show C.a * Z ≤ C.l * (n * n) + k * n by omega) (Int.le_of_lt c00)
    have b5 := Int.mul_le_mul_of_nonneg_right (show 100 * (c0 * C.l) + 1 ≤ 81 * (C.a * μ) by omega) (mul_self_nonneg n)
    have b6 := Int.mul_le_mul_of_nonneg_right hn' (Int.le_of_lt npos)
    have e1 : C.a * μ * (81 * (n * n)) = 81 * (C.a * μ) * (n * n) := by grind
    have e2 : C.a * μ * (100 * (m * m)) = 100 * (C.a * (μ * (m * m))) := by grind
    have e3 : C.a * (c0 * Z) = c0 * (C.a * Z) := by grind
    have e4 : c0 * (C.l * (n * n) + k * n) = c0 * C.l * (n * n) + c0 * k * n := by grind
    have e5 : (100 * (c0 * C.l) + 1) * (n * n) = 100 * (c0 * C.l * (n * n)) + n * n := by grind
    have e6 : (100 * (c0 * k) + 1) * n = 100 * (c0 * k * n) + n := by grind
    rw [e1, e2] at b2; rw [e3] at b3; rw [e4] at b4; rw [e5] at b5; rw [e6] at b6
    omega
/-- Every long list can be replaced by a list from `S`. The set `O` consists of the images of `τ` under symmetries; for lists without such an element there is a second certificate `Q₁` with positive slack on the diagonal.
The list `L` shows that the lower bound is attained. -/
theorem Ok.core_all (h : C.Ok) {E S : List ι} (hs : Short C E S) (l0 : 0 ≤ C.l) {L : List ι} (hL : 0 < L.length) (hv : C.a * dsum C.F L = C.l * (L.length * L.length))
    (O : ι → Prop) (ho : ∀ x, O x → ∃ σ : ι → ι, (∀ x y, C.F (σ x) (σ y) = C.F x y) ∧ σ x = C.τ)
    (Q₁ : ι → ι → Int) (c : Int) (hc : 0 < c) (Qnn : ∀ T, 0 ≤ dsum Q₁ T) (h1 : ∀ x y, ¬ O x → ¬ O y → Q₁ x y ≤ c * (C.a * C.F x y - C.l)) (h2 : ∀ x, ¬ O x → Q₁ x x + 1 ≤ c * (C.a * C.F x x - C.l)) :
    ∃ N : Nat, ∀ T : List ι, N ≤ T.length → ∃ T' : List ι, T'.length = T.length ∧ (∀ t, t ∈ T' → t ∈ S) ∧ pairs C.F T' ≤ pairs C.F T := by
  have hK : 0 ≤ C.l * (2 * L.length + L.length * L.length) := Int.mul_nonneg l0 (Int.add_nonneg (by omega) (Int.mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)))
  obtain ⟨N₁, hN₁⟩ := h.base.exists_mem hs.hE O Q₁ c hc Qnn h1 h2 _ hK
  obtain ⟨N₂, hN₂⟩ := h.core hs _ hK
  refine ⟨N₁ + N₂, fun T hn => ?_⟩
  obtain ⟨T₁, e₁, m₁⟩ := exists_isMinP C.F h.base.nn T
  have low := h.base.low l0 hL hv m₁
  obtain ⟨x, hx, hxO⟩ := hN₁ T₁ low (by omega)
  obtain ⟨σ, hσ, e⟩ := ho x hxO
  obtain ⟨T', e₂, hT', hp⟩ := hN₂ (T₁.map σ) (low.map hσ) (by rw [← e]; exact List.mem_map_of_mem hx) (by rw [List.length_map]; omega)
  refine ⟨T', by rw [e₂, List.length_map, e₁], hT', Int.le_trans hp ?_⟩
  have e₃ : pairs C.F (T₁.map σ) = pairs C.F T₁ := by
    rw [pairs_map]
    have : (fun a b => C.F (σ a) (σ b)) = C.F := by funext a b; exact hσ a b
    rw [this]
  rw [e₃]; exact m₁ T e₁.symm
end LC

/-! ### Quadratic forms on a part of the elements -/
/-- `∑ d u v` over the entries of three lists; missing entries count as 0 -/
def form : List Nat → List Int → List Int → Int
  | [], _, _ => 0
  | d :: ds, u, v => d * (u.headD 0 * v.headD 0) + form ds u.tail v.tail
theorem form_nil : ∀ (ds : List Nat) (v : List Int), form ds [] v = 0 ∧ form ds v [] = 0
  | [], _ => ⟨rfl, rfl⟩
  | d :: ds, v => by
    have h := form_nil ds v.tail
    constructor
    · show (d : Int) * (0 * v.headD 0) + form ds [] v.tail = 0
      rw [h.1, Int.zero_mul, Int.mul_zero]; rfl
    · show (d : Int) * (v.headD 0 * 0) + form ds v.tail [] = 0
      rw [h.2, Int.mul_zero, Int.mul_zero]; rfl
theorem dsum_form (T : List ι) : ∀ (ds : List Nat) (w : ι → List Int), 0 ≤ dsum (fun x y => form ds (w x) (w y)) T
  | [], w => by simp only [form]; rw [dsum_const]; simp
  | d :: ds, w => by
    simp only [form]
    rw [dsum_add (fun x y => (d : Int) * ((w x).headD 0 * (w y).headD 0)) (fun x y => form ds (w x).tail (w y).tail)]
    exact Int.add_nonneg (dsum_sq d (fun x => (w x).headD 0) T) (dsum_form T ds fun x => (w x).tail)
/-- If `F ≥ μ + ∑ d u v` on `A`, then the sum over all pairs is at least `μ` times the square of the number of elements in `A`. -/
theorem num_form {F : ι → ι → Int} (nn : ∀ x y, 0 ≤ F x y) (c0 : Int) (hc : 0 ≤ c0) (μ : Int) (ds : List Nat) (w : ι → List Int) (A : ι → Prop) (h0 : ∀ x, ¬ A x → w x = [])
    (h : ∀ x y, A x → A y → μ + form ds (w x) (w y) ≤ c0 * F x y) (T : List ι) : μ * (num A T * num A T) ≤ c0 * dsum F T := by
  have h1 : dsum (fun x y => μ * (ind (A x) * ind (A y)) + form ds (w x) (w y)) T ≤ dsum (fun x y => c0 * F x y) T := by
    apply dsum_mono; intro x _ y _
    have p := Int.mul_nonneg hc (nn x y)
    by_cases hx : A x
    · by_cases hy : A y
      · rw [ind_pos hx, ind_pos hy]; have := h x y hx hy; omega
      · rw [ind_neg hy, h0 y hy, (form_nil ds (w x)).2]; omega
    · rw [ind_neg hx, h0 x hx, (form_nil ds (w y)).1]; omega
  rw [dsum_add (fun x y => μ * (ind (A x) * ind (A y))) (fun x y => form ds (w x) (w y)), dsum_smul, dsum_smul] at h1
  have h2 := dsum_form T ds w
  have h3 : dsum (fun x y => ind (A x) * ind (A y)) T = num A T * num A T := lsum_mul _ _ T
  rw [h3] at h1; omega
end BookCrossing
