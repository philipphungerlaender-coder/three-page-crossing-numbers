import BookCrossing.Check.Second
import BookCrossing.Check.Drawing
/-! Lists with the least sum over all pairs of elements.

A certificate with pair weights proves a lower bound for all lists. Here it is used a second time: in a long list with the least sum over all pairs there is an optimal type
such that all elements of the list have slack 0 with it. -/
namespace BookCrossing
variable {ι : Type}

/-! ### Lists with the least sum over all pairs -/
section
variable (F : ι → ι → Int)
/-- no list of the same length has a smaller sum over all pairs -/
def IsMinP (T : List ι) : Prop := ∀ T' : List ι, T'.length = T.length → pairs F T ≤ pairs F T'

theorem pairs_nonneg (h : ∀ a b, 0 ≤ F a b) : ∀ L : List ι, 0 ≤ pairs F L
  | [] => Int.le_refl _
  | a :: L => Int.add_nonneg (lsum_nonneg (h a) L) (pairs_nonneg h L)

theorem exists_isMinP (h : ∀ a b, 0 ≤ F a b) (T : List ι) : ∃ T' : List ι, T'.length = T.length ∧ IsMinP F T' := by
  have key : ∀ N : Nat, ∀ T : List ι, (pairs F T).toNat ≤ N → ∃ T' : List ι, T'.length = T.length ∧ IsMinP F T' := by
    intro N
    induction N with
    | zero =>
      intro T hT
      refine ⟨T, rfl, fun T' _ => ?_⟩
      have := pairs_nonneg F h T'; omega
    | succ N ih =>
      intro T hT
      by_cases c : IsMinP F T
      · exact ⟨T, rfl, c⟩
      · have : ∃ T' : List ι, T'.length = T.length ∧ pairs F T' < pairs F T := Classical.byContradiction fun hn =>
          c fun T' hl => Int.not_lt.mp fun hlt => hn ⟨T', hl, hlt⟩
        obtain ⟨T', hl, hlt⟩ := this
        have h0 := pairs_nonneg F h T'
        obtain ⟨T'', h1, h2⟩ := ih T' (by omega)
        exact ⟨T'', h1.trans hl, h2⟩
  exact key _ T (Nat.le_refl _)

/-- the row sums of the elements of a minimal list are nearly equal -/
theorem IsMinP.row (sym : ∀ a b, F a b = F b a) {T : List ι} (nn : ∀ a b, 0 ≤ F a b) (s : Int) (hs : ∀ a, F a a ≤ s) (hT : IsMinP F T) {a : ι} (ha : a ∈ T) (b : ι) :
    lsum (F a) T ≤ lsum (F b) T + s := by
  obtain ⟨L1, L2, rfl⟩ := List.append_of_mem ha
  have h1 := hT (L1 ++ b :: L2) (by simp)
  have h2 := dsum_replace F sym a b L1 L2
  have h3 := dsum_eq_pairs F sym (L1 ++ a :: L2)
  have h4 := dsum_eq_pairs F sym (L1 ++ b :: L2)
  have d : lsum (fun x => F x x) (L1 ++ b :: L2) - F b b = lsum (fun x => F x x) (L1 ++ a :: L2) - F a a := by
    rw [lsum_append, lsum_append]; simp only [lsum]; omega
  have := nn a b; have := hs a
  omega
end

/-! ### Lists with multiplicities -/
/-- every element `t` of the list repeated `m t` times -/
def blow (m : ι → Nat) (T : List ι) : List ι := T.flatMap fun t => List.replicate (m t) t
theorem lsum_repl (G : ι → Int) (x : ι) : ∀ w : Nat, lsum G (List.replicate w x) = w * G x
  | 0 => by simp [lsum]
  | w + 1 => by simp only [List.replicate_succ, lsum, lsum_repl G x w, Int.natCast_add]; grind
theorem lsum_blow (m : ι → Nat) (G : ι → Int) : ∀ T : List ι, lsum G (blow m T) = lsum (fun t => (m t : Int) * G t) T
  | [] => rfl
  | t :: T => by
    show lsum G (List.replicate (m t) t ++ blow m T) = _
    rw [lsum_append, lsum_repl, lsum_blow m G T]; rfl
theorem dsum_blow (m : ι → Nat) (F : ι → ι → Int) (T : List ι) : dsum F (blow m T) = dsum (fun x y => (m x : Int) * ((m y : Int) * F x y)) T := by
  unfold dsum
  rw [lsum_blow]
  apply lsum_ext; intro x
  rw [lsum_blow, ← lsum_smul]

/-! ### Certificates with pair weights -/
/-- `F` is the matrix of the crossings, `P x y ≤ M (w x + w y - ∑ e g x g y) (a F x y - l)` the inequality, `O` the set of optimal types; the other numbers are bounds. -/
structure PC (ι : Type) where
  F : ι → ι → Int
  P : ι → ι → Int
  w : ι → Int
  Gs : List (Nat × (ι → Int))
  O : ι → Prop
  (s a l M w0 wm B Pm Qb : Int)
namespace PC
variable (C : PC ι)
def D (x y : ι) : Int := C.a * C.F x y - C.l
def W (x y : ι) : Int := C.w x + C.w y - gsum C.Gs x y
/-- slack of a pair -/
def sl (x y : ι) : Int := C.M * (C.W x y * C.D x y) - C.P x y

structure Ok : Prop where
  sym : ∀ x y, C.F x y = C.F y x
  nn : ∀ x y, 0 ≤ C.F x y
  self : ∀ x, C.F x x ≤ C.s
  s0 : 0 ≤ C.s
  a0 : 0 < C.a
  M0 : 0 < C.M
  B0 : 0 < C.B
  hw : ∀ x, 0 ≤ C.w x ∧ C.w x ≤ C.wm
  hB : ∀ p, p ∈ C.Gs → ∀ x, -C.B ≤ p.2 x ∧ p.2 x ≤ C.B
  all : ∀ T : List ι, C.l * (T.length * T.length) ≤ C.a * dsum C.F T
  Psym : ∀ x y, C.P x y = C.P y x
  Pnn : ∀ T, 0 ≤ dsum C.P T
  slack : ∀ x y, C.P x y ≤ C.M * (C.W x y * C.D x y)
  w0le : 0 ≤ C.w0 ∧ C.w0 ≤ C.wm
  opt : ∀ x, C.O x → C.w x = C.w0 ∧ ∀ y, gsum C.Gs y x = 0
  diag : ∀ x, ¬ C.O x → C.P x x + 1 ≤ C.M * (C.W x x * C.D x x)
  hPm : ∀ x, C.P x x ≤ C.Pm
  Pm0 : 0 ≤ C.Pm
  hQb : ∀ x y, (C.w y - C.w0 - gsum C.Gs x y) * C.D x y ≤ C.Qb
  Qb0 : 0 ≤ C.Qb

/-- bound for the double sum of the slacks, divided by the length and by `M` -/
def KA : Int := C.a * C.s * (4 * C.wm + 5 * (esum C.Gs * (C.B * C.B)))

variable {C}
theorem gsum_symm : ∀ (Gs : List (Nat × (ι → Int))) (x y : ι), gsum Gs x y = gsum Gs y x
  | [], _, _ => rfl
  | p :: L, x, y => by simp only [gsum]; rw [gsum_symm L x y, Int.mul_comm (p.2 x)]
namespace Ok
variable (h : C.Ok)
include h
theorem Dsym (x y : ι) : C.D x y = C.D y x := by unfold D; rw [h.sym x y]
omit h in
theorem Wsym (x y : ι) : C.W x y = C.W y x := by unfold W; rw [gsum_symm C.Gs x y]; omega
theorem slsym (x y : ι) : C.sl x y = C.sl y x := by unfold sl; rw [h.Dsym x y, Wsym x y, h.Psym x y]
theorem sl0 (x y : ι) : 0 ≤ C.sl x y := by have := h.slack x y; unfold sl; omega
omit h in
theorem lsum_D (x : ι) (T : List ι) : lsum (C.D x) T = C.a * lsum (C.F x) T - C.l * T.length := by
  have e : lsum (C.D x) T = lsum (fun y => C.a * C.F x y + -C.l) T := lsum_ext (fun y => by unfold D; omega) T
  rw [e, lsum_add, lsum_smul, lsum_const, Int.neg_mul]; omega
omit h in
theorem dsum_D (T : List ι) : dsum C.D T = C.a * dsum C.F T - C.l * (T.length * T.length) := by
  unfold dsum
  rw [lsum_ext (fun x => lsum_D x T)]
  have e : lsum (fun x => C.a * lsum (C.F x) T - C.l * T.length) T = lsum (fun x => C.a * lsum (C.F x) T + -(C.l * T.length)) T := lsum_ext (fun x => by omega) T
  rw [e, lsum_add, lsum_smul, lsum_const]; grind
/-- the matrix `a F - l` is copositive -/
theorem copos (m : ι → Nat) (T : List ι) : 0 ≤ dsum (fun x y => (m x : Int) * ((m y : Int) * C.D x y)) T := by
  rw [← dsum_blow, dsum_D]; have := h.all (blow m T); omega

/-- the sum over all pairs is not larger than the bound -/
def Small (C : PC ι) (T : List ι) : Prop := IsMinP C.F T ∧ C.a * (2 * pairs C.F T) ≤ C.l * (T.length * T.length)

theorem as0 : 0 ≤ C.a * C.s := Int.mul_nonneg (Int.le_of_lt h.a0) h.s0
theorem tau {T : List ι} (hT : Small C T) : dsum C.D T ≤ C.a * C.s * T.length := by
  have h1 := dsum_eq_pairs C.F h.sym T
  have h2 := lsum_mono (L := T) (F := fun x => C.F x x) (G := fun _ => C.s) fun x _ => h.self x
  rw [lsum_const] at h2
  have h3 := Int.mul_le_mul_of_nonneg_left h2 (Int.le_of_lt h.a0)
  have h4 := hT.2
  rw [dsum_D, h1, Int.mul_add, Int.mul_assoc C.a C.s]; omega
theorem row {T : List ι} (hT : Small C T) {x : ι} (hx : x ∈ T) : -(C.a * C.s) ≤ lsum (C.D x) T ∧ lsum (C.D x) T ≤ 2 * (C.a * C.s) := by
  have pos : (0 : Int) < T.length := by
    have := List.length_pos_of_mem hx; omega
  have h1 := lsum_mono (L := T) (F := fun _ => lsum (C.F x) T - C.s) (G := fun y => lsum (C.F y) T) fun y _ => by
    have := hT.1.row C.F h.sym h.nn C.s h.self hx y; omega
  have h2 := lsum_mono (L := T) (F := fun y => lsum (C.F y) T) (G := fun _ => lsum (C.F x) T + C.s) fun y hy => hT.1.row C.F h.sym h.nn C.s h.self hy x
  rw [lsum_const] at h1 h2
  have h3 := h.tau hT
  have h4 : 0 ≤ dsum C.D T := by rw [dsum_D]; have := h.all T; omega
  rw [dsum_D] at h3 h4
  have h5 : lsum (fun y => lsum (C.F y) T) T = dsum C.F T := rfl
  rw [h5] at h1 h2
  rw [lsum_D]
  generalize lsum (C.F x) T = R at *
  generalize dsum C.F T = S at *
  generalize (T.length : Int) = n at *
  have a1 := Int.mul_le_mul_of_nonneg_left h1 (Int.le_of_lt h.a0)
  have a2 := Int.mul_le_mul_of_nonneg_left h2 (Int.le_of_lt h.a0)
  have e1 : C.a * ((R - C.s) * n) = C.a * R * n - C.a * C.s * n := by grind
  have e2 : C.a * ((R + C.s) * n) = C.a * R * n + C.a * C.s * n := by grind
  rw [e1] at a1; rw [e2] at a2
  have k1 : (C.a * R - C.l * n) * n = C.a * R * n - C.l * (n * n) := by grind
  constructor
  · apply Int.le_of_mul_le_mul_right _ pos
    rw [k1, Int.neg_mul]; omega
  · apply Int.le_of_mul_le_mul_right _ pos
    have e3 : 2 * (C.a * C.s) * n = 2 * (C.a * C.s * n) := by grind
    rw [k1, e3]; omega

/-- terms of second order -/
theorem second {T : List ι} (hT : Small C T) {g : ι → Int} (hg : ∀ x, -C.B ≤ g x ∧ g x ≤ C.B) :
    -(5 * (C.a * C.s) * (C.B * C.B) * T.length) ≤ dsum (fun x y => g x * (g y * C.D x y)) T := by
  have h1 := h.copos (fun x => (C.B + g x).toNat) T
  have e : dsum (fun x y => (((C.B + g x).toNat : Nat) : Int) * ((((C.B + g y).toNat : Nat) : Int) * C.D x y)) T = dsum (fun x y => (C.B + g x) * ((C.B + g y) * C.D x y)) T := by
    unfold dsum; apply lsum_ext; intro x; apply lsum_ext; intro y
    show (((C.B + g x).toNat : Nat) : Int) * ((((C.B + g y).toNat : Nat) : Int) * C.D x y) = (C.B + g x) * ((C.B + g y) * C.D x y)
    rw [Int.toNat_of_nonneg (by have := hg x; omega), Int.toNat_of_nonneg (by have := hg y; omega)]
  rw [e, dsum_shift C.D h.Dsym] at h1
  have h2 := h.tau hT
  have h3 := lsum_abs_le (T := T) (g := fun x => g x * lsum (C.D x) T) (B := C.B * (2 * (C.a * C.s))) fun x hx => by
    have r := h.row hT hx
    have := h.as0
    exact mul_abs_le (hg x).1 (hg x).2 (by omega) r.2
  have hB2 : 0 ≤ C.B * C.B := mul_self_nonneg _
  have h4 := Int.mul_le_mul_of_nonneg_left h2 hB2
  have h5 := Int.mul_le_mul_of_nonneg_left h3.2 (show 0 ≤ 2 * C.B by have := h.B0; omega)
  generalize dsum (fun x y => g x * (g y * C.D x y)) T = Q at *
  generalize lsum (fun x => g x * lsum (C.D x) T) T = L at *
  generalize dsum C.D T = S at *
  generalize (T.length : Int) = n at *
  have e1 : C.B * C.B * (C.a * C.s * n) = C.a * C.s * (C.B * C.B) * n := by grind
  have e2 : 2 * C.B * (n * (C.B * (2 * (C.a * C.s)))) = 4 * (C.a * C.s * (C.B * C.B) * n) := by grind
  have e3 : 5 * (C.a * C.s) * (C.B * C.B) * n = 5 * (C.a * C.s * (C.B * C.B) * n) := by grind
  rw [e1] at h4; rw [e2] at h5; rw [e3]
  omega
theorem second_all {T : List ι} (hT : Small C T) : ∀ Gs : List (Nat × (ι → Int)), (∀ p, p ∈ Gs → ∀ x, -C.B ≤ p.2 x ∧ p.2 x ≤ C.B) →
    -(esum Gs * (5 * (C.a * C.s) * (C.B * C.B) * T.length)) ≤ dsum (fun x y => gsum Gs x y * C.D x y) T
  | [], _ => by simp only [gsum, esum, Int.zero_mul]; rw [dsum_const]; simp
  | p :: L, hL => by
    have ih := second_all hT L fun q hq => hL q (by simp [hq])
    have h1 := Int.mul_le_mul_of_nonneg_left (h.second hT (hL p (by simp))) (Int.natCast_nonneg p.1)
    have e : dsum (fun x y => gsum (p :: L) x y * C.D x y) T = p.1 * dsum (fun x y => p.2 x * (p.2 y * C.D x y)) T + dsum (fun x y => gsum L x y * C.D x y) T := by
      rw [← dsum_smul, ← dsum_add]
      unfold dsum; apply lsum_ext; intro x; apply lsum_ext; intro y; simp only [gsum]; grind
    rw [e]; simp only [esum]
    rw [Int.add_mul]
    have e2 : (p.1 : Int) * -(5 * (C.a * C.s) * (C.B * C.B) * T.length) = -(p.1 * (5 * (C.a * C.s) * (C.B * C.B) * T.length)) := Int.mul_neg _ _
    rw [e2] at h1; omega

/-- total weighted sum -/
theorem total {T : List ι} (hT : Small C T) : dsum (fun x y => C.W x y * C.D x y) T ≤ C.KA * T.length := by
  have e : dsum (fun x y => C.W x y * C.D x y) T = dsum (fun x y => C.w x * C.D x y) T + (dsum (fun x y => C.w y * C.D x y) T + (-1) * dsum (fun x y => gsum C.Gs x y * C.D x y) T) := by
    rw [← dsum_smul, ← dsum_add, ← dsum_add]
    unfold dsum; apply lsum_ext; intro x; apply lsum_ext; intro y; unfold W; grind
  have f2 : dsum (fun x y => C.w y * C.D x y) T = dsum (fun x y => C.w x * C.D x y) T := by
    unfold dsum
    rw [lsum_comm (fun x y => C.w y * C.D x y) T T]
    apply lsum_ext; intro y; apply lsum_ext; intro x; rw [h.Dsym x y]
  have f1 : dsum (fun x y => C.w x * C.D x y) T ≤ C.wm * (2 * (C.a * C.s)) * T.length := by
    have := lsum_mono (L := T) (F := fun x => lsum (fun y => C.w x * C.D x y) T) (G := fun _ => C.wm * (2 * (C.a * C.s))) fun x hx => by
      rw [lsum_smul]
      have r := (h.row hT hx).2
      have hw := h.hw x
      have a0 := h.as0
      exact Int.le_trans (Int.mul_le_mul_of_nonneg_left r hw.1) (Int.mul_le_mul_of_nonneg_right hw.2 (by omega))
    rw [lsum_const] at this; exact this
  have f3 := h.second_all hT C.Gs h.hB
  rw [e, f2]
  have k : C.KA * T.length = 2 * (C.wm * (2 * (C.a * C.s)) * T.length) + esum C.Gs * (5 * (C.a * C.s) * (C.B * C.B) * T.length) := by unfold KA; grind
  rw [k]; omega

omit h in
theorem dsum_sl (T : List ι) : dsum C.sl T = C.M * dsum (fun x y => C.W x y * C.D x y) T + (-1) * dsum C.P T := by
  rw [← dsum_smul, ← dsum_smul, ← dsum_add]
  unfold dsum; apply lsum_ext; intro x; apply lsum_ext; intro y
  show C.sl x y = C.M * (C.W x y * C.D x y) + (-1) * C.P x y
  unfold sl; omega
theorem sums {T : List ι} (hT : Small C T) : dsum C.sl T ≤ C.M * C.KA * T.length ∧ dsum C.P T ≤ C.M * C.KA * T.length := by
  have h1 := Int.mul_le_mul_of_nonneg_left (h.total hT) (Int.le_of_lt h.M0)
  have h2 := dsum_sl (C := C) T
  have h3 := h.Pnn T
  have h4 : 0 ≤ dsum C.sl T := dsum_nonneg _ h.sl0 T
  rw [← Int.mul_assoc] at h1
  omega

/-! ### Counting -/
omit h in
theorem le_lsum_mem {F : ι → Int} (hF : ∀ a, 0 ≤ F a) : ∀ {L : List ι} {x : ι}, x ∈ L → F x ≤ lsum F L
  | [], _, hx => by simp at hx
  | a :: L, x, hx => by
    have h1 := hF a
    have h2 := lsum_nonneg hF L
    simp only [lsum]
    rcases List.mem_cons.mp hx with e | e
    · subst e; omega
    · have := le_lsum_mem hF e; omega
omit h in
theorem dsum_append (F : ι → ι → Int) (sym : ∀ a b, F a b = F b a) (L L' : List ι) : dsum F (L ++ L') = dsum F L + 2 * lsum (fun x => lsum (F x) L') L + dsum F L' := by
  have e : lsum (fun x => lsum (F x) L) L' = lsum (fun x => lsum (F x) L') L := by
    rw [lsum_comm F L L']; apply lsum_ext; intro x; apply lsum_ext; intro y; exact sym y x
  unfold dsum
  rw [lsum_append, lsum_ext (fun x => lsum_append (F x) L L') L, lsum_ext (fun x => lsum_append (F x) L L') L', lsum_add, lsum_add, e]; omega

open Classical in
/-- 1 or 0 -/
noncomputable def ind (p : Prop) : Int := if p then 1 else 0
omit h in
theorem ind_pos {p : Prop} (hp : p) : ind p = 1 := ite_eq_left hp
omit h in
theorem ind_neg {p : Prop} (hp : ¬ p) : ind p = 0 := ite_eq_right hp
omit h in
theorem ind_nonneg (p : Prop) : 0 ≤ ind p := by
  by_cases c : p
  · rw [ind_pos c]; decide
  · rw [ind_neg c]; decide
/-- number of elements that are equal to `x` -/
noncomputable def cnt (x : ι) (T : List ι) : Int := lsum (fun y => ind (y = x)) T
/-- number of elements with a property -/
noncomputable def num (p : ι → Prop) (T : List ι) : Int := lsum (fun y => ind (p y)) T
omit h in
theorem cnt_nonneg (x : ι) (T : List ι) : 0 ≤ cnt x T := lsum_nonneg (fun y => ind_nonneg (y = x)) T
omit h in
theorem num_nonneg (p : ι → Prop) (T : List ι) : 0 ≤ num p T := lsum_nonneg (fun y => ind_nonneg (p y)) T
omit h in
theorem num_add (p : ι → Prop) (T : List ι) : num p T + num (fun x => ¬ p x) T = T.length := by
  unfold num
  rw [← lsum_add, lsum_ext (G := fun _ => (1 : Int)) fun x => ?_, lsum_const, Int.one_mul]
  show ind (p x) + ind (¬ p x) = 1
  by_cases c : p x
  · rw [ind_pos c, ind_neg (fun h => h c)]; rfl
  · rw [ind_neg c, ind_pos c]; rfl
omit h in
/-- If `E` contains all elements, then `d num p ≤ |E| b`, as soon as `d cnt x ≤ b` for all `x` with the property. -/
theorem num_le {E : List ι} (hE : ∀ x, x ∈ E) (p : ι → Prop) (T : List ι) (d b : Int) (hd : 0 ≤ d) (hb : 0 ≤ b) (H : ∀ x, p x → d * cnt x T ≤ b) : d * num p T ≤ b * E.length := by
  have h1 : num p T ≤ lsum (fun x => lsum (fun y => ind (p x) * ind (y = x)) T) E := by
    rw [lsum_comm]
    apply lsum_mono; intro y _
    have := le_lsum_mem (F := fun x => ind (p x) * ind (y = x)) (fun x => Int.mul_nonneg (ind_nonneg _) (ind_nonneg _)) (hE y)
    have e : ind (p y) * ind (y = y) = ind (p y) := by rw [ind_pos (rfl : y = y), Int.mul_one]
    rw [e] at this; exact this
  have h2 : lsum (fun x => d * lsum (fun y => ind (p x) * ind (y = x)) T) E ≤ lsum (fun _ => b) E := by
    apply lsum_mono; intro x _
    rw [lsum_smul]
    by_cases c : p x
    · rw [ind_pos c, Int.one_mul]; exact H x c
    · rw [ind_neg c, Int.zero_mul, Int.mul_zero]; exact hb
  rw [lsum_smul, lsum_const] at h2
  exact Int.le_trans (Int.mul_le_mul_of_nonneg_left h1 hd) h2

/-- a type with positive slack to itself occurs rarely -/
theorem cnt_sq (x : ι) (hx : ¬ C.O x) (T : List ι) : cnt x T * cnt x T ≤ dsum C.sl T := by
  unfold cnt
  rw [← lsum_mul]
  apply lsum_mono; intro y _
  apply lsum_mono; intro z _
  have h0 := h.sl0 y z
  by_cases c : y = x
  · by_cases c' : z = x
    · rw [ind_pos c, ind_pos c', c, c']
      have := h.diag x hx
      unfold sl; omega
    · rw [ind_neg c']; omega
  · rw [ind_neg c]; omega

/-- weighted row sum of an element -/
theorem rowW {T : List ι} (hT : Small C T) {y : ι} (hy : y ∈ T) : lsum (fun t => C.W y t * C.D y t) T ≤ 2 * C.wm * (2 * (C.a * C.s)) + C.Qb * num (fun x => ¬ C.O x) T := by
  have h1 : lsum (fun t => C.W y t * C.D y t) T ≤ lsum (fun t => (C.w y + C.w0) * C.D y t + C.Qb * ind (¬ C.O t)) T := by
    apply lsum_mono; intro t _
    have e : C.W y t * C.D y t = (C.w y + C.w0) * C.D y t + (C.w t - C.w0 - gsum C.Gs y t) * C.D y t := by unfold W; grind
    rw [e]
    by_cases c : C.O t
    · obtain ⟨c1, c2⟩ := h.opt t c
      rw [ind_neg (fun h => h c), c1, c2 y]
      have : (C.w0 - C.w0 - 0) * C.D y t = 0 := by rw [Int.sub_self]; simp
      rw [this]; omega
    · rw [ind_pos c]
      have := h.hQb y t
      omega
  rw [lsum_add, lsum_smul, lsum_smul] at h1
  have r := (h.row hT hy).2
  have w1 := h.hw y
  have w2 := h.w0le
  have a0 := h.as0
  have h2 := Int.mul_le_mul_of_nonneg_left r (show 0 ≤ C.w y + C.w0 by omega)
  have h3 := Int.mul_le_mul_of_nonneg_right (show C.w y + C.w0 ≤ 2 * C.wm by omega) (show 0 ≤ 2 * (C.a * C.s) by omega)
  have e : num (fun x => ¬ C.O x) T = lsum (fun t => ind (¬ C.O t)) T := rfl
  rw [e]; omega

/-- the squares in the row of an element -/
theorem rowP (T : List ι) (y : ι) (k : Nat) : 0 ≤ dsum C.P T + 2 * (k * lsum (C.P y) T) + k * k * C.P y y := by
  have h1 := h.Pnn (List.replicate k y ++ T)
  rw [dsum_append C.P h.Psym, lsum_repl] at h1
  have e : dsum C.P (List.replicate k y) = k * k * C.P y y := by unfold dsum; rw [lsum_repl, lsum_repl]; grind
  rw [e] at h1; omega

theorem KA0 : 0 ≤ C.KA := by
  have w := h.w0le
  have e := Int.mul_nonneg (esum_nonneg C.Gs) (mul_self_nonneg C.B)
  exact Int.mul_nonneg h.as0 (by omega)

/-- In a long list with the least sum over all pairs there is an optimal type that has slack 0 with all elements. -/
theorem stable {E : List ι} (hE : ∀ x, x ∈ E) : ∃ N : Nat, ∀ T : List ι, Small C T → N ≤ T.length → ∃ x, C.O x ∧ ∀ y, y ∈ T → C.sl x y ≤ 0 := by
  -- constants
  have M0 := h.M0; have as0 := h.as0; have Q0 := h.Qb0; have P0 := h.Pm0; have w0 := h.w0le
  have K0 : 0 ≤ C.M * C.KA := Int.mul_nonneg (Int.le_of_lt M0) h.KA0
  have e0 : (0 : Int) ≤ E.length := Int.natCast_nonneg _
  have q0 : 0 ≤ E.length * (C.M * C.Qb) := Int.mul_nonneg e0 (Int.mul_nonneg (Int.le_of_lt M0) Q0)
  have w1 : 0 ≤ E.length * (C.M * (2 * C.wm * (2 * (C.a * C.s)))) := Int.mul_nonneg e0 (Int.mul_nonneg (Int.le_of_lt M0) (Int.mul_nonneg (by omega) (by omega)))
  have p0 : 0 ≤ E.length * C.Pm := Int.mul_nonneg e0 P0
  have k0 : 0 ≤ E.length * (C.M * C.KA) := Int.mul_nonneg e0 K0
  obtain ⟨K, hK⟩ : ∃ K, K = C.M * C.KA := ⟨_, rfl⟩
  obtain ⟨d1, hd1⟩ : ∃ d1, d1 = 8 * (E.length * (C.M * C.Qb)) + 2 := ⟨_, rfl⟩
  obtain ⟨d, hd⟩ : ∃ d, d = E.length * d1 := ⟨_, rfl⟩
  obtain ⟨d2, hd2⟩ : ∃ d2 : Nat, (d2 : Int) = 4 * (E.length * C.Pm) + 1 := ⟨(4 * (E.length * C.Pm) + 1).toNat, by omega⟩
  have dn : 0 ≤ d := by rw [hd]; exact Int.mul_nonneg e0 (by omega)
  have n1 : 0 ≤ d * d * K := Int.mul_nonneg (mul_self_nonneg d) (by omega)
  have n3 : 0 ≤ (d2 : Int) * (8 * (E.length * K) + 1) := Int.mul_nonneg (Int.natCast_nonneg _) (by rw [hK]; omega)
  refine ⟨(d * d * K + 1 + 16 * (E.length * (C.M * (2 * C.wm * (2 * (C.a * C.s))))) + d2 * (8 * (E.length * K) + 1)).toNat, fun T hT hn => ?_⟩
  have hn' : d * d * K + 1 + 16 * (E.length * (C.M * (2 * C.wm * (2 * (C.a * C.s))))) + d2 * (8 * (E.length * K) + 1) ≤ (T.length : Int) := by omega
  obtain ⟨n, hN⟩ : ∃ n : Int, n = T.length := ⟨_, rfl⟩
  rw [← hN] at hn'
  have npos : 0 < n := by omega
  have hs := h.sums hT
  rw [← hK, ← hN] at hs
  -- only few elements are not optimal
  have c1 : ∀ x, ¬ C.O x → d * cnt x T ≤ n := by
    intro x hx
    apply Classical.byContradiction; intro hc
    have a1 := h.cnt_sq x hx T
    have a2 := cnt_nonneg x T
    have a3 := Int.mul_le_mul_of_nonneg_left (Int.le_trans a1 hs.1) (mul_self_nonneg d)
    have a4 : n * n < d * cnt x T * (d * cnt x T) := by
      have b1 := Int.mul_lt_mul_of_pos_left (show n < d * cnt x T by omega) npos
      have b2 := Int.mul_le_mul_of_nonneg_right (show n ≤ d * cnt x T by omega) (show 0 ≤ d * cnt x T by omega)
      omega
    have a5 : d * d * (cnt x T * cnt x T) = d * cnt x T * (d * cnt x T) := by grind
    have a6 : d * d * (K * n) = d * d * K * n := by grind
    have a7 := Int.mul_le_mul_of_nonneg_right (show d * d * K ≤ n by omega) (Int.le_of_lt npos)
    omega
  have v0 := num_nonneg (fun x => ¬ C.O x) T
  obtain ⟨v, hv⟩ : ∃ v, v = num (fun x => ¬ C.O x) T := ⟨_, rfl⟩
  have epos : (0 : Int) < E.length := by
    cases T with
    | nil => exfalso; rw [hN] at npos; exact absurd npos (by simp)
    | cons x L => have := List.length_pos_of_mem (hE x); omega
  have c2 : d1 * v ≤ n := by
    have a1 := num_le hE (fun x => ¬ C.O x) T d n dn (Int.le_of_lt npos) c1
    rw [← hv, hd] at a1
    have a2 : (E.length : Int) * (d1 * v) ≤ E.length * n := by
      have b1 : (E.length : Int) * d1 * v = E.length * (d1 * v) := Int.mul_assoc _ _ _
      have b2 : n * (E.length : Int) = E.length * n := Int.mul_comm _ _
      omega
    exact Int.le_of_mul_le_mul_left a2 epos
  have c3 : 8 * (E.length * (C.M * C.Qb)) * v + 2 * v ≤ n := by
    have : d1 * v = 8 * (E.length * (C.M * C.Qb)) * v + 2 * v := by rw [hd1, Int.add_mul]
    omega
  rw [← hv] at v0
  have qv := Int.mul_nonneg (show 0 ≤ 8 * (E.length * (C.M * C.Qb)) by omega) v0
  -- an optimal type that occurs often
  have c4 : ∃ x, C.O x ∧ n ≤ 2 * (E.length * cnt x T) := by
    apply Classical.byContradiction; intro hc
    have a1 := num_le hE C.O T (2 * E.length) (n - 1) (by omega) (by omega) fun x hx => by
      apply Classical.byContradiction; intro hc'
      exact hc ⟨x, hx, by have : 2 * (E.length : Int) * cnt x T = 2 * (E.length * cnt x T) := Int.mul_assoc _ _ _; omega⟩
    have a2 := num_add C.O T
    have a3 : (E.length : Int) * (2 * num C.O T) ≤ E.length * (n - 1) := by
      have b1 : 2 * (E.length : Int) * num C.O T = E.length * (2 * num C.O T) := by grind
      have b2 : (n - 1) * (E.length : Int) = E.length * (n - 1) := Int.mul_comm _ _
      omega
    have a4 := Int.le_of_mul_le_mul_left a3 epos
    omega
  obtain ⟨x, hx, c5⟩ := c4
  refine ⟨x, hx, fun y hy => ?_⟩
  apply Classical.byContradiction; intro hc
  -- the row of `y`
  have r1 : cnt x T ≤ lsum (C.sl y) T := by
    apply lsum_mono; intro t _
    by_cases c : t = x
    · rw [ind_pos c, c, h.slsym y x]; omega
    · rw [ind_neg c]; exact h.sl0 y t
  have r2 : lsum (C.sl y) T = C.M * lsum (fun t => C.W y t * C.D y t) T + (-1) * lsum (C.P y) T := by
    rw [← lsum_smul, ← lsum_smul, ← lsum_add]
    apply lsum_ext; intro t
    show C.sl y t = C.M * (C.W y t * C.D y t) + (-1) * C.P y t
    unfold sl; omega
  have r3 := Int.mul_le_mul_of_nonneg_left (h.rowW hT hy) (Int.le_of_lt M0)
  rw [← hv] at r3
  -- the number of copies of `y`
  obtain ⟨k, hk⟩ : ∃ k : Nat, k = T.length / d2 := ⟨_, rfl⟩
  have d2pos : 0 < d2 := by omega
  have k1 : (d2 : Int) * k ≤ n := by
    have := Nat.mul_div_le T.length d2
    rw [← hk] at this
    rw [hN]; exact_mod_cast this
  have k2 : 8 * (E.length * K) + 1 ≤ k := by
    have a1 : d2 * (8 * (E.length * K) + 1).toNat ≤ T.length := by
      have b1 : ((d2 * (8 * (E.length * K) + 1).toNat : Nat) : Int) ≤ (T.length : Nat) := by
        rw [Int.natCast_mul, Int.toNat_of_nonneg (by rw [hK]; omega)]; omega
      exact Int.ofNat_le.mp b1
    have a2 := (Nat.le_div_iff_mul_le d2pos).mpr (by rw [Nat.mul_comm]; exact a1)
    rw [← hk] at a2; omega
  have r4 := h.rowP T y k
  have pm := h.hPm y
  obtain ⟨p, hp⟩ : ∃ p, p = lsum (C.P y) T := ⟨_, rfl⟩
  obtain ⟨c, hc0⟩ : ∃ c, c = cnt x T := ⟨_, rfl⟩
  rw [← hp] at r2 r4
  rw [← hc0] at r1 c5
  obtain ⟨W, hW⟩ : ∃ W, W = C.M * (2 * C.wm * (2 * (C.a * C.s))) := ⟨_, rfl⟩
  rw [← hW] at hn' w1
  have r5 : c ≤ W + C.M * C.Qb * v - p := by
    have : C.M * (2 * C.wm * (2 * (C.a * C.s)) + C.Qb * v) = W + C.M * C.Qb * v := by rw [hW]; grind
    omega
  have kpos : (0 : Int) < k := by rw [hK] at k2; omega
  -- `k n ≤ 2 k e c`
  have z1 := Int.mul_le_mul_of_nonneg_left c5 (Int.le_of_lt kpos)
  have z2 := Int.mul_le_mul_of_nonneg_left r5 (Int.mul_nonneg (Int.le_of_lt kpos) e0)
  have z3 := Int.mul_le_mul_of_nonneg_left c3 (Int.le_of_lt kpos)
  have z4 := Int.mul_le_mul_of_nonneg_left (show 16 * (E.length * W) ≤ n by omega) (Int.le_of_lt kpos)
  have z5 := Int.mul_le_mul_of_nonneg_left k2 (Int.le_of_lt npos)
  have z6 := Int.mul_le_mul_of_nonneg_left k1 (Int.le_of_lt kpos)
  have z7 := Int.mul_le_mul_of_nonneg_left pm (Int.mul_nonneg (Int.le_of_lt kpos) (Int.le_of_lt kpos))
  have z8 := Int.mul_le_mul_of_nonneg_left (show 0 ≤ K * n + 2 * (k * p) + k * k * C.Pm by omega) e0
  have z9 := Int.mul_nonneg (Int.mul_nonneg (Int.le_of_lt kpos) (Int.le_of_lt kpos)) (show (0 : Int) ≤ 1 by decide)
  rw [hd2] at z6
  have f1 : (k : Int) * (2 * (E.length * c)) = 2 * (k * E.length * c) := by grind
  have f2 : (k : Int) * E.length * (W + C.M * C.Qb * v - p) = k * E.length * W + k * (E.length * (C.M * C.Qb)) * v - E.length * (k * p) := by grind
  have f3 : (k : Int) * (8 * (E.length * (C.M * C.Qb)) * v + 2 * v) = 8 * (k * (E.length * (C.M * C.Qb)) * v) + 2 * (k * v) := by grind
  have f4 : (k : Int) * (16 * (E.length * W)) = 16 * (k * E.length * W) := by grind
  have f5 : n * (8 * (E.length * K) + 1) = 8 * (E.length * (K * n)) + n := by grind
  have f6 : (k : Int) * ((4 * (E.length * C.Pm) + 1) * k) = 4 * (E.length * (k * k * C.Pm)) + k * k * 1 := by grind
  have f8 : (E.length : Int) * (K * n + 2 * (k * p) + k * k * C.Pm) = E.length * (K * n) + 2 * (E.length * (k * p)) + E.length * (k * k * C.Pm) := by grind
  have f9 : n * (k : Int) = k * n := Int.mul_comm _ _
  have z10 := Int.mul_nonneg (Int.le_of_lt kpos) v0
  rw [f1] at z1; rw [f2] at z2; rw [f3] at z3; rw [f4] at z4; rw [f5, f9] at z5; rw [f6] at z6; rw [f8] at z8
  have pos := Int.mul_pos kpos npos
  omega
end Ok
end PC
end BookCrossing
