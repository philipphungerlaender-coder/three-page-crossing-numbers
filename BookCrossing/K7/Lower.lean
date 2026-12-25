import BookCrossing.Check.Minimal
import BookCrossing.Check.Drawing
import BookCrossing.K7.Facts
import BookCrossing.K7.Check1_00
import BookCrossing.K7.Check1_01
import BookCrossing.K7.Check1_02
import BookCrossing.K7.Check1_03
import BookCrossing.K7.Check1_04
import BookCrossing.K7.Check1_05
import BookCrossing.K7.Check1_06
import BookCrossing.K7.Check1_11
import BookCrossing.K7.Check1_12
import BookCrossing.K7.Check1_13
import BookCrossing.K7.Check1_14
import BookCrossing.K7.Check1_15
import BookCrossing.K7.Check1_16
import BookCrossing.K7.Check1_22
import BookCrossing.K7.Check1_23
import BookCrossing.K7.Check1_24
import BookCrossing.K7.Check1_25
import BookCrossing.K7.Check1_26
import BookCrossing.K7.Check1_33
import BookCrossing.K7.Check1_34
import BookCrossing.K7.Check1_35
import BookCrossing.K7.Check1_36
import BookCrossing.K7.Check1_44
import BookCrossing.K7.Check1_45
import BookCrossing.K7.Check1_46
import BookCrossing.K7.Check1_55
import BookCrossing.K7.Check1_56
import BookCrossing.K7.Check1_66
import BookCrossing.K7.Check2_00
import BookCrossing.K7.Check2_01
import BookCrossing.K7.Check2_02
import BookCrossing.K7.Check2_03
import BookCrossing.K7.Check2_04
import BookCrossing.K7.Check2_05
import BookCrossing.K7.Check2_06
import BookCrossing.K7.Check2_11
import BookCrossing.K7.Check2_12
import BookCrossing.K7.Check2_13
import BookCrossing.K7.Check2_14
import BookCrossing.K7.Check2_15
import BookCrossing.K7.Check2_16
import BookCrossing.K7.Check2_22
import BookCrossing.K7.Check2_23
import BookCrossing.K7.Check2_24
import BookCrossing.K7.Check2_25
import BookCrossing.K7.Check2_26
import BookCrossing.K7.Check2_33
import BookCrossing.K7.Check2_34
import BookCrossing.K7.Check2_35
import BookCrossing.K7.Check2_36
import BookCrossing.K7.Check2_44
import BookCrossing.K7.Check2_45
import BookCrossing.K7.Check2_46
import BookCrossing.K7.Check2_55
import BookCrossing.K7.Check2_56
import BookCrossing.K7.Check2_66
/-! # The lower bound for `K_{7,n}` -/
namespace BookCrossing.K7
open BookCrossing BookCrossing.Check
open BookCrossing.Num (cnt)

/-- crossings of two types as an integer -/
def F (x y : Ty 7) : Int := (Ty.co x y : Int)
theorem F_symm (x y : Ty 7) : F x y = F y x := by unfold F; rw [Ty.co_symm]
theorem F_nonneg (x y : Ty 7) : 0 ≤ F x y := Int.natCast_nonneg _
theorem F_self (x : Ty 7) : F x x ≤ 21 := by
  have h := co_self_le x
  have h2 : ∀ g : Fin 7, selfMax 7 g.val ≤ 21 := by decide +kernel
  exact Int.ofNat_le.mpr (Nat.le_trans h (h2 x.g))

/-! ### Lists without types from the orbit -/
def inO (x : Ty 7) : Prop := dig 1 7 (O7 x.g.val) x.fn = 1

theorem checks1 (g h : Nat) (h1 : g ≤ h) (h2 : h < 7) : C1.checkO O7 g h = true := by
  have h3 : g < 7 := Nat.lt_of_le_of_lt h1 h2
  match g, h, h1, h2 with
  | 0, 0, _, _ => exact k1_00
  | 0, 1, _, _ => exact k1_01
  | 0, 2, _, _ => exact k1_02
  | 0, 3, _, _ => exact k1_03
  | 0, 4, _, _ => exact k1_04
  | 0, 5, _, _ => exact k1_05
  | 0, 6, _, _ => exact k1_06
  | 1, 1, _, _ => exact k1_11
  | 1, 2, _, _ => exact k1_12
  | 1, 3, _, _ => exact k1_13
  | 1, 4, _, _ => exact k1_14
  | 1, 5, _, _ => exact k1_15
  | 1, 6, _, _ => exact k1_16
  | 2, 2, _, _ => exact k1_22
  | 2, 3, _, _ => exact k1_23
  | 2, 4, _, _ => exact k1_24
  | 2, 5, _, _ => exact k1_25
  | 2, 6, _, _ => exact k1_26
  | 3, 3, _, _ => exact k1_33
  | 3, 4, _, _ => exact k1_34
  | 3, 5, _, _ => exact k1_35
  | 3, 6, _, _ => exact k1_36
  | 4, 4, _, _ => exact k1_44
  | 4, 5, _, _ => exact k1_45
  | 4, 6, _, _ => exact k1_46
  | 5, 5, _, _ => exact k1_55
  | 5, 6, _, _ => exact k1_56
  | 6, 6, _, _ => exact k1_66

theorem page1 : ∀ φ, φ ∈ C1.Lt → ∀ q g, φ.lit q g = φ.lit 0 g := by
  have : ∀ φ, φ ∈ Lt1 → ∀ q g, φ.lit q g = φ.lit 0 g := by
    intro φ h
    simp only [Lt1, List.mem_cons, List.not_mem_nil, or_false] at h
    repeat (rcases h with h | h; · subst h; intro _ _; rfl)
    subst h; intro _ _; rfl
  exact this

theorem pairs1 (x y : Ty 7) (hx : ¬ inO x) (hy : ¬ inO y) : (C1.lam : Int) + C1.Q x y ≤ C1.M * F x y := by
  have key : ∀ x y : Ty C1.m, x.g.val ≤ y.g.val → (¬ inO x ∧ ¬ inO y) → (C1.lam : Int) + C1.Q x y ≤ C1.M * (cnt C1.m x.g y.g x.fn y.fn : Int) + 0 := by
    intro x y h hR
    have := C1.checkO_sound O7 cap1 page1 (checks1 x.g y.g h y.g.isLt) x.fn y.fn x.fn_lt y.fn_lt hR.1 hR.2
    rw [Int.add_zero]; exact this
  have := C1.ext_pairs (fun x y => ¬ inO x ∧ ¬ inO y) (fun _ _ h => ⟨h.2, h.1⟩) (fun _ _ => 0) (fun _ _ => rfl) key (fun x y h hR => key x y (Nat.le_of_eq h) hR) x y ⟨hx, hy⟩
  rw [Int.add_zero] at this; exact this

theorem case1 (T : List (Ty 7)) (hT : ∀ x, x ∈ T → ¬ inO x) : 1581 * ((T.length : Int) * T.length) ≤ 982 * dsum F T := by
  have h1 := dsum_mono (L := T) fun x hx y hy => pairs1 x y (hT x hx) (hT y hy)
  rw [dsum_add (fun _ _ : Ty 7 => (C1.lam : Int)) (fun x y : Ty 7 => C1.Q x y), dsum_const, dsum_smul] at h1
  have h2 : 0 ≤ dsum (fun x y : Ty 7 => C1.Q x y) T := C1.dsum_Q T
  have e1 : (C1.lam : Int) = 1581 * 1073741824 := by decide +kernel
  have e2 : (C1.M : Int) = 982 * 1073741824 := by decide +kernel
  rw [e1, e2] at h1
  generalize dsum F T = S at *
  generalize (T.length : Int) * T.length = N at *
  generalize dsum (fun x y : Ty 7 => C1.Q x y) T = R at *
  omega

/-! ### Minimal lists that contain the type 2|2001112 -/
theorem checks2 (g h : Nat) (h1 : g ≤ h) (h2 : h < 7) : C2.checkW S2 g h = true := by
  have h3 : g < 7 := Nat.lt_of_le_of_lt h1 h2
  match g, h, h1, h2 with
  | 0, 0, _, _ => exact k2_00
  | 0, 1, _, _ => exact k2_01
  | 0, 2, _, _ => exact k2_02
  | 0, 3, _, _ => exact k2_03
  | 0, 4, _, _ => exact k2_04
  | 0, 5, _, _ => exact k2_05
  | 0, 6, _, _ => exact k2_06
  | 1, 1, _, _ => exact k2_11
  | 1, 2, _, _ => exact k2_12
  | 1, 3, _, _ => exact k2_13
  | 1, 4, _, _ => exact k2_14
  | 1, 5, _, _ => exact k2_15
  | 1, 6, _, _ => exact k2_16
  | 2, 2, _, _ => exact k2_22
  | 2, 3, _, _ => exact k2_23
  | 2, 4, _, _ => exact k2_24
  | 2, 5, _, _ => exact k2_25
  | 2, 6, _, _ => exact k2_26
  | 3, 3, _, _ => exact k2_33
  | 3, 4, _, _ => exact k2_34
  | 3, 5, _, _ => exact k2_35
  | 3, 6, _, _ => exact k2_36
  | 4, 4, _, _ => exact k2_44
  | 4, 5, _, _ => exact k2_45
  | 4, 6, _, _ => exact k2_46
  | 5, 5, _, _ => exact k2_55
  | 5, 6, _, _ => exact k2_56
  | 6, 6, _, _ => exact k2_66

/-- the additional term as a function of two types -/
def Ex (x y : Ty 7) : Int := ((S2.kap * S2.ex (dgt x) (dgt y) : Nat) : Int)
theorem Ex_symm (x y : Ty 7) : Ex x y = Ex y x := by
  unfold Ex
  have : S2.ex (dgt x) (dgt y) = S2.ex (dgt y) (dgt x) := by
    show (S2.a * S2.dV (dgt x)) * S2.dU (dgt y) + (S2.dU (dgt x) * (S2.a * S2.dV (dgt y)) + (S2.one (dgt y) + S2.one (dgt x))) =
      (S2.a * S2.dV (dgt y)) * S2.dU (dgt x) + (S2.dU (dgt y) * (S2.a * S2.dV (dgt x)) + (S2.one (dgt x) + S2.one (dgt y)))
    rw [Nat.mul_comm (S2.dU (dgt x)), Nat.mul_comm (S2.dU (dgt y))]; omega
  rw [this]

theorem raw2 (x y : Ty 7) (h : x.g.val ≤ y.g.val) (hx : S2.okT (dgt x) = true) (hy : S2.okT (dgt y) = true) (hc : 2 * cnt 7 x.g y.g x.fn y.fn ≤ S2.dS (dgt x) + S2.dS (dgt y)) :
    (C2.lam : Int) + C2.Q x y ≤ C2.M * (cnt 7 x.g y.g x.fn y.fn : Int) + Ex x y :=
  C2.checkW_sound S2 cap2 (by decide +kernel) (by decide +kernel) (checks2 x.g y.g h y.g.isLt) x.fn y.fn x.fn_lt y.fn_lt (dgt x) (dgt y) rfl rfl hx hy hc

theorem pairs2 (x y : Ty 7) (hx : S2.okT (dgt x) = true) (hy : S2.okT (dgt y) = true) (hc : 2 * Ty.co x y ≤ Ty.co x x + Ty.co y y) :
    (C2.lam : Int) + C2.Q x y ≤ C2.M * F x y + Ex x y := by
  rw [← dS_eq x, ← dS_eq y] at hc
  unfold F
  unfold Ty.co at hc ⊢
  rcases Nat.lt_trichotomy x.g.val y.g.val with h | h | h
  · rw [ite_eq_left h] at hc ⊢; exact raw2 x y (Nat.le_of_lt h) hx hy hc
  · have n1 : ¬ x.g.val < y.g.val := by omega
    have n2 : ¬ y.g.val < x.g.val := by omega
    rw [ite_eq_right n1, ite_eq_right n2] at hc ⊢
    have h1 := raw2 x y (Nat.le_of_eq h) hx hy
    have h2 := raw2 y x (Nat.le_of_eq h.symm) hy hx
    rw [← h] at h1 h2
    rw [show C2.Q y x = C2.Q x y from C2.Q_comm y x, Ex_symm y x, Nat.add_comm (S2.dS (dgt y))] at h2
    rcases Nat.le_total (cnt 7 x.g x.g x.fn y.fn) (cnt 7 x.g x.g y.fn x.fn) with h3 | h3
    · rw [Nat.min_eq_left h3] at hc ⊢; exact h1 hc
    · rw [Nat.min_eq_right h3] at hc ⊢; exact h2 hc
  · have n1 : ¬ x.g.val < y.g.val := by omega
    rw [ite_eq_right n1, ite_eq_left h] at hc ⊢
    have h2 := raw2 y x (Nat.le_of_lt h) hy hx
    rw [show C2.Q y x = C2.Q x y from C2.Q_comm y x, Ex_symm y x, Nat.add_comm (S2.dS (dgt y))] at h2
    exact h2 hc

/-- `982 co(τ, x) - 1581` -/
def V (x : Ty 7) : Int := 982 * F τ x - 1581
/-- the multiplier of `x` -/
def U (x : Ty 7) : Int := (S2.dU (dgt x) : Int) - 65536
theorem U_ge (x : Ty 7) : -32768 ≤ U x := by have := dU_ge x; unfold U; omega
theorem U_le (x : Ty 7) : U x ≤ 65536 := by
  have h := S2.dU_lt (dgt x)
  have e : S2.um = 131072 := by decide +kernel
  rw [e] at h; unfold U; omega

theorem Ex_eq (x y : Ty 7) : Ex x y = (S2.kap : Int) * (V x * U y + U x * V y + 4326031360) := by
  have h1 := S2.dU_lt (dgt x); have h2 := S2.dU_lt (dgt y)
  have h3 := S2.dV_lt (dgt x); have h4 := S2.dV_lt (dgt y)
  have e : S2.um = 131072 := by decide +kernel
  have eu : S2.u0 = 65536 := by decide +kernel
  have ea : S2.a = 982 := by decide +kernel
  have el : S2.l = 1581 := by decide +kernel
  rw [e] at h1 h2
  have o1 : ((S2.one (dgt x) : Nat) : Int) = 1581 * (131072 - S2.dU (dgt x)) + 982 * 65536 * (32 - S2.dV (dgt x)) := by
    have : S2.one (dgt x) = 1581 * (131072 - S2.dU (dgt x)) + 982 * 65536 * (32 - S2.dV (dgt x)) := by
      show S2.l * (S2.um - S2.dU (dgt x)) + S2.a * S2.u0 * (32 - S2.dV (dgt x)) = _
      rw [e, eu, ea, el]
    omega
  have o2 : ((S2.one (dgt y) : Nat) : Int) = 1581 * (131072 - S2.dU (dgt y)) + 982 * 65536 * (32 - S2.dV (dgt y)) := by
    have : S2.one (dgt y) = 1581 * (131072 - S2.dU (dgt y)) + 982 * 65536 * (32 - S2.dV (dgt y)) := by
      show S2.l * (S2.um - S2.dU (dgt y)) + S2.a * S2.u0 * (32 - S2.dV (dgt y)) = _
      rw [e, eu, ea, el]
    omega
  have x1 : S2.ex (dgt x) (dgt y) = (982 * S2.dV (dgt x)) * S2.dU (dgt y) + (S2.dU (dgt x) * (982 * S2.dV (dgt y)) + (S2.one (dgt y) + S2.one (dgt x))) := by
    show (S2.a * S2.dV (dgt x)) * S2.dU (dgt y) + (S2.dU (dgt x) * (S2.a * S2.dV (dgt y)) + (S2.one (dgt y) + S2.one (dgt x))) = _
    rw [ea]
  have fx : F τ x = (S2.dV (dgt x) : Int) := by rw [dV_eq]; rfl
  have fy : F τ y = (S2.dV (dgt y) : Int) := by rw [dV_eq]; rfl
  unfold Ex V U
  rw [x1, fx, fy]
  simp only [Int.natCast_mul, Int.natCast_add]
  rw [o1, o2]
  simp only [Int.cast_ofNat_Int]
  generalize (S2.dV (dgt x) : Int) = vx
  generalize (S2.dV (dgt y) : Int) = vy
  generalize (S2.dU (dgt x) : Int) = ux
  generalize (S2.dU (dgt y) : Int) = uy
  congr 1
  grind

theorem case2 (T : List (Ty 7)) (hT : IsMin F T) (hτ : τ ∈ T) : -(41244 * (T.length : Int)) ≤ 982 * dsum F T - 1581 * ((T.length : Int) * T.length) := by
  -- all elements are compatible with each other, in particular with `τ`
  have comp : ∀ x, x ∈ T → ∀ y, y ∈ T → 2 * Ty.co x y ≤ Ty.co x x + Ty.co y y := by
    intro x hx y hy
    have := hT.pair F F_symm hx hy
    unfold F at this; omega
  have ok : ∀ x, x ∈ T → S2.okT (dgt x) = true := by
    intro x hx
    have h := comp τ hτ x hx
    have e : S2.ct = Ty.co τ τ := by decide +kernel
    show Nat.ble (2 * S2.dV (dgt x)) (S2.dS (dgt x) + S2.ct) = true
    rw [dV_eq, dS_eq, e]
    exact Nat.ble_eq_true_of_le (by omega)
  have h1 := dsum_mono (L := T) fun x hx y hy => pairs2 x y (ok x hx) (ok y hy) (comp x hx y hy)
  have e0 : dsum Ex T = (S2.kap : Int) * (2 * (lsum V T * lsum U T) + 4326031360 * ((T.length : Int) * T.length)) := by
    have : dsum Ex T = dsum (fun x y => (S2.kap : Int) * ((V x * U y + U x * V y) + 4326031360)) T := by
      have : Ex = fun x y => (S2.kap : Int) * ((V x * U y + U x * V y) + 4326031360) := by funext x y; exact Ex_eq x y
      rw [this]
    rw [this, dsum_smul, dsum_add (fun x y : Ty 7 => V x * U y + U x * V y) (fun _ _ => 4326031360), dsum_add (fun x y : Ty 7 => V x * U y) (fun x y => U x * V y), dsum_const]
    have a1 : dsum (fun x y : Ty 7 => V x * U y) T = lsum V T * lsum U T := lsum_mul V U T
    have a2 : dsum (fun x y : Ty 7 => U x * V y) T = lsum U T * lsum V T := lsum_mul U V T
    rw [a1, a2, Int.mul_comm (lsum U T)]
    congr 1; omega
  rw [dsum_add (fun _ _ : Ty 7 => (C2.lam : Int)) (fun x y : Ty 7 => C2.Q x y), dsum_const, dsum_add (fun x y => (C2.M : Int) * F x y) Ex, dsum_smul, e0] at h1
  have h2 : 0 ≤ dsum (fun x y : Ty 7 => C2.Q x y) T := C2.dsum_Q T
  have e1 : (C2.lam : Int) = S2.kap * (1581 * 131072 + 4326031360) := by decide +kernel
  have e2 : (C2.M : Int) = S2.kap * (982 * 131072) := by decide +kernel
  have kpos : (0 : Int) < S2.kap := by decide +kernel
  rw [e1, e2] at h1
  -- divide by the common factor
  have h3 : 0 ≤ 65536 * (982 * dsum F T - 1581 * ((T.length : Int) * T.length)) + lsum V T * lsum U T := by
    generalize (S2.kap : Int) = κ at *
    generalize dsum F T = S at *
    generalize (T.length : Int) * T.length = N at *
    generalize lsum V T * lsum U T = W at *
    generalize dsum (fun x y : Ty 7 => C2.Q x y) T = R at *
    have : 0 ≤ κ * (2 * (65536 * (982 * S - 1581 * N) + W)) := by
      have e : κ * (2 * (65536 * (982 * S - 1581 * N) + W)) = (κ * (982 * 131072) * S + κ * (2 * W + 4326031360 * N)) - κ * (1581 * 131072 + 4326031360) * N := by grind
      omega
    rcases (show 65536 * (982 * S - 1581 * N) + W < 0 ∨ 0 ≤ 65536 * (982 * S - 1581 * N) + W by omega) with c | c
    · have := Int.mul_neg_of_pos_of_neg kpos (b := 2 * (65536 * (982 * S - 1581 * N) + W)) (by omega); omega
    · exact c
  have hn : (0 : Int) < T.length := by
    have : 0 < T.length := List.length_pos_of_mem hτ
    omega
  have hr := hT.sum_row F F_symm F_nonneg 21 F_self hτ
  have hV : lsum V T = 982 * lsum (F τ) T - 1581 * T.length := by
    have : lsum V T = lsum (fun x => 982 * F τ x + (-1581)) T := rfl
    rw [this, lsum_add, lsum_smul, lsum_const]; omega
  have hU1 : -(32768 * (T.length : Int)) ≤ lsum U T := by
    have := lsum_mono (L := T) (F := fun _ => -32768) (G := U) fun x _ => U_ge x
    rw [lsum_const] at this; omega
  have hU2 : lsum U T ≤ 65536 * (T.length : Int) := by
    have := lsum_mono (L := T) (F := U) (G := fun _ => 65536) fun x _ => U_le x
    rw [lsum_const] at this; omega
  have hV2 : (T.length : Int) * lsum V T = 982 * (T.length * lsum (F τ) T) - 1581 * ((T.length : Int) * T.length) := by rw [hV]; grind
  have r1 : (T.length : Int) * (lsum (F τ) T + 21) = T.length * lsum (F τ) T + 21 * T.length := by grind
  have r2 : (T.length : Int) * (lsum (F τ) T - 21) = T.length * lsum (F τ) T - 21 * T.length := by grind
  rw [r1, r2] at hr
  have h4 := local_arith (n := T.length) (X := 982 * dsum F T - 1581 * ((T.length : Int) * T.length)) (V := lsum V T) (U := lsum U T) (w := 65536) (A := 32768) (B := 20622)
    hn (by decide) (by decide) (by decide) h3 (by rw [hV2]; omega) (by rw [hV2]; omega) hU1 hU2
  omega

/-- the bound for minimal lists -/
theorem minimal_bound (T : List (Ty 7)) (hT : IsMin F T) : -(41244 * (T.length : Int)) ≤ 982 * dsum F T - 1581 * ((T.length : Int) * T.length) := by
  by_cases h : ∃ x, x ∈ T ∧ inO x
  · obtain ⟨x, hx, ho⟩ := h
    obtain ⟨σ, hσ, e⟩ := orbit x ho
    have h1 : dsum F (T.map σ) = dsum F T := by
      rw [dsum_map]
      have : (fun a b => F (σ a) (σ b)) = F := by funext a b; unfold F; rw [hσ]
      rw [this]
    have h2 : IsMin F (T.map σ) := by
      intro T' hl
      rw [h1]; rw [List.length_map] at hl; exact hT T' hl
    have h3 := case2 (T.map σ) h2 (by rw [← e]; exact List.mem_map_of_mem hx)
    rw [h1, List.length_map] at h3; exact h3
  · have := case1 T fun x hx ho => h ⟨x, hx, ho⟩
    omega

/-- the bound for all lists of types -/
theorem list_bound (T : List (Ty 7)) : 1581 * ((T.length : Int) * T.length) ≤ 982 * dsum F T :=
  blow_up F F_nonneg 982 1581 41244 (by decide) (by decide) minimal_bound T

/-- Every 3-page drawing of `K_{7,n}` has at least `(1581 n² - 20622 n) / 1964` crossings. -/
theorem lower_bound (n : Nat) (D : BookDrawing 7 n 3) : 1581 * (n * n) ≤ 1964 * crossings D + 20622 * n := by
  obtain ⟨T, h1, h2⟩ := exists_types (by decide) 21 (fun x => by have := F_self x; unfold F at this; omega) n D
  have h3 := list_bound T
  have h4 : dsum F T ≤ 2 * crossings D + 21 * n := h2
  rw [h1] at h3
  have h5 : ((n * n : Nat) : Int) = (n : Int) * n := Int.natCast_mul n n
  omega
end BookCrossing.K7
