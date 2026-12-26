import BookCrossing.Check.Slack
import BookCrossing.K7.Lower
/-! # Long lists of types for `m = 7` with the least number of crossings

`core_large`: every long list of types can be replaced by a list of the same length that contains only the six types of the optimal solution; the sum over all pairs does not increase. -/
namespace BookCrossing.K7
open BookCrossing BookCrossing.Check
open BookCrossing.Num (cnt)
open BookCrossing.Cyclic (code allTy mem_allTy exists_max)

/-! ### Types -/
/-- the six types of the optimal solution: 2|2001112, 2|2001122, 3|0011222, 3|0011220, 6|1120021, 6|0120021 -/
def S6 : List (Ty 7) := [mk 2 2 0 0 1 1 1 2, mk 2 2 0 0 1 1 2 2, mk 3 0 0 1 1 2 2 2,
  mk 3 0 0 1 1 2 2 0, mk 6 1 1 2 0 0 2 1, mk 6 0 1 2 0 0 2 1]
/-- the optimal solution: the types with their weights -/
def sol6 : List (Ty 7 × Nat) := [(mk 2 2 0 0 1 1 1 2, 267), (mk 2 2 0 0 1 1 2 2, 82), (mk 3 0 0 1 1 2 2 2, 85),
  (mk 3 0 0 1 1 2 2 0, 263), (mk 6 1 1 2 0 0 2 1, 274), (mk 6 0 1 2 0 0 2 1, 11)]
/-- types that belong to more than one of the 4 optimal solutions with the type 2|2001112, each with a vector for a quadratic form -/
def amb : List (Ty 7 × List Int) := [(mk 1 2 2 0 0 0 1 1, [3, 0, 0, 0, 0]), (mk 1 2 2 0 0 1 1 1, [1, 8, 0, 0, 0]), (mk 2 2 0 0 1 1 1 2, [-2, -1, 13, 0, 0]),
  (mk 2 2 0 0 1 1 2 2, [-2, -4, -4, 11, 0]), (mk 3 0 0 1 1 2 2 0, [3, 0, 0, 0, 0]), (mk 3 0 0 1 1 2 2 2, [1, -1, -11, -12, 1])]
/-- types that belong only to solution 0 -/
def uq0 : List (Ty 7) := [mk 6 0 1 2 0 0 2 1, mk 6 1 1 2 0 0 2 1]
/-- the types that have slack 0 with the types in `uq0`, each with its replacement -/
def near0 : List (Ty 7 × Ty 7) := [(mk 2 2 0 0 1 1 1 2, mk 2 2 0 0 1 1 1 2), (mk 2 2 0 0 1 1 2 2, mk 2 2 0 0 1 1 2 2), (mk 2 2 0 1 1 1 2 2, mk 2 2 0 0 1 1 2 2),
  (mk 2 2 0 2 1 1 2 2, mk 2 2 0 0 1 1 2 2), (mk 2 2 1 0 1 1 1 2, mk 2 2 0 0 1 1 1 2), (mk 2 2 2 0 1 1 1 2, mk 2 2 0 0 1 1 1 2),
  (mk 3 0 0 0 1 2 2 2, mk 3 0 0 1 1 2 2 2), (mk 3 0 0 1 0 2 2 0, mk 3 0 0 1 1 2 2 0), (mk 3 0 0 1 1 2 2 0, mk 3 0 0 1 1 2 2 0),
  (mk 3 0 0 1 1 2 2 2, mk 3 0 0 1 1 2 2 2), (mk 3 0 0 1 2 2 2 0, mk 3 0 0 1 1 2 2 0), (mk 3 0 0 2 1 2 2 2, mk 3 0 0 1 1 2 2 2),
  (mk 6 0 1 2 0 0 2 0, mk 6 0 1 2 0 0 2 1), (mk 6 0 1 2 0 0 2 1, mk 6 0 1 2 0 0 2 1), (mk 6 0 1 2 0 0 2 2, mk 6 0 1 2 0 0 2 1),
  (mk 6 1 1 2 0 0 0 1, mk 6 1 1 2 0 0 2 1), (mk 6 1 1 2 0 0 1 1, mk 6 1 1 2 0 0 2 1), (mk 6 1 1 2 0 0 2 1, mk 6 1 1 2 0 0 2 1)]
/-- types that belong only to solution 1 -/
def uq1 : List (Ty 7) := [mk 5 0 1 2 0 2 1 0, mk 5 0 1 2 2 2 1 0]
/-- the types that have slack 0 with the types in `uq1`, each with its replacement -/
def near1 : List (Ty 7 × Ty 7) := [(mk 1 0 2 0 0 0 1 1, mk 3 0 0 1 1 2 2 0), (mk 1 1 2 0 0 0 1 1, mk 3 0 0 1 1 2 2 0), (mk 1 2 0 0 0 1 1 1, mk 3 0 0 1 1 2 2 2),
  (mk 1 2 1 0 0 1 1 1, mk 3 0 0 1 1 2 2 2), (mk 1 2 2 0 0 0 1 1, mk 3 0 0 1 1 2 2 0), (mk 1 2 2 0 0 1 1 1, mk 3 0 0 1 1 2 2 2),
  (mk 2 2 0 0 1 1 1 2, mk 2 2 0 0 1 1 2 2), (mk 2 2 0 0 1 1 2 2, mk 2 2 0 0 1 1 1 2), (mk 2 2 0 1 1 1 2 2, mk 2 2 0 0 1 1 1 2),
  (mk 2 2 0 2 1 1 2 2, mk 2 2 0 0 1 1 1 2), (mk 2 2 1 0 1 1 1 2, mk 2 2 0 0 1 1 2 2), (mk 2 2 2 0 1 1 1 2, mk 2 2 0 0 1 1 2 2),
  (mk 5 0 1 2 0 0 1 0, mk 6 0 1 2 0 0 2 1), (mk 5 0 1 2 0 1 1 0, mk 6 0 1 2 0 0 2 1), (mk 5 0 1 2 0 2 1 0, mk 6 0 1 2 0 0 2 1),
  (mk 5 0 1 2 2 2 0 0, mk 6 1 1 2 0 0 2 1), (mk 5 0 1 2 2 2 1 0, mk 6 1 1 2 0 0 2 1), (mk 5 0 1 2 2 2 2 0, mk 6 1 1 2 0 0 2 1)]
/-- types that belong only to solution 2 -/
def uq2 : List (Ty 7) := [mk 6 1 1 2 0 0 0 2, mk 6 1 1 2 0 1 0 2]
/-- the types that have slack 0 with the types in `uq2`, each with its replacement -/
def near2 : List (Ty 7 × Ty 7) := [(mk 2 2 0 0 1 1 1 2, mk 3 0 0 1 1 2 2 0), (mk 2 2 0 0 1 1 2 2, mk 3 0 0 1 1 2 2 2), (mk 2 2 0 1 1 1 2 2, mk 3 0 0 1 1 2 2 2),
  (mk 2 2 0 2 1 1 2 2, mk 3 0 0 1 1 2 2 2), (mk 2 2 1 0 1 1 1 2, mk 3 0 0 1 1 2 2 0), (mk 2 2 2 0 1 1 1 2, mk 3 0 0 1 1 2 2 0),
  (mk 3 0 0 0 1 2 2 2, mk 2 2 0 0 1 1 2 2), (mk 3 0 0 1 0 2 2 0, mk 2 2 0 0 1 1 1 2), (mk 3 0 0 1 1 2 2 0, mk 2 2 0 0 1 1 1 2),
  (mk 3 0 0 1 1 2 2 2, mk 2 2 0 0 1 1 2 2), (mk 3 0 0 1 2 2 2 0, mk 2 2 0 0 1 1 1 2), (mk 3 0 0 2 1 2 2 2, mk 2 2 0 0 1 1 2 2),
  (mk 6 1 1 2 0 0 0 0, mk 6 1 1 2 0 0 2 1), (mk 6 1 1 2 0 0 0 1, mk 6 1 1 2 0 0 2 1), (mk 6 1 1 2 0 0 0 2, mk 6 1 1 2 0 0 2 1),
  (mk 6 1 1 2 0 1 0 2, mk 6 0 1 2 0 0 2 1), (mk 6 1 1 2 0 1 1 2, mk 6 0 1 2 0 0 2 1), (mk 6 1 1 2 0 1 2 2, mk 6 0 1 2 0 0 2 1)]
/-- types that belong only to solution 3 -/
def uq3 : List (Ty 7) := [mk 5 0 1 2 2 1 0 0, mk 5 0 1 2 2 1 0 2]
/-- the types that have slack 0 with the types in `uq3`, each with its replacement -/
def near3 : List (Ty 7 × Ty 7) := [(mk 1 0 2 0 0 0 1 1, mk 2 2 0 0 1 1 1 2), (mk 1 1 2 0 0 0 1 1, mk 2 2 0 0 1 1 1 2), (mk 1 2 0 0 0 1 1 1, mk 2 2 0 0 1 1 2 2),
  (mk 1 2 1 0 0 1 1 1, mk 2 2 0 0 1 1 2 2), (mk 1 2 2 0 0 0 1 1, mk 2 2 0 0 1 1 1 2), (mk 1 2 2 0 0 1 1 1, mk 2 2 0 0 1 1 2 2),
  (mk 2 2 0 0 1 1 1 2, mk 3 0 0 1 1 2 2 2), (mk 2 2 0 0 1 1 2 2, mk 3 0 0 1 1 2 2 0), (mk 2 2 0 1 1 1 2 2, mk 3 0 0 1 1 2 2 0),
  (mk 2 2 0 2 1 1 2 2, mk 3 0 0 1 1 2 2 0), (mk 2 2 1 0 1 1 1 2, mk 3 0 0 1 1 2 2 2), (mk 2 2 2 0 1 1 1 2, mk 3 0 0 1 1 2 2 2),
  (mk 5 0 1 2 2 0 0 0, mk 6 1 1 2 0 0 2 1), (mk 5 0 1 2 2 1 0 0, mk 6 1 1 2 0 0 2 1), (mk 5 0 1 2 2 1 0 2, mk 6 0 1 2 0 0 2 1),
  (mk 5 0 1 2 2 1 1 2, mk 6 0 1 2 0 0 2 1), (mk 5 0 1 2 2 1 2 2, mk 6 0 1 2 0 0 2 1), (mk 5 0 1 2 2 2 0 0, mk 6 1 1 2 0 0 2 1)]
/-- all types that have slack 0 with themselves -/
def special : List (Ty 7) := amb.map Prod.fst ++ (uq0 ++ (uq1 ++ (uq2 ++ (uq3))))

/-! ### Checks -/
/-- case 1: positive slack on the diagonal outside the orbit -/
noncomputable def diagO (g : Nat) : Bool := C1.diag 1 (O7 g) (fun _ => 0) (fun _ z => Nat.beq z 1) g
/-- case 2: positive slack on the diagonal for all types that are compatible with 2|2001112, except for the types in `special` -/
noncomputable def diagS (g : Nat) : Bool := C2.diag S2.wd (S2.lit g) (fun z => Nat.mul S2.kap (S2.ex z z)) (fun c z => or (not (S2.okT z)) (memT special g c)) g
/-- case 2: positive slack between the types in `U` and all compatible types in the gap `h`, except for the types in the table `R` -/
noncomputable def nearS (U : List (Ty 7)) (R : List (Ty 7 × Ty 7)) (h : Nat) : Bool :=
  U.all fun x => C2.near S2.wd S2.lit S2.okT S2.dS (fun z => Nat.mul S2.kap (S2.ex (dgt x) z)) (S2.dS (dgt x)) (memT (R.map Prod.fst)) x h
set_option Elab.async false
theorem diagO_0 : diagO 0 = true := by decide +kernel
theorem diagO_1 : diagO 1 = true := by decide +kernel
theorem diagO_2 : diagO 2 = true := by decide +kernel
theorem diagO_3 : diagO 3 = true := by decide +kernel
theorem diagO_4 : diagO 4 = true := by decide +kernel
theorem diagO_5 : diagO 5 = true := by decide +kernel
theorem diagO_6 : diagO 6 = true := by decide +kernel
theorem diagS_0 : diagS 0 = true := by decide +kernel
theorem diagS_1 : diagS 1 = true := by decide +kernel
theorem diagS_2 : diagS 2 = true := by decide +kernel
theorem diagS_3 : diagS 3 = true := by decide +kernel
theorem diagS_4 : diagS 4 = true := by decide +kernel
theorem diagS_5 : diagS 5 = true := by decide +kernel
theorem diagS_6 : diagS 6 = true := by decide +kernel
theorem near0_0 : nearS uq0 near0 0 = true := by decide +kernel
theorem near0_1 : nearS uq0 near0 1 = true := by decide +kernel
theorem near0_2 : nearS uq0 near0 2 = true := by decide +kernel
theorem near0_3 : nearS uq0 near0 3 = true := by decide +kernel
theorem near0_4 : nearS uq0 near0 4 = true := by decide +kernel
theorem near0_5 : nearS uq0 near0 5 = true := by decide +kernel
theorem near0_6 : nearS uq0 near0 6 = true := by decide +kernel
theorem near1_0 : nearS uq1 near1 0 = true := by decide +kernel
theorem near1_1 : nearS uq1 near1 1 = true := by decide +kernel
theorem near1_2 : nearS uq1 near1 2 = true := by decide +kernel
theorem near1_3 : nearS uq1 near1 3 = true := by decide +kernel
theorem near1_4 : nearS uq1 near1 4 = true := by decide +kernel
theorem near1_5 : nearS uq1 near1 5 = true := by decide +kernel
theorem near1_6 : nearS uq1 near1 6 = true := by decide +kernel
theorem near2_0 : nearS uq2 near2 0 = true := by decide +kernel
theorem near2_1 : nearS uq2 near2 1 = true := by decide +kernel
theorem near2_2 : nearS uq2 near2 2 = true := by decide +kernel
theorem near2_3 : nearS uq2 near2 3 = true := by decide +kernel
theorem near2_4 : nearS uq2 near2 4 = true := by decide +kernel
theorem near2_5 : nearS uq2 near2 5 = true := by decide +kernel
theorem near2_6 : nearS uq2 near2 6 = true := by decide +kernel
theorem near3_0 : nearS uq3 near3 0 = true := by decide +kernel
theorem near3_1 : nearS uq3 near3 1 = true := by decide +kernel
theorem near3_2 : nearS uq3 near3 2 = true := by decide +kernel
theorem near3_3 : nearS uq3 near3 3 = true := by decide +kernel
theorem near3_4 : nearS uq3 near3 4 = true := by decide +kernel
theorem near3_5 : nearS uq3 near3 5 = true := by decide +kernel
theorem near3_6 : nearS uq3 near3 6 = true := by decide +kernel
theorem diagO_all (g : Nat) (hg : g < 7) : diagO g = true := by
  match g, hg with
  | 0, _ => exact diagO_0
  | 1, _ => exact diagO_1
  | 2, _ => exact diagO_2
  | 3, _ => exact diagO_3
  | 4, _ => exact diagO_4
  | 5, _ => exact diagO_5
  | 6, _ => exact diagO_6
theorem diagS_all (g : Nat) (hg : g < 7) : diagS g = true := by
  match g, hg with
  | 0, _ => exact diagS_0
  | 1, _ => exact diagS_1
  | 2, _ => exact diagS_2
  | 3, _ => exact diagS_3
  | 4, _ => exact diagS_4
  | 5, _ => exact diagS_5
  | 6, _ => exact diagS_6
theorem near0_all (h : Nat) (hh : h < 7) : nearS uq0 near0 h = true := by
  match h, hh with
  | 0, _ => exact near0_0
  | 1, _ => exact near0_1
  | 2, _ => exact near0_2
  | 3, _ => exact near0_3
  | 4, _ => exact near0_4
  | 5, _ => exact near0_5
  | 6, _ => exact near0_6
theorem near1_all (h : Nat) (hh : h < 7) : nearS uq1 near1 h = true := by
  match h, hh with
  | 0, _ => exact near1_0
  | 1, _ => exact near1_1
  | 2, _ => exact near1_2
  | 3, _ => exact near1_3
  | 4, _ => exact near1_4
  | 5, _ => exact near1_5
  | 6, _ => exact near1_6
theorem near2_all (h : Nat) (hh : h < 7) : nearS uq2 near2 h = true := by
  match h, hh with
  | 0, _ => exact near2_0
  | 1, _ => exact near2_1
  | 2, _ => exact near2_2
  | 3, _ => exact near2_3
  | 4, _ => exact near2_4
  | 5, _ => exact near2_5
  | 6, _ => exact near2_6
theorem near3_all (h : Nat) (hh : h < 7) : nearS uq3 near3 h = true := by
  match h, hh with
  | 0, _ => exact near3_0
  | 1, _ => exact near3_1
  | 2, _ => exact near3_2
  | 3, _ => exact near3_3
  | 4, _ => exact near3_4
  | 5, _ => exact near3_5
  | 6, _ => exact near3_6
theorem near0_ok : okR S6 near0 = true := by decide +kernel
theorem near1_ok : okR S6 near1 = true := by decide +kernel
theorem near2_ok : okR S6 near2 = true := by decide +kernel
theorem near3_ok : okR S6 near3 = true := by decide +kernel
theorem amb_ok : okF amb 3432 6864 [1144, 143, 33, 24, 1560] = true := by decide +kernel

/-! ### The certificate of case 2 -/
theorem okT_of {x : Ty 7} (h : Cm F τ x) : S2.okT (dgt x) = true := by
  have e : S2.ct = Ty.co τ τ := by decide +kernel
  show Nat.ble (2 * S2.dV (dgt x)) (S2.dS (dgt x) + S2.ct) = true
  rw [dV_eq, dS_eq, e]
  unfold Cm F at h
  exact Nat.ble_eq_true_of_le (by omega)

/-- the certificate, `Pm` is a bound for the squares on the diagonal -/
def lc (Pm : Int) : LC (Ty 7) where
  F := F
  Q := fun x y => C2.Q x y
  U := U
  τ := τ
  s := 21
  a := 982
  l := 1581
  κ := S2.kap
  w := 131072
  u := 65536
  v := 28861
  Pm := Pm

theorem sl_eq (Pm : Int) (x y : Ty 7) : (lc Pm).sl x y = C2.M * F x y + Ex x y - (C2.lam + C2.Q x y) := by
  have e1 : (C2.lam : Int) = S2.kap * (1581 * 131072 + 4326031360) := by decide +kernel
  have e2 : (C2.M : Int) = S2.kap * (982 * 131072) := by decide +kernel
  rw [Ex_eq, e1, e2]
  show (S2.kap : Int) * (131072 * (982 * F x y - 1581) + (V x * U y + U x * V y)) - C2.Q x y = _
  generalize (S2.kap : Int) = κ
  generalize V x * U y + U x * V y = t
  generalize C2.Q x y = q
  grind

theorem lc_ok {Pm : Int} (h0 : 0 ≤ Pm) (h1 : ∀ x : Ty 7, C2.Q x x ≤ Pm) : (lc Pm).Ok where
  base := { sym := F_symm, nn := F_nonneg, self := F_self, s0 := by show (0 : Int) ≤ 21; decide, a0 := by show (0 : Int) < 982; decide, all := list_bound }
  κ0 := by show (0 : Int) < S2.kap; decide +kernel
  w0 := by show (0 : Int) ≤ 131072; decide
  Qsym := fun x y => C2.Q_comm x y
  Qnn := fun T => C2.dsum_Q T
  hU := fun x => ⟨by have := U_ge x; show -65536 ≤ U x; omega, U_le x⟩
  hV := fun x => by
    have h := S2.dV_lt (dgt x)
    rw [dV_eq] at h
    show -28861 ≤ 982 * (Ty.co τ x : Int) - 1581 ∧ 982 * (Ty.co τ x : Int) - 1581 ≤ 28861
    omega
  V0 := fun x => by show 982 * (Ty.co τ x : Int) - 1581 ≠ 0; omega
  Vτ := by show (1 : Int) ≤ 982 * (Ty.co τ τ : Int) - 1581; decide +kernel
  slack := fun x y hx hy hxy => by
    rw [sl_eq]
    have := pairs2 x y (okT_of hx) (okT_of hy) (by change 2 * (Ty.co x y : Int) ≤ Ty.co x x + Ty.co y y at hxy; omega)
    omega
  hPm := h1
  Pm0 := h0

/-! ### Slack 0 -/
theorem sl_diag {Pm : Int} {x : Ty 7} (h : Cm F τ x) (h0 : (lc Pm).sl x x ≤ 0) : x ∈ special := by
  have h1 := C2.diag_sound cap2 (diagS_all x.g.val x.g.isLt) x.fn x.fn_lt
  have e : (cnt 7 x.g x.g x.fn x.fn : Int) = F x x := by
    unfold F Ty.co
    rw [ite_eq_right (Nat.lt_irrefl _), ite_eq_right (Nat.lt_irrefl _), Nat.min_self]
  rw [sl_eq] at h0
  rcases h1 with h1 | h1
  · exfalso
    have h2 : (C2.lam : Int) + C2.Q x x + 1 ≤ C2.M * (cnt 7 x.g x.g x.fn x.fn : Int) + Ex x x := h1
    rw [e] at h2; omega
  · have h2 : (!(S2.okT (dgt x)) || memT special x.g.val (code 7 x.fn)) = true := h1
    rw [okT_of h] at h2
    exact memT_sound h2

theorem sl_near {Pm : Int} {U : List (Ty 7)} {R : List (Ty 7 × Ty 7)} (hk : ∀ h, h < 7 → nearS U R h = true) {x : Ty 7} (hx : x ∈ U) {y : Ty 7} (h1 : Cm F τ y) (h2 : Cm F x y)
    (h0 : (lc Pm).sl x y ≤ 0) : y ∈ R.map Prod.fst := by
  have h3 := hk y.g.val y.g.isLt
  unfold nearS at h3
  rw [List.all_eq_true] at h3
  have h4 := C2.near_sound cap2 (by decide) y (h3 x hx) (okT_of h1) (by
    show 2 * Ty.co x y ≤ S2.dS (dgt x) + S2.dS (dgt y)
    rw [dS_eq, dS_eq]
    change 2 * (Ty.co x y : Int) ≤ Ty.co x x + Ty.co y y at h2; omega)
  rw [sl_eq] at h0
  rcases h4 with h4 | h4
  · exfalso
    have h5 : (C2.lam : Int) + C2.Q x y + 1 ≤ C2.M * F x y + Ex x y := h4
    omega
  · exact memT_sound h4

theorem replace {Pm : Int} {U : List (Ty 7)} {R : List (Ty 7 × Ty 7)} (hk : ∀ h, h < 7 → nearS U R h = true) (hR : okR S6 R = true) {x : Ty 7} (hx : x ∈ U) :
    ∃ ρ : Ty 7 → Ty 7, ∀ y, Cm F τ y → Cm F x y → (lc Pm).sl x y ≤ 0 → ρ y ∈ S6 ∧ ∀ z, Cm F τ z → Cm F x z → (lc Pm).sl x z ≤ 0 → F (ρ y) (ρ z) ≤ F y z := by
  obtain ⟨ρ, h⟩ := okR_sound hR
  refine ⟨ρ, fun y h1 h2 h3 => ?_⟩
  have h4 := h y (sl_near hk hx h1 h2 h3)
  exact ⟨h4.1, fun z h5 h6 h7 => Int.ofNat_le.mpr (h4.2 z (sl_near hk hx h5 h6 h7))⟩

theorem short (Pm : Int) : LC.Short (lc Pm) (allTy 7) S6 where
  hE := mem_allTy
  sets := by
    refine ⟨fun x => x ∈ amb.map Prod.fst, fun x => x ∈ uq0 ∨ x ∈ uq1 ∨ x ∈ uq2 ∨ x ∈ uq3, fun x h1 h2 => ?_, ⟨3432, 6864, by decide, by decide, by show 100 * (3432 * 1581 : Int) < 81 * (982 * 6864); decide, okF_sound amb_ok⟩, fun x hx => ?_⟩
    · have h3 := sl_diag h1 h2
      unfold special at h3
      simpa only [List.mem_append] using h3
    · rcases hx with hx | hx | hx | hx
      · exact replace near0_all near0_ok hx
      · exact replace near1_all near1_ok hx
      · exact replace near2_all near2_ok hx
      · exact replace near3_all near3_ok hx

/-! ### Result -/
/-- the optimal solution as a list of 982 types -/
def sol : List (Ty 7) := (blow Prod.snd sol6).map Prod.fst
theorem sol_length : sol.length = 982 := by decide +kernel
theorem sol_value : (982 : Int) * dsum F sol = 1581 * ((sol.length : Int) * sol.length) := by
  rw [sol_length]
  unfold sol
  rw [dsum_map, dsum_blow]
  unfold F
  decide +kernel

/-- Every long list of types can be replaced by a list of the same length that contains only the six types of the optimal solution. The sum over all pairs does not increase. -/
theorem core_large : ∃ N : Nat, ∀ T : List (Ty 7), N ≤ T.length →
    ∃ T' : List (Ty 7), T'.length = T.length ∧ (∀ t, t ∈ T' → t ∈ S6) ∧ pairs F T' ≤ pairs F T := by
  obtain ⟨Pm, h0, h1⟩ := exists_max (fun x : Ty 7 => C2.Q x x) (allTy 7)
  have ok := lc_ok h0 fun x => h1 x (mem_allTy x)
  have e1 : (C1.lam : Int) = 1581 * 1073741824 := by decide +kernel
  have e2 : (C1.M : Int) = 982 * 1073741824 := by decide +kernel
  refine ok.core_all (short Pm) (by show (0 : Int) ≤ 1581; decide) (L := sol) (by rw [sol_length]; decide) sol_value inO (fun x hx => ?_) (fun x y => C1.Q x y) 1073741824 (by decide) (fun T => C1.dsum_Q T)
    (fun x y hx hy => ?_) (fun x hx => ?_)
  · obtain ⟨σ, hσ, e⟩ := orbit x hx
    exact ⟨σ, fun a b => by show F (σ a) (σ b) = F a b; unfold F; rw [hσ], e⟩
  · have h := pairs1 x y hx hy
    rw [e1, e2] at h
    show C1.Q x y ≤ 1073741824 * (982 * F x y - 1581)
    omega
  · have h := C1.diag_sound cap1 (diagO_all x.g.val x.g.isLt) x.fn x.fn_lt
    rcases h with h | h
    · have h2 : (C1.lam : Int) + C1.Q x x + 1 ≤ C1.M * (cnt 7 x.g x.g x.fn x.fn : Int) + ((0 : Nat) : Int) := h
      have e : (cnt 7 x.g x.g x.fn x.fn : Int) = F x x := by
        unfold F Ty.co
        rw [ite_eq_right (Nat.lt_irrefl _), ite_eq_right (Nat.lt_irrefl _), Nat.min_self]
      rw [e, e1, e2] at h2
      show C1.Q x x + 1 ≤ 1073741824 * (982 * F x x - 1581)
      omega
    · exact absurd (Nat.eq_of_beq_eq_true h) hx
end BookCrossing.K7
