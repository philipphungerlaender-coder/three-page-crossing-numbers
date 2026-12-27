import BookCrossing.K9.Facts
import BookCrossing.K9.Check_0_000
import BookCrossing.K9.Check_0_001
import BookCrossing.K9.Check_0_010
import BookCrossing.K9.Check_0_011
import BookCrossing.K9.Check_0_012
import BookCrossing.K9.Check_1_000
import BookCrossing.K9.Check_1_001
import BookCrossing.K9.Check_1_010
import BookCrossing.K9.Check_1_011
import BookCrossing.K9.Check_1_012
import BookCrossing.K9.Check_2_000
import BookCrossing.K9.Check_2_001
import BookCrossing.K9.Check_2_010
import BookCrossing.K9.Check_2_011
import BookCrossing.K9.Check_2_012
import BookCrossing.K9.Check_3_000
import BookCrossing.K9.Check_3_001
import BookCrossing.K9.Check_3_010
import BookCrossing.K9.Check_3_011
import BookCrossing.K9.Check_3_012
import BookCrossing.K9.Check_4_000
import BookCrossing.K9.Check_4_001
import BookCrossing.K9.Check_4_010
import BookCrossing.K9.Check_4_011
import BookCrossing.K9.Check_4_012
import BookCrossing.K9.Rows_0
import BookCrossing.K9.Rows_1
import BookCrossing.K9.Rows_2
import BookCrossing.K9.Rows_3
import BookCrossing.K9.Rows_4
import BookCrossing.K9.Diag_000
import BookCrossing.K9.Diag_001
import BookCrossing.K9.Diag_010
import BookCrossing.K9.Diag_011
import BookCrossing.K9.Diag_012
import BookCrossing.Cyclic.Two
/-!
# The certificate for `K_{9,n}`

For a list of `n` types that misses a part of every cluster the certificate gives two lower bounds for the number of crossings (`Irr.one`, `Irr.two`). They follow from an inequality for all pairs of types (`ineq`) and two inequalities for the diagonal (`diag`).
-/
namespace BookCrossing.K9
open BookCrossing BookCrossing.Check BookCrossing.Cyclic

theorem split_opt (p : Opt → Bool) (h : ∀ j, j < 12 → ((opt.drop (4 * j)).take 4).all p = true) : ∀ e, e ∈ opt → p e = true := by
  intro e he
  have h1 : ((List.range 12).flatMap fun j => (opt.drop (4 * j)).take 4) = opt := rfl
  rw [← h1, List.mem_flatMap] at he
  obtain ⟨j, hj, h2⟩ := he
  exact List.all_eq_true.mp (h j (List.mem_range.mp hj)) e h2
theorem checks (d : Nat) (h : 2 * d ≤ 9) : C9.cap d = true ∧ C9.ChecksX (opt.map Opt.c) d ∧ ∀ e, e ∈ opt → C9.rowW2 mu nu opt opt2 d e.c = true := by
  refine ⟨cap d h, ?_, ?_⟩
  · rw [← optc_eq]
    match d, h with
    | 0, _ => exact ⟨k_0_000, k_0_001, k_0_010, k_0_011, k_0_012⟩
    | 1, _ => exact ⟨k_1_000, k_1_001, k_1_010, k_1_011, k_1_012⟩
    | 2, _ => exact ⟨k_2_000, k_2_001, k_2_010, k_2_011, k_2_012⟩
    | 3, _ => exact ⟨k_3_000, k_3_001, k_3_010, k_3_011, k_3_012⟩
    | 4, _ => exact ⟨k_4_000, k_4_001, k_4_010, k_4_011, k_4_012⟩
  · match d, h with
    | 0, _ => exact split_opt _ r_0
    | 1, _ => exact split_opt _ r_1
    | 2, _ => exact split_opt _ r_2
    | 3, _ => exact split_opt _ r_3
    | 4, _ => exact split_opt _ r_4
theorem opt_lt : ∀ e, e ∈ opt → e.g < 9 ∧ e.k < 6 := fun e he => by
  obtain ⟨h1, h2, h3, _⟩ := opt_base e he
  omega
theorem opt2_lt : ∀ e, e ∈ opt2 → e.g < 9 ∧ e.k < 6 := fun e he => ⟨(opt2_opt e he).2.1, (opt2_opt e he).2.2.1⟩
/-- the certificate for all pairs of types -/
theorem ineq (x y : Ty 9) : (C9.lam : Int) + (C9.P x y + CC.W2 9 mu nu opt opt2 x y) ≤ C9.M * (Ty.co x y : Int) :=
  CC.all_pairsW2 ok geo mu nu opt opt2 closed (fun e he => (opt2_opt e he).1) opt_lt opt2_lt checks x y
/-- the certificate for the diagonal -/
theorem diag (x : Ty 9) : C9.P x x + CC.W2 9 mu nu opt opt2 x x + 2 * C9.lin (rel x) C9.kT al1 ≤ D1 ∧ C9.P x x + CC.W2 9 mu nu opt opt2 x x + 2 * C9.lin (rel x) C9.kT al2 ≤ D2 + C9.M * (qf (code 9 (rel x)) : Int) :=
  CC.diag2_all (by decide) ok (cap 0 (by decide)) opt_lt opt2_lt closed closed2 qf_inv d_000 d_001 d_010 d_011 d_012 x

/-! ### Lists that miss a part of every cluster -/
/-- the list misses a part of every cluster -/
def Irr (T : List (Ty 9)) : Prop := ∀ c, c < 54 → ∃ p, p < 3 ∧ ∀ x, x ∈ T → cno opt x = c → par opt x ≠ p
theorem isPart_some {o : Option Opt} {k j : Nat} (h : isPart o k j = true) : ∃ e, o = some e ∧ e.g = 3 * j ∧ e.k = k ∧ e.p = j := by
  cases o with
  | none => exact absurd (show false = true from h) (by decide)
  | some e =>
    have h' : (Nat.beq e.g (3 * j) && (Nat.beq e.k k && Nat.beq e.p j)) = true := h
    rw [Bool.and_eq_true, Bool.and_eq_true] at h'
    exact ⟨e, rfl, Nat.eq_of_beq_eq_true h'.1, Nat.eq_of_beq_eq_true h'.2.1, Nat.eq_of_beq_eq_true h'.2.2⟩
/-- a type of a smaller cluster belongs to the cluster with the same number -/
theorem same {x : Ty 9} (h : cno opt2 x < 54) : cno opt x = cno opt2 x ∧ par opt x = par opt2 x ∧ par opt2 x < 3 := by
  cases h1 : get opt2 (code 9 (rel x)) with
  | none => rw [cno_none h1] at h; omega
  | some e =>
    obtain ⟨k1, p1⟩ := cno_some h1
    obtain ⟨m1, m2⟩ := get_some h1
    obtain ⟨-, -, -, h2, h3, h4⟩ := opt2_opt e m1
    obtain ⟨e', h5, h6, h7, h8⟩ := isPart_some h3
    rw [m2] at h5
    obtain ⟨k2, p2⟩ := cno_some h5
    rw [k1, p1, k2, p2, h6, h7, h8, h4]; exact ⟨rfl, rfl, h2⟩
theorem par_lt {x : Ty 9} (h : cno opt x < 54) : par opt x < 3 := by
  cases h1 : get opt (code 9 (rel x)) with
  | none => rw [cno_none h1] at h; omega
  | some e => rw [(cno_some h1).2]; exact (opt_base e (get_some h1).1).2.2.1
/-- the cluster terms are not negative -/
theorem Irr.sum {T : List (Ty 9)} (h : Irr T) : 0 ≤ dsum (CC.W2 9 mu nu opt opt2) T := by
  have h1 : 0 ≤ dsum (wcl 54 (cno opt) (par opt)) T := dsum_wcl _ _ T 54 fun c hc => by
    obtain ⟨p, hp, hq⟩ := h c hc
    exact ⟨p, hp, fun x hx e => ⟨hq x hx e, par_lt (by omega)⟩⟩
  have h2 : 0 ≤ dsum (wcl 54 (cno opt2) (par opt2)) T := dsum_wcl _ _ T 54 fun c hc => by
    obtain ⟨p, hp, hq⟩ := h c hc
    refine ⟨p, hp, fun x hx e => ?_⟩
    obtain ⟨a, b, l⟩ := same (x := x) (by omega)
    exact ⟨by rw [← b]; exact hq x hx (by omega), l⟩
  show 0 ≤ dsum (fun x y : Ty 9 => (mu : Int) * wcl 54 (cno opt) (par opt) x y + nu * wcl 54 (cno opt2) (par opt2) x y) T
  rw [dsum_add, dsum_smul, dsum_smul]
  exact Int.add_nonneg (Int.mul_nonneg (Int.natCast_nonneg _) h1) (Int.mul_nonneg (Int.natCast_nonneg _) h2)

theorem off1 : CC.off C9.kT al1 = 253510084 := by decide +kernel
theorem off2 : CC.off C9.kT al2 = 222625514 := by decide +kernel
/-- first bound -/
theorem Irr.one {T : List (Ty 9)} (h : Irr T) :
    51327825 * ((T.length : Int) * T.length) ≤ 33554432 * pairs (fun x y => (Ty.co x y : Int)) T + 146129611 * T.length + 253510084 := by
  have h1 := CC.border2 (C := C9) _ ineq al1 D1 (fun _ => 0) (fun x => by rw [Int.mul_zero, Int.add_zero]; exact (diag x).1) T h.sum
  rw [off1] at h1
  have h0 : lsum (fun _ : Ty 9 => (0 : Int)) T = 0 := by rw [lsum_const, Int.zero_mul]
  have h1 : 51327825 * ((T.length : Int) * T.length) ≤ 2 * (16777216 * pairs (fun x y : Ty 9 => (Ty.co x y : Int)) T) + (51327825 + 94801786) * T.length + 16777216 * lsum (fun _ : Ty 9 => (0 : Int)) T + 253510084 := h1
  rw [h0] at h1
  omega
/-- second bound; the values of the function `qf` are added to the number of crossings -/
theorem Irr.two {T : List (Ty 9)} (h : Irr T) :
    51327825 * ((T.length : Int) * T.length) ≤ 33554432 * pairs (fun x y => (Ty.co x y : Int)) T + 144702972 * T.length + 16777216 * lsum (fun x : Ty 9 => (qf (code 9 (rel x)) : Int)) T + 222625514 := by
  have h1 := CC.border2 (C := C9) _ ineq al2 D2 (fun x : Ty 9 => (qf (code 9 (rel x)) : Int)) (fun x => (diag x).2) T h.sum
  rw [off2] at h1
  have h1 : 51327825 * ((T.length : Int) * T.length) ≤ 2 * (16777216 * pairs (fun x y : Ty 9 => (Ty.co x y : Int)) T) + (51327825 + 93375147) * T.length + 16777216 * lsum (fun x : Ty 9 => (qf (code 9 (rel x)) : Int)) T + 222625514 := h1
  omega
end BookCrossing.K9
