import BookCrossing.K8.Tests
import BookCrossing.K8.Remove
/-! Lower bounds for lists of types that miss a part of every cluster, for at most 7 and for at least 39 types. The numbers follow from the inequalities of the certificates for two neighbouring lengths. -/
namespace BookCrossing.K8
open BookCrossing BookCrossing.Check BookCrossing.Cyclic

/-- the cluster term of a list that misses a part of every cluster is not negative -/
theorem om_nonneg (T : List (Ty 8)) (h : Miss T) : 0 ≤ dsum (wcl 48 (cno opt) (par opt)) T := dsum_wcl _ _ T 48 fun c hc => by
  obtain ⟨p, hp, hq⟩ := h c hc
  refine ⟨p, hp, fun x hx e => ⟨hq x hx e, ?_⟩⟩
  have e : cno opt x = c := e
  show par opt x < 3
  cases h1 : get opt (code 8 (rel x)) with
  | none => rw [cno_none h1] at e; omega
  | some e' => rw [(cno_some h1).2]; exact (opt_base e' (get_some h1).1).2.2.1
/-- the inequalities of the certificate `C8` -/
theorem ineqsC (T : List (Ty 8)) (h : Miss T) : ∃ Q : Int, 0 ≤ Q ∧ Q ≤ 119414784 * T.length ∧
    1 * (29434711 * ((T.length : Int) * T.length - T.length)) + (2 * (0 * ((T.length : Int) - 1)) - 1) * Q ≤ 2 * (1 * (12613671 * co T)) ∧
    92 * (28149033 * ((T.length : Int) * T.length - T.length)) + (2 * (1 * ((T.length : Int) - 1)) - 92) * Q ≤ 2 * (92 * (12613671 * co T)) ∧
    86 * (28046792 * ((T.length : Int) * T.length - T.length)) + (2 * (1 * ((T.length : Int) - 1)) - 86) * Q ≤ 2 * (86 * (12613671 * co T)) ∧
    20 * (20794529 * ((T.length : Int) * T.length - T.length)) + (2 * (1 * ((T.length : Int) - 1)) - 20) * Q ≤ 2 * (20 * (12613671 * co T)) := by
  have key := fun s hs => FC.list_bound factsC8 testsC T (om_nonneg T h) (s := s) hs
  refine ⟨lsum (FC.qq C8) T, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact FC.qsum_nonneg (C := C8) T
  · exact FC.qsum_le (C := C8) T
  · exact key (1, 0, 29434711) (by simp [C8])
  · exact key (92, 1, 28149033) (by simp [C8])
  · exact key (86, 1, 28046792) (by simp [C8])
  · exact key (20, 1, 20794529) (by simp [C8])
/-- the inequalities of the certificate `D8` -/
theorem ineqsD (T : List (Ty 8)) (h : Miss T) : ∃ Q : Int, 0 ≤ Q ∧ Q ≤ 114315264 * T.length ∧
    86 * (26679980 * ((T.length : Int) * T.length - T.length)) + (2 * (1 * ((T.length : Int) - 1)) - 86) * Q ≤ 2 * (86 * (11995327 * co T)) ∧
    80 * (26580754 * ((T.length : Int) * T.length - T.length)) + (2 * (1 * ((T.length : Int) - 1)) - 80) * Q ≤ 2 * (80 * (11995327 * co T)) ∧
    74 * (26434335 * ((T.length : Int) * T.length - T.length)) + (2 * (1 * ((T.length : Int) - 1)) - 74) * Q ≤ 2 * (74 * (11995327 * co T)) := by
  have key := fun s hs => FC.list_bound factsD8 testsD T (om_nonneg T h) (s := s) hs
  refine ⟨lsum (FC.qq D8) T, ?_, ?_, ?_, ?_, ?_⟩
  · exact FC.qsum_nonneg (C := D8) T
  · exact FC.qsum_le (C := D8) T
  · exact key (86, 1, 26679980) (by simp [D8])
  · exact key (80, 1, 26580754) (by simp [D8])
  · exact key (74, 1, 26434335) (by simp [D8])
/-- lower bounds for `6 c - 7 n² + 21 n` for `n < 47`; the numbers for `8 ≤ n < 39` are proved in `Small/Low.lean` -/
def tab : List Int := [0, -14, -27, -38, -48, -56, -62, -67, -70, -66, -64, -58, -54, -52, -46, -42, -40, -34, -30, -28, -22, -18, -16, -10, -6, -4, 2, -6, -4, 2, -6, -4, 2, -6, -4, 2, -6, -4, 2, -11, -7, -3, -3, -3, -3, -5, -3]
def LB (n : Nat) : Int := tab.getD n (-1)
/-- all lists with 47 elements or more -/
theorem low_large (T : List (Ty 8)) (h : Miss T) (hn : 47 ≤ T.length) : 7 * ((T.length : Int) * T.length) - 21 * T.length + (-1) ≤ 6 * co T := by
  obtain ⟨Q, _, _, h0, h1, _⟩ := ineqsC T h
  generalize co T = c at *
  have hn' : (47 : Int) ≤ T.length := by omega
  generalize (T.length : Int) = n at *
  -- eliminate `Q`
  have hD : 0 ≤ 2 * (n - 1) - 92 := by omega
  have a0 := Int.mul_le_mul_of_nonneg_left h0 hD
  have e : (n - 1) * (((2 * (n - 1) - 92) * 29434711 + 92 * 28149033) * n) ≤ (n - 1) * (4 * 12613671 * c) := by grind
  have a1 := Int.le_of_mul_le_mul_left e (by omega)
  have a2 := mul_self_nonneg (2 * 33744 * n + (-3362424))
  have e1 : ((2 * (n - 1) - 92) * 29434711 + 92 * 28149033) * n = 2 * 29434711 * (n * n) + (92 * 28149033 - 94 * 29434711) * n := by grind
  have e2 : (2 * 33744 * n + (-3362424)) * (2 * 33744 * n + (-3362424)) = 4 * 33744 * 33744 * (n * n) + 4 * 33744 * (-3362424) * n + (-3362424) * (-3362424) := by grind
  rw [e1] at a1
  rw [e2] at a2
  generalize n * n = q at *
  omega
/-- lists with 0 to 7 elements -/
theorem low_tiny (T : List (Ty 8)) (h : Miss T) : ∀ n : Nat, n < 8 → T.length = n → LB n ≤ 6 * co T - 7 * ((T.length : Int) * T.length) + 21 * T.length := by
  obtain ⟨Q, hQ, hQ', h0, h1, h2, h3⟩ := ineqsC T h
  intro n hn e
  rw [e] at hQ' h0 h1 h2 h3 ⊢
  clear e
  generalize co T = c at *
  match n, hn with
  | 0, _ => show (0 : Int) ≤ _; omega
  | 1, _ => show (-14 : Int) ≤ _; omega
  | 2, _ => show (-27 : Int) ≤ _; omega
  | 3, _ => show (-38 : Int) ≤ _; omega
  | 4, _ => show (-48 : Int) ≤ _; omega
  | 5, _ => show (-56 : Int) ≤ _; omega
  | 6, _ => show (-62 : Int) ≤ _; omega
  | 7, _ => show (-67 : Int) ≤ _; omega
  | _ + 8, hn => exact absurd hn (by omega)
/-- lists with 39 to 44 elements -/
theorem low_middle (T : List (Ty 8)) (h : Miss T) : ∀ n : Nat, 39 ≤ n → n < 45 → T.length = n → LB n ≤ 6 * co T - 7 * ((T.length : Int) * T.length) + 21 * T.length := by
  obtain ⟨Q, hQ, hQ', h0, h1, h2⟩ := ineqsD T h
  intro n hm hn e
  rw [e] at hQ' h0 h1 h2 ⊢
  clear e
  generalize co T = c at *
  obtain ⟨i, rfl⟩ : ∃ i, n = 39 + i := ⟨n - 39, by omega⟩
  match i, hn with
  | 0, _ => show (-11 : Int) ≤ _; simp only [Int.natCast_add, Int.cast_ofNat_Int] at *; omega
  | 1, _ => show (-7 : Int) ≤ _; simp only [Int.natCast_add, Int.cast_ofNat_Int] at *; omega
  | 2, _ => show (-3 : Int) ≤ _; simp only [Int.natCast_add, Int.cast_ofNat_Int] at *; omega
  | 3, _ => show (-3 : Int) ≤ _; simp only [Int.natCast_add, Int.cast_ofNat_Int] at *; omega
  | 4, _ => show (-3 : Int) ≤ _; simp only [Int.natCast_add, Int.cast_ofNat_Int] at *; omega
  | 5, _ => show (-3 : Int) ≤ _; simp only [Int.natCast_add, Int.cast_ofNat_Int] at *; omega
  | _ + 6, hn => exact absurd hn (by omega)
/-- lists with 45 to 46 elements -/
theorem low_long (T : List (Ty 8)) (h : Miss T) : ∀ n : Nat, 45 ≤ n → n < 47 → T.length = n → LB n ≤ 6 * co T - 7 * ((T.length : Int) * T.length) + 21 * T.length := by
  obtain ⟨Q, hQ, hQ', h0, h1, h2, h3⟩ := ineqsC T h
  intro n hm hn e
  rw [e] at hQ' h0 h1 h2 h3 ⊢
  clear e
  generalize co T = c at *
  obtain ⟨i, rfl⟩ : ∃ i, n = 45 + i := ⟨n - 45, by omega⟩
  match i, hn with
  | 0, _ => show (-5 : Int) ≤ _; simp only [Int.natCast_add, Int.cast_ofNat_Int] at *; omega
  | 1, _ => show (-3 : Int) ≤ _; simp only [Int.natCast_add, Int.cast_ofNat_Int] at *; omega
  | _ + 2, hn => exact absurd hn (by omega)
theorem LB_large {n : Nat} (h : 47 ≤ n) : LB n = -1 := by
  unfold LB; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by show tab.length ≤ _; have : tab.length = 47 := rfl; omega)]; rfl
/-- all lists that are not treated in `Small/` -/
theorem low_far (T : List (Ty 8)) (h : Miss T) (hn : T.length < 8 ∨ 39 ≤ T.length) : LB T.length ≤ 6 * co T - 7 * ((T.length : Int) * T.length) + 21 * T.length := by
  by_cases h1 : T.length < 8
  · exact low_tiny T h _ h1 rfl
  by_cases h2 : T.length < 45
  · exact low_middle T h _ (by omega) h2 rfl
  by_cases h3 : T.length < 47
  · exact low_long T h _ (by omega) h3 rfl
  · have h4 := low_large T h (by omega)
    rw [LB_large (by omega)]; omega
end BookCrossing.K8
