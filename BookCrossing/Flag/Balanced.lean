import BookCrossing.Flag.Main
/-! # Drawings with the same number of edges on every page at every vertex -/
namespace BookCrossing
open BookCrossing.Num BookCrossing.Flag

/-- Every vertex has the same number of edges on each of the three pages. -/
def Balanced {m n : Nat} (D : BookDrawing m n 3) : Prop :=
  (∀ (i : Fin m) (k : Fin 3), 3 * sumFin n (fun p => if D.page i p = k then 1 else 0) = n) ∧
    ∀ (p : Fin n) (k : Fin 3), 3 * sumFin m (fun i => if D.page i p = k then 1 else 0) = m

namespace Flag
/-- `1` if `u = p` -/
def is (p u : Nat) : Int := if u = p then 1 else 0
theorem same_is {u v : Nat} (h : u < 3) : t0 0 2 1 3 u v = is 0 u * is 0 v + is 1 u * is 1 v + is 2 u * is 2 v := by
  rw [t0_same]
  unfold sm
  match u, h with
  | 0, _ | 1, _ | 2, _ => simp only [is]; by_cases h0 : v = 0 <;> by_cases h1 : v = 1 <;> by_cases h2 : v = 2 <;> simp_all <;> omega
theorem lsum_prod2 {α : Type} (f : α → Int) (J : List α) : lsum (fun a => lsum (fun b => f a * f b) J) J = lsum f J * lsum f J := by
  rw [lsum_ext fun a => lsum_smul (f a) f J, lsum_smul_right]
/-- the number of ordered pairs with the same page is the sum of the squares of the numbers for the three pages -/
theorem lsum_is {α : Type} (g : α → Nat) (hg : ∀ a, g a < 3) (J : List α) : lsum (fun a => lsum (fun b => t0 0 2 1 3 (g a) (g b)) J) J =
    lsum (fun a => is 0 (g a)) J * lsum (fun a => is 0 (g a)) J + lsum (fun a => is 1 (g a)) J * lsum (fun a => is 1 (g a)) J + lsum (fun a => is 2 (g a)) J * lsum (fun a => is 2 (g a)) J := by
  rw [lsum_ext fun a => lsum_ext (fun b => same_is (hg a)) J]
  simp only [lsum_add]
  rw [lsum_prod2, lsum_prod2, lsum_prod2]
/-- the number of edges on a page as an integer -/
theorem count_is {k : Nat} (g : Fin k → Fin 3) (q : Fin 3) : ((sumFin k fun a => if g a = q then 1 else 0 : Nat) : Int) = lsum (fun a => is q.val (g a).val) (List.finRange k) := by
  rw [sumFin, sum_eq_lsum]
  refine lsum_ext (fun a => ?_) _
  unfold is
  by_cases h : g a = q
  · rw [ite_eq_left h, ite_eq_left (congrArg Fin.val h)]; rfl
  · rw [ite_eq_right h, ite_eq_right fun h2 => h (Fin.ext h2)]; rfl
/-- a vertex with `k / 3` edges on every page -/
theorem same_third {k : Nat} (g : Fin k → Fin 3) (h : ∀ q : Fin 3, 3 * sumFin k (fun a => if g a = q then 1 else 0) = k) :
    3 * lsum (fun a => lsum (fun b => t0 0 2 1 3 (g a).val (g b).val) (List.finRange k)) (List.finRange k) = (k : Int) * k := by
  rw [lsum_is (fun a => (g a).val) (fun a => (g a).isLt)]
  have e : ∀ q : Fin 3, 3 * lsum (fun a => is q.val (g a).val) (List.finRange k) = k := by
    intro q
    rw [← count_is]
    exact_mod_cast h q
  have e0 := e 0
  have e1 := e 1
  have e2 := e 2
  simp only [show (0 : Fin 3).val = 0 from rfl, show (1 : Fin 3).val = 1 from rfl, show (2 : Fin 3).val = 2 from rfl] at e0 e1 e2
  generalize lsum (fun a => is 0 (g a).val) (List.finRange k) = x at *
  generalize lsum (fun a => is 1 (g a).val) (List.finRange k) = y at *
  generalize lsum (fun a => is 2 (g a).val) (List.finRange k) = z at *
  have hy : y = x := by omega
  have hz : z = x := by omega
  rw [← e0, hy, hz]; grind
section
variable {m n : Nat} (D : BookDrawing m n 3) (h : Balanced D)
include h
theorem sa_balanced : 3 * sa D = (m : Int) * (n * n) := by
  have h1 : ∀ i : Fin m, 3 * lsum (fun p => lsum (fun q => t0 0 2 1 3 (D.page i p).val (D.page i q).val) (List.finRange n)) (List.finRange n) = (n : Int) * n := fun i => same_third (D.page i) (h.1 i)
  show 3 * lsum (fun i => lsum (fun p => lsum (fun q => t0 0 2 1 3 (D.page i p).val (D.page i q).val) (List.finRange n)) (List.finRange n)) (List.finRange m) = _
  rw [← lsum_smul, lsum_ext h1, lsum_const, List.length_finRange, Int.mul_comm]
theorem sb_balanced : 3 * sb D = (m : Int) * m * n := by
  have e : sb D = lsum (fun p => lsum (fun i => lsum (fun j => t0 0 2 1 3 (D.page i p).val (D.page j p).val) (List.finRange m)) (List.finRange m)) (List.finRange n) := by
    show lsum (fun i => lsum (fun j => lsum (fun p => t0 0 2 1 3 (D.page i p).val (D.page j p).val) (List.finRange n)) (List.finRange m)) (List.finRange m) = _
    rw [lsum_ext fun i => lsum_comm (fun j p => t0 0 2 1 3 (D.page i p).val (D.page j p).val) (List.finRange n) (List.finRange m),
      lsum_comm (fun i p => lsum (fun j => t0 0 2 1 3 (D.page i p).val (D.page j p).val) (List.finRange m)) (List.finRange n) (List.finRange m)]
  have h1 : ∀ p : Fin n, 3 * lsum (fun i => lsum (fun j => t0 0 2 1 3 (D.page i p).val (D.page j p).val) (List.finRange m)) (List.finRange m) = (m : Int) * m := fun p => same_third (fun i => D.page i p) (h.2 p)
  rw [e, ← lsum_smul, lsum_ext h1, lsum_const, List.length_finRange]
theorem balanced_int (hn : 0 < n) : ((m : Int) * m - 3 * m) * (n * n - 3 * n) ≤ 36 * crossings D := by
  have h1 := lower_bound_square D
  have h2 := sa_balanced D h
  have h3 := sb_balanced D h
  have e1 : ((m : Int) * m - 3 * m) * (n * n - 3 * n) = m * m * (n * n) - 3 * (m * (n * n)) - 3 * (m * m * n) + 9 * (m * n) := by grind
  have hn' : (0 : Int) < n * n := Int.mul_pos (by omega) (by omega)
  rw [h2, Int.sub_self, Int.mul_zero, Int.mul_zero, Int.add_zero] at h1
  have h4 : 40 * (3 * ((m : Int) * m * (n * n))) ≤ 40 * (27 * (4 * (crossings D : Int) + (sa D + sb D - m * n))) := by
    apply Int.le_of_mul_le_mul_left _ hn'
    have e2 : (n : Int) * n * (40 * (3 * ((m : Int) * m * (n * n)))) = 120 * ((m : Int) * m * (n * n * (n * n))) := by grind
    have e3 : (n : Int) * n * (40 * (27 * (4 * (crossings D : Int) + (sa D + sb D - m * n)))) = 1080 * (n * n * (4 * (crossings D : Int) + (sa D + sb D - m * n))) := by grind
    rw [e2, e3]; exact h1
  rw [e1]
  generalize sa D = u at *
  generalize sb D = v at *
  generalize (m : Int) * m * (n * n) = w at *
  generalize (m : Int) * (n * n) = r at *
  generalize (m : Int) * m * n = s at *
  generalize (m : Int) * n = t at *
  omega
end
/-- `6 ⌊(k - 1) (k - 2) / 6⌋ = k² - 3 k` if `k` is divisible by 3 -/
theorem third_formula (k a : Nat) (h : k = 3 * a) (h0 : 0 < a) : (6 : Int) * ((k - 1) * (k - 2) / 6 : Nat) = (k : Int) * k - 3 * k := by
  subst h
  obtain ⟨b, rfl⟩ : ∃ b, a = b + 1 := ⟨a - 1, by omega⟩
  have e1 : 3 * (b + 1) - 1 = 3 * b + 2 := by omega
  have e2 : 3 * (b + 1) - 2 = 3 * b + 1 := by omega
  rw [e1, e2]
  have e3 : (3 * b + 2) * (3 * b + 1) = 9 * (b * (b + 1)) + 2 := by grind
  have e4 : b * (b + 1) % 2 = 0 := by
    rcases Nat.mod_two_eq_zero_or_one b with hb | hb <;> simp [Nat.mul_mod, Nat.add_mod, hb]
  have e5 : ((3 * (b + 1) : Nat) : Int) * (3 * (b + 1) : Nat) - 3 * (3 * (b + 1) : Nat) = 9 * ((b * (b + 1) : Nat) : Int) := by
    simp only [Int.natCast_mul, Int.natCast_add]; grind
  rw [e3, e5]
  generalize b * (b + 1) = z at *
  omega
end Flag

/-- If every vertex has the same number of edges on each of the three pages, then there are at least `⌊(m - 1) (m - 2) / 6⌋ ⌊(n - 1) (n - 2) / 6⌋` crossings. -/
theorem crossings_balanced (m n : Nat) (D : BookDrawing m n 3) (h : Balanced D) : (m - 1) * (m - 2) / 6 * ((n - 1) * (n - 2) / 6) ≤ crossings D := by
  rcases Nat.eq_zero_or_pos m with hm | hm
  · subst hm; simp
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn; simp
  have h1 := h.1 ⟨0, hm⟩ 0
  have h2 := h.2 ⟨0, hn⟩ 0
  have e1 := third_formula n _ h1.symm (by omega)
  have e2 := third_formula m _ h2.symm (by omega)
  have h3 := balanced_int D h hn
  rw [← e1, ← e2] at h3
  generalize (m - 1) * (m - 2) / 6 = x at *
  generalize (n - 1) * (n - 2) / 6 = y at *
  have e3 : (6 : Int) * (x : Nat) * (6 * (y : Nat)) = 36 * ((x * y : Nat) : Int) := by simp only [Int.natCast_mul]; grind
  rw [e3] at h3
  omega
end BookCrossing
