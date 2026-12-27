import BookCrossing.Every.Pages
import BookCrossing.Order.Sum
/-! A weighted sum of a subadditive sequence: the values close to the end are bounded by the values at half of the distance. -/
namespace BookCrossing.Every
open BookCrossing.Order

theorem S_cast (F : Nat → Nat) : ∀ n, S n (fun i => ((F i : Nat) : Int)) = ((sumN n F : Nat) : Int)
  | 0 => rfl
  | n + 1 => by rw [S_succ, S_cast F n]; exact (Int.natCast_add _ _).symm

/-- twelve times the weight `p (p + 1 - e)⁺` minus five times the weight `(r - e) (r + 1 - e)`, for `r = 4 t` and `p = 3 t` -/
def ker (t e : Nat) : Int := 36 * (t : Int) * ((3 * t + 1 - e : Nat) : Int) - 5 * (((4 * t - e : Nat) : Int) * ((4 * t + 1 - e : Nat) : Int))

theorem ker_low {t e : Nat} (h : e ≤ 3 * t + 1) : ker t e = 28 * ((t : Int) * t) + 16 * t + 4 * ((t : Int) * e) + 5 * e - 5 * ((e : Int) * e) := by
  unfold ker
  rcases Nat.lt_or_ge (4 * t) e with h1 | h1
  · have h2 : t = 0 := by omega
    subst h2
    have h3 : e = 1 := by omega
    subst h3; rfl
  · rw [show ((3 * t + 1 - e : Nat) : Int) = 3 * t + 1 - e by omega, show ((4 * t - e : Nat) : Int) = 4 * t - e by omega, show ((4 * t + 1 - e : Nat) : Int) = 4 * t + 1 - e by omega]
    grind
theorem ker_high {t e : Nat} (h : 3 * t + 1 ≤ e) (h1 : e ≤ 4 * t) : ker t e = - 5 * ((4 * (t : Int) - e) * (4 * t + 1 - e)) := by
  unfold ker
  rw [show ((3 * t + 1 - e : Nat) : Int) = 0 by omega, show ((4 * t - e : Nat) : Int) = 4 * t - e by omega, show ((4 * t + 1 - e : Nat) : Int) = 4 * t + 1 - e by omega]
  grind
theorem ker_nonneg {t u : Nat} (h : u ≤ 2 * t) : 0 ≤ ker t u := by
  rw [ker_low (by omega)]
  have h1 : 0 ≤ ((2 * t : Int) - u) * u := Int.mul_nonneg (by omega) (by omega)
  have h2 : 0 ≤ ((2 * t : Int) - u) * t := Int.mul_nonneg (by omega) (by omega)
  have h3 : 0 ≤ (t : Int) * t := Int.mul_nonneg (by omega) (by omega)
  have e1 : ((2 * t : Int) - u) * u = 2 * ((t : Int) * u) - (u : Int) * u := by grind
  have e2 : ((2 * t : Int) - u) * t = 2 * ((t : Int) * t) - (t : Int) * u := by grind
  omega
theorem ker_aux {t e : Nat} {i : Int} (hi : i = -1 ∨ i = 0 ∨ i = 1) (h2 : e ≤ 4 * t) : -40 * (t : Int) - 40 ≤ 10 * (e * i) - 8 * (t * i) - 10 * i - 5 * (i * i) := by
  rcases hi with h | h | h <;> rw [h] <;> omega
/-- the weight at `e` is at most a quarter of the weight at half of the distance -/
theorem ker_half {t u : Nat} {i : Int} {e : Nat} (hi : i = -1 ∨ i = 0 ∨ i = 1) (he : 2 * (u : Int) = e - i) (h1 : 2 * t ≤ e) (h2 : e ≤ 4 * t) (h0 : 1 ≤ t) : 0 ≤ ker t u + 4 * ker t e := by
  have hu : u ≤ 2 * t := by omega
  have ht : 0 ≤ (t : Int) * t := Int.mul_nonneg (by omega) (by omega)
  have k1 : 4 * ker t u = 112 * ((t : Int) * t) + 64 * t + 8 * (t * (2 * u)) + 10 * (2 * u) - 5 * ((2 * u) * (2 * u)) := by
    rw [ker_low (e := u) (by omega)]; grind
  rw [he] at k1
  have k2 : 4 * ker t u = 112 * ((t : Int) * t) + 64 * t + 8 * ((t : Int) * e) - 8 * (t * i) + 10 * e - 10 * i - 5 * ((e : Int) * e) + 10 * (e * i) - 5 * (i * i) := by rw [k1]; grind
  have k3 := ker_aux hi h2
  clear hi k1 hu
  generalize (e : Int) * i = ei at *
  generalize (t : Int) * i = ti at *
  generalize i * i = ii at *
  rcases Nat.lt_or_ge (3 * t) e with h | h
  · have k4 := ker_high (t := t) (e := e) (by omega) h2
    have a1 : 0 ≤ ((e : Int) - 3 * t - 1) * (4 * t - e) := Int.mul_nonneg (by omega) (by omega)
    have a2 : 0 ≤ ((e : Int) - 3 * t - 1) * t := Int.mul_nonneg (by omega) (by omega)
    have b1 : ((e : Int) - 3 * t - 1) * (4 * t - e) = 7 * ((t : Int) * e) - (e : Int) * e + e - 12 * ((t : Int) * t) - 4 * t := by grind
    have b2 : ((e : Int) - 3 * t - 1) * t = (t : Int) * e - 3 * ((t : Int) * t) - t := by grind
    have b3 : (4 * (t : Int) - e) * (4 * t + 1 - e) = 16 * ((t : Int) * t) + 4 * t - 8 * ((t : Int) * e) - e + (e : Int) * e := by grind
    rw [b1] at a1; rw [b2] at a2; rw [b3] at k4
    omega
  · have k4 := ker_low (t := t) (e := e) (by omega)
    have a1 : 0 ≤ ((e : Int) - 2 * t) * (3 * t - e) := Int.mul_nonneg (by omega) (by omega)
    have a2 : 0 ≤ (3 * (t : Int) - e) * t := Int.mul_nonneg (by omega) (by omega)
    have b1 : ((e : Int) - 2 * t) * (3 * t - e) = 5 * ((t : Int) * e) - (e : Int) * e - 6 * ((t : Int) * t) := by grind
    have b2 : (3 * (t : Int) - e) * t = 3 * ((t : Int) * t) - (t : Int) * e := by grind
    rw [b1] at a1; rw [b2] at a2
    omega

section
variable (a : Nat → Nat) (ha : ∀ u v, a (u + v) ≤ a u + a v)
include ha
/-- one odd and one even distance -/
theorem ker_pair {t u : Nat} (h0 : 1 ≤ t) (h1 : t ≤ u) (h2 : u < 2 * t) : 0 ≤ ker t u * a u + ker t (u + 1) * a (u + 1) + 4 * (ker t (2 * u + 1) * a (2 * u + 1)) := by
  have c1 := ker_nonneg (t := t) (u := u) (by omega)
  have c2 := ker_nonneg (t := t) (u := u + 1) (by omega)
  have b1 := ker_half (t := t) (u := u) (i := 1) (e := 2 * u + 1) (by omega) (by omega) (by omega) (by omega) h0
  have b2 := ker_half (t := t) (u := u + 1) (i := -1) (e := 2 * u + 1) (by omega) (by omega) (by omega) (by omega) h0
  have hs : a (2 * u + 1) ≤ a u + a (u + 1) := by have := ha u (u + 1); rwa [show u + (u + 1) = 2 * u + 1 by omega] at this
  generalize ker t (2 * u + 1) = K at *
  rcases Int.le_total 0 K with h | h
  · have := Int.mul_nonneg c1 (Int.natCast_nonneg (a u)); have := Int.mul_nonneg c2 (Int.natCast_nonneg (a (u + 1))); have := Int.mul_nonneg h (Int.natCast_nonneg (a (2 * u + 1)))
    omega
  · have d1 := Int.mul_nonneg (show 0 ≤ -K by omega) (show (0 : Int) ≤ (a u : Int) + a (u + 1) - a (2 * u + 1) by omega)
    have d2 := Int.mul_nonneg b1 (Int.natCast_nonneg (a u))
    have d3 := Int.mul_nonneg b2 (Int.natCast_nonneg (a (u + 1)))
    have e1 : -K * ((a u : Int) + a (u + 1) - a (2 * u + 1)) = K * a (2 * u + 1) - K * a u - K * a (u + 1) := by grind
    have e2 : (ker t u + 4 * K) * a u = ker t u * a u + 4 * (K * a u) := by grind
    have e3 : (ker t (u + 1) + 4 * K) * a (u + 1) = ker t (u + 1) * a (u + 1) + 4 * (K * a (u + 1)) := by grind
    rw [e1] at d1; rw [e2] at d2; rw [e3] at d3
    omega
theorem ker_even {t u : Nat} (h0 : 1 ≤ t) (h1 : t ≤ u) (h2 : u ≤ 2 * t) : 0 ≤ ker t u * a u + 2 * (ker t (2 * u) * a (2 * u)) := by
  have c1 := ker_nonneg (t := t) (u := u) (by omega)
  have b1 := ker_half (t := t) (u := u) (i := 0) (e := 2 * u) (by omega) (by omega) (by omega) (by omega) h0
  have hs : a (2 * u) ≤ a u + a u := by have := ha u u; rwa [show u + u = 2 * u by omega] at this
  generalize ker t (2 * u) = K at *
  rcases Int.le_total 0 K with h | h
  · have := Int.mul_nonneg c1 (Int.natCast_nonneg (a u)); have := Int.mul_nonneg h (Int.natCast_nonneg (a (2 * u)))
    omega
  · have d1 := Int.mul_nonneg (show 0 ≤ -K by omega) (show (0 : Int) ≤ 2 * (a u : Int) - a (2 * u) by omega)
    have d2 := Int.mul_nonneg b1 (Int.natCast_nonneg (a u))
    have e1 : -K * (2 * (a u : Int) - a (2 * u)) = K * a (2 * u) - 2 * (K * a u) := by grind
    have e2 : (ker t u + 4 * K) * a u = ker t u * a u + 4 * (K * a u) := by grind
    rw [e1] at d1; rw [e2] at d2
    omega
/-- the terms with a distance of more than `2 t` -/
theorem ker_upper {t : Nat} (h0 : 1 ≤ t) : ∀ s, s < t →
    0 ≤ 4 * S (2 * s + 1) (fun j => ker t (2 * t + 1 + j) * a (2 * t + 1 + j)) + 4 * S (s + 1) (fun j => ker t (t + j) * a (t + j)) + ker t (t + s + 1) * a (t + s + 1)
  | 0, _ => by
    have h := ker_pair a ha (t := t) (u := t) h0 (by omega) (by omega)
    have := Int.mul_nonneg (ker_nonneg (t := t) (u := t) (by omega)) (Int.natCast_nonneg (a t))
    have e1 : S (2 * 0 + 1) (fun j => ker t (2 * t + 1 + j) * a (2 * t + 1 + j)) = ker t (2 * t + 1) * a (2 * t + 1) := Int.zero_add _
    have e2 : S (0 + 1) (fun j => ker t (t + j) * a (t + j)) = ker t t * a t := Int.zero_add _
    rw [e1, e2, show t + 0 + 1 = t + 1 from rfl]
    omega
  | s + 1, hs => by
    have ih := ker_upper h0 s (by omega)
    have h1 := ker_even a ha (t := t) (u := t + s + 1) h0 (by omega) (by omega)
    have h2 := ker_pair a ha (t := t) (u := t + s + 1) h0 (by omega) (by omega)
    have e1 : S (2 * (s + 1) + 1) (fun j => ker t (2 * t + 1 + j) * a (2 * t + 1 + j)) = S (2 * s + 1) (fun j => ker t (2 * t + 1 + j) * a (2 * t + 1 + j)) +
        ker t (2 * (t + s + 1)) * a (2 * (t + s + 1)) + ker t (2 * (t + s + 1) + 1) * a (2 * (t + s + 1) + 1) := by
      rw [show 2 * (s + 1) + 1 = 2 * s + 1 + 1 + 1 by omega]
      show _ + ker t (2 * t + 1 + (2 * s + 1)) * a (2 * t + 1 + (2 * s + 1)) + ker t (2 * t + 1 + (2 * s + 1 + 1)) * a (2 * t + 1 + (2 * s + 1 + 1)) = _
      rw [show 2 * t + 1 + (2 * s + 1) = 2 * (t + s + 1) by omega, show 2 * t + 1 + (2 * s + 1 + 1) = 2 * (t + s + 1) + 1 by omega]
    have e2 : S (s + 1 + 1) (fun j => ker t (t + j) * a (t + j)) = S (s + 1) (fun j => ker t (t + j) * a (t + j)) + ker t (t + s + 1) * a (t + s + 1) := rfl
    rw [e1, e2, show t + (s + 1) + 1 = t + s + 1 + 1 by omega]
    omega
/-- the weighted sum is not negative -/
theorem ker_sum (t : Nat) (h0 : 1 ≤ t) : 0 ≤ S (4 * t) fun e => ker t e * a e := by
  obtain ⟨s, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
  have h := ker_upper a ha (t := s + 1) h0 s (by omega)
  have e0 : 4 * (s + 1) = (s + 1) + ((s + 1) + (1 + (2 * s + 1))) := by omega
  rw [show S (4 * (s + 1)) (fun e => ker (s + 1) e * a e) = S ((s + 1) + ((s + 1) + (1 + (2 * s + 1)))) (fun e => ker (s + 1) e * a e) by rw [← e0],
    S_append _ (s + 1) _, S_append _ (s + 1) _, S_append _ 1 _]
  have h1 : 0 ≤ S (s + 1) fun e => ker (s + 1) e * a e := S_nonneg fun e he => Int.mul_nonneg (ker_nonneg (by omega)) (Int.natCast_nonneg _)
  have e1 : S 1 (fun i => ker (s + 1) (s + 1 + (s + 1 + i)) * a (s + 1 + (s + 1 + i))) = ker (s + 1) (s + 1 + s + 1) * a (s + 1 + s + 1) := by
    simp only [S, Int.zero_add, Nat.add_zero]
    rw [show s + 1 + (s + 1) = s + 1 + s + 1 by omega]
  have e2 : (S (2 * s + 1) fun i => ker (s + 1) (s + 1 + (s + 1 + (1 + i))) * a (s + 1 + (s + 1 + (1 + i)))) = S (2 * s + 1) fun j => ker (s + 1) (2 * (s + 1) + 1 + j) * a (2 * (s + 1) + 1 + j) := by
    congr 1; funext i
    rw [show s + 1 + (s + 1 + (1 + i)) = 2 * (s + 1) + 1 + i by omega]
  rw [e1, e2]
  have h2 := Int.mul_nonneg (ker_nonneg (t := s + 1) (u := s + 1 + s + 1) (by omega)) (Int.natCast_nonneg (a (s + 1 + s + 1)))
  omega
end
end BookCrossing.Every
