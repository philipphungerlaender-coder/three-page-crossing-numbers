import BookCrossing.K9.Exact.Facts1
import BookCrossing.K9.Exact.Facts2
import BookCrossing.K9.Exact.Parts1
import BookCrossing.K9.Exact.Parts2
import BookCrossing.K9.Main
/-!
# The 3-page crossing number of `K_{9,n}` for all large `n`

Main result: `crossing_number_K9n_exact`. In a drawing with few crossings and large `n`, all types belong to one of the lists `L1` and `L2`. There every type can be replaced by one of 65 or 49 types
(`Facts1`, `Facts2`), and for these the bound follows by induction on `n` (`Finite/Bound.lean`): a search through all sets of up to 7 types gives the cases `n = 7`, `8` and `9`,
and in the step from `n - 3` to `n` either three types can be removed or a quadratic form gives the bound.
-/
namespace BookCrossing.K9
open BookCrossing BookCrossing.Check BookCrossing.Cyclic BookCrossing.Finite

theorem Exact.cover1 : cover Exact.A1.N Exact.list1 = true := by decide +kernel
theorem Exact.cover2 : cover Exact.A2.N Exact.list2 = true := by decide +kernel
/-- the bound for types from the list `L1` -/
theorem Exact.bound1 {ι : Type} (T : List ι) (co : ι → ι → Int) (e : ι → Ent) (he : ∀ y, y ∈ T → e y ∈ L1) (hco : ∀ y, y ∈ T → ∀ z, z ∈ T → co y z = ((e y).cr 9 (e z) : Int)) (n : Nat) (hT : T.length = n) (h7 : 7 ≤ n) :
    3 * ((n : Int) * n) + ((if n % 3 = 0 then 0 else 6 : Nat) : Int) ≤ 2 * BookCrossing.pairs co T + 9 * n := by
  obtain ⟨m7, m8⟩ := min_costs par1 (fun x hx => parts_mem all1 x hx) Exact.cover1
  obtain ⟨S, s1, s2, s3⟩ := reduce par1.sym red1 T co e (fun y hy => by rw [List.map_fst_zip (by decide +kernel)]; exact he y hy) hco
  have h := bound_all par1.sym m7 m8 good1 cov1a cov1b cov1c q1a q1b q1c n S (by omega) h7 s2
  generalize (if n % 3 = 0 then 0 else 6 : Nat) = r at *
  have h' : ((3 * (n * n) + r : Nat) : Int) ≤ ((2 * cost Exact.A1.D S + 9 * n : Nat) : Int) := Int.ofNat_le.mpr h
  simp only [Int.natCast_add, Int.natCast_mul, Int.cast_ofNat_Int] at h'
  omega
/-- the bound for types from the list `L2` -/
theorem Exact.bound2 {ι : Type} (T : List ι) (co : ι → ι → Int) (e : ι → Ent) (he : ∀ y, y ∈ T → e y ∈ L2) (hco : ∀ y, y ∈ T → ∀ z, z ∈ T → co y z = ((e y).cr 9 (e z) : Int)) (n : Nat) (hT : T.length = n) (h7 : 7 ≤ n) :
    3 * ((n : Int) * n) + ((if n % 3 = 0 then 0 else 6 : Nat) : Int) ≤ 2 * BookCrossing.pairs co T + 9 * n := by
  obtain ⟨m7, m8⟩ := min_costs par2 (fun x hx => parts_mem all2 x hx) Exact.cover2
  obtain ⟨S, s1, s2, s3⟩ := reduce par2.sym red2 T co e (fun y hy => by rw [List.map_fst_zip (by decide +kernel)]; exact he y hy) hco
  have h := bound_all par2.sym m7 m8 good2 cov2a cov2b cov2c q2a q2b q2c n S (by omega) h7 s2
  generalize (if n % 3 = 0 then 0 else 6 : Nat) = r at *
  have h' : ((3 * (n * n) + r : Nat) : Int) ≤ ((2 * cost Exact.A2.D S + 9 * n : Nat) : Int) := Int.ofNat_le.mpr h
  simp only [Int.natCast_add, Int.natCast_mul, Int.cast_ofNat_Int] at h'
  omega

/-- For `n ≥ 1443` the 3-page crossing number of `K_{9,n}` is `9 ⌊(n - 1) (n - 2) / 6⌋`. -/
theorem crossing_number_K9n_exact (n c : Nat) (hn : 1443 ≤ n) (h : IsBookCrossingNumber 9 n 3 c) : c = 9 * ((n - 1) * (n - 2) / 6) := by
  have h0 := (crossing_number_K9n n c h).2
  obtain ⟨⟨D, hD⟩, -⟩ := h
  have h1 : 3 * (n * n) + (if n % 3 = 0 then 0 else 5) ≤ 2 * crossings D + 9 * n := by
    refine CC.lower_of_lists good 1443 42 _ (by decide +kernel) (by split <;> decide +kernel) n hn (fun F T e hF he hco hT => ?_) D
    have key : 3 * ((n : Int) * n) + ((if n % 3 = 0 then 0 else 6 : Nat) : Int) ≤ 2 * BookCrossing.pairs (fun x y => (Ty.co x y : Int)) T + 9 * n := by
      rcases hF with rfl | rfl
      · exact Exact.bound1 T _ e he hco n hT (by omega)
      · exact Exact.bound2 T _ e he hco n hT (by omega)
    have le : ((if n % 3 = 0 then 0 else 5 : Nat) : Int) ≤ ((if n % 3 = 0 then 0 else 6 : Nat) : Int) := by split <;> decide
    exact Int.le_trans (Int.add_le_add_left le _) key
  have h2 := K6.Exact.square_mod n
  have h4 := K6.Exact.square n (by omega)
  rw [hD] at h1
  apply Nat.le_antisymm h0
  split at h1
  · next h3 =>
    obtain ⟨k, rfl⟩ : ∃ k, n = 3 * k := ⟨n / 3, by omega⟩
    have h5 := K6.Exact.square_mod k
    have e : 3 * k * (3 * k) = 9 * (k * k) := by grind
    rw [e] at h1 h4
    omega
  · omega
end BookCrossing.K9
