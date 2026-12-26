import BookCrossing.K8.Main
import BookCrossing.K8.Better
import BookCrossing.K8.Near1
import BookCrossing.K8.Near2
import BookCrossing.K8.Near3
import BookCrossing.K8.Near4
import BookCrossing.K8.Diag_000
import BookCrossing.K8.Diag_001
import BookCrossing.K8.Diag_010
import BookCrossing.K8.Diag_011
import BookCrossing.K8.Diag_012
import BookCrossing.K8.Exact.Facts
import BookCrossing.K8.Exact.Parts
import BookCrossing.K8.Exact.FormsX
import BookCrossing.K8.Exact.FormsY
import BookCrossing.K8.Exact.FormsZ
import BookCrossing.Cyclic.WStable
/-!
# The 3-page crossing number of `K_{8,n}` for large `n`

In a long list of types with the least number of crossings all types belong to a list of 249 types. Each of them can be replaced by one of 145 types, and for these the exact bound follows by induction on `n`
(`Finite/Bound8.lean`): a search through all sets of up to 7 types gives the cases `n ≤ 8`, and in the step from `n - 3` to `n` either three types can be removed or one of 27 quadratic forms gives the bound.
-/
namespace BookCrossing.K8
open BookCrossing BookCrossing.Check BookCrossing.Cyclic

theorem cap_all (d : Nat) (h : d ≤ 8) : Q8.cap d = true := by
  match d, h with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ => decide +kernel
theorem full : Q8.Full where
  ok := ok
  iA := inv_A
  iB := inv_B
  geo := geo
  cap := cap_all
  checks := checks

theorem near_all : ∀ r, r ∈ reps → ∀ d, d ≤ 8 → Q8.near r.1 r.2 F d = true := by
  intro r hr d hd
  simp only [reps, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact near0 d hd
  · exact near1 d hd
  · exact near2 d hd
  · exact near3 d hd
  · exact near4 d hd
  · exact near5 d hd
  · exact near6 d hd
  · exact near7 d hd
  · exact near8 d hd
  · exact near9 d hd
  · exact near10 d hd
  · exact near11 d hd
theorem opt_all : ∀ r, r ∈ reps → ∀ w, w ∈ words → Q8.optT 4294967296 (fun i => act w (uncode r.1 i)) = true := by decide +kernel

theorem diag_all : ∀ f : Nat → Nat, (∀ i, i < 8 → f i < 3) → (∃ r, r ∈ reps ∧ Norm 8 r.1 f) ∨ 1 ≤ Q8.sl 0 f f := by
  have use : ∀ c, allI (Q8.diagT (reps.map Prod.fst)) 5 c = true → ∀ f : Nat → Nat, (∀ i, i < 8 → f i < 3) → c + code 5 f = code 8 f →
      (∃ r, r ∈ reps ∧ Norm 8 r.1 f) ∨ 1 ≤ Q8.sl 0 f f := by
    intro c hc f hf e
    have h1 := allI_sound _ 5 c hc f fun i hi => hf i (by omega)
    rcases full.diag_sound h1 f hf e with ⟨a, h2, h3⟩ | h2
    · obtain ⟨r, h4, h5⟩ := List.mem_map.mp h2
      exact .inl ⟨r, h4, by rw [h5]; exact h3⟩
    · exact .inr h2
  have hc : ∀ f : Nat → Nat, code 8 f = f 7 * 3 ^ 7 + f 6 * 3 ^ 6 + f 5 * 3 ^ 5 + code 5 f := fun f => by
    show code 5 f + f 5 * 3 ^ 5 + f 6 * 3 ^ 6 + f 7 * 3 ^ 7 = _
    omega
  refine five_patterns 5 (fun f => (∃ r, r ∈ reps ∧ Norm 8 r.1 f) ∨ 1 ≤ Q8.sl 0 f f) (fun f hf h => ?_) (fun f hf h => ?_) (fun x y z hm f hf hx hy hz => ?_)
  · rcases h with ⟨r, h1, w, h2⟩ | h
    · exact .inl ⟨r, h1, true :: w, h2⟩
    · right; rw [← full.sl_act 0 [true] hf hf]; exact h
  · rcases h with ⟨r, h1, w, h2⟩ | h
    · exact .inl ⟨r, h1, false :: w, h2⟩
    · right; rw [← full.sl_act 0 [false] hf hf]; exact h
  · have hx : f 7 = x := hx
    have hy : f 6 = y := hy
    simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
    rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact use _ diag_000 f hf (by rw [hc f, hx, hy, hz])
    · exact use _ diag_001 f hf (by rw [hc f, hx, hy, hz])
    · exact use _ diag_010 f hf (by rw [hc f, hx, hy, hz])
    · exact use _ diag_011 f hf (by rw [hc f, hx, hy, hz])
    · exact use _ diag_012 f hf (by rw [hc f, hx, hy, hz])

/-! ### The bound for the short list -/
namespace Exact
open BookCrossing.Finite
theorem chain3 : chain A.N list3 0 0 = true := by decide +kernel
/-- every list of `n ≥ 4` types from the short list has at least the stated number of crossings -/
theorem bound {ι : Type} (T : List ι) (co : ι → ι → Int) (e : ι → Ent) (he : ∀ y, y ∈ T → e y ∈ F) (hco : ∀ y, y ∈ T → ∀ z, z ∈ T → co y z = ((e y).cr 8 (e z) : Int)) (hT : 4 ≤ T.length) :
    ∃ c : Nat, (c : Int) ≤ BookCrossing.pairs co T ∧ B8 T.length c := by
  obtain ⟨m4, m5, m6, m7, m8⟩ := costs8 par (fun x hx => parts_mem all1 x hx) chain0 (fun x hx => parts_mem all2 x hx) chain0 (fun x hx => parts_mem all3 x hx) chain3
  obtain ⟨S, s1, s2, s3⟩ := reduce par.sym red T co e (fun y hy => by rw [List.map_fst_zip (by decide +kernel)]; exact he y hy) hco
  refine ⟨Finite.cost A.D S, s3, ?_⟩
  refine bound8 par.sym m4 m5 m6 m7 m8 ⟨X1, Y1, Z1⟩ ⟨X2, Y2, Z2⟩ ⟨X3, Y3, Z3⟩ (fun P hP => ?_) (fun a ha b hb c hc => ?_) T.length S s1 hT s2
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hP
    rcases hP with rfl | rfl | rfl
    · exact good1
    · exact good2
    · exact good3
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at ha hb hc
    rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;> rcases hc with rfl | rfl | rfl
    · exact xxx
    · exact xxy
    · exact xxz
    · exact xyx
    · exact xyy
    · exact xyz
    · exact xzx
    · exact xzy
    · exact xzz
    · exact yxx
    · exact yxy
    · exact yxz
    · exact yyx
    · exact yyy
    · exact yyz
    · exact yzx
    · exact yzy
    · exact yzz
    · exact zxx
    · exact zxy
    · exact zxz
    · exact zyx
    · exact zyy
    · exact zyz
    · exact zzx
    · exact zzy
    · exact zzz
end Exact

/-- For large `n` every 3-page drawing of `K_{8,n}` has at least `(7 n² - 21 n - 6 + r) / 6` crossings with `r = 0`, `2`, `8` for `n ≡ 0`, `1`, `2` modulo 3. -/
theorem lower_bound_large : ∃ N : Nat, ∀ n : Nat, N ≤ n → ∀ D : BookDrawing 8 n 3, Finite.B8 n (crossings D) := by
  obtain ⟨N, hN⟩ := full.short_list (s := 28) (w0 := 4294967296) (by decide) (by decide) self (by decide) reps F opt_all diag_all (by decide) near_all
  refine ⟨N + 4, fun n hn D => ?_⟩
  obtain ⟨T0, h1, h2⟩ := exists_types_pairs (by decide) n D
  obtain ⟨T1, h3, h4⟩ := exists_types_pairs (by decide) n (Flag.drawing 8 n)
  obtain ⟨T, h5, h6⟩ := exists_isMinP (WC.coI 8) (fun _ _ => Int.natCast_nonneg _) T0
  have h7 : pairs (WC.coI 8) T ≤ crossings D := Int.le_trans (h6 T0 h5.symm) h2
  have h8 : pairs (WC.coI 8) T ≤ crossings (Flag.drawing 8 n) := Int.le_trans (h6 T1 (by rw [h3, h5, h1])) h4
  have h9 : crossings (Flag.drawing 8 n) ≤ 7 * ((n - 1) * (n - 2) / 6) := Flag.drawing_crossings 8 n
  have h10 : 6 * ((n - 1) * (n - 2) / 6) ≤ n * n := Nat.le_trans (Nat.mul_div_le _ 6) (Nat.mul_le_mul (Nat.sub_le n 1) (Nat.sub_le n 2))
  have e0 : T.length = n := h5.trans h1
  have e1 : (T.length : Int) * T.length = ((n * n : Nat) : Int) := by rw [e0, Int.natCast_mul]
  have h13 : (3 : Int) * (2 * pairs (WC.coI 8) T) ≤ 7 * ((T.length : Int) * T.length) := by rw [e1]; omega
  have h14 : N ≤ T.length := by rw [e0]; omega
  obtain ⟨e, he, hc⟩ := hN T h6 h13 h14
  obtain ⟨c, c1, c2⟩ := Exact.bound T (WC.coI 8) e he hc (by omega)
  rw [e0] at c2
  have h15 : c ≤ crossings D := by omega
  unfold Finite.B8 at c2 ⊢; omega

theorem mul_self_mod (n : Nat) : n * n % 2 = n % 2 := by
  rcases Nat.mod_two_eq_zero_or_one n with h | h <;> simp [Nat.mul_mod, h]
theorem closed (n : Nat) (hn : 2 ≤ n) : (n - 1) * (n - 2) + 3 * n = n * n + 2 := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
  have e1 : k + 2 - 1 = k + 1 := rfl
  have e2 : k + 2 - 2 = k := rfl
  rw [e1, e2]; grind

/-- For all large `n` the 3-page crossing number of `K_{8,n}` is smaller than `7 ⌊(n - 1) (n - 2) / 6⌋`: by 1 if `n ≡ 0`, by 3 if `n ≡ 1`, and by 2 if `n ≡ 2` modulo 3. -/
theorem crossing_number_K8n_large : ∃ N : Nat, ∀ n c : Nat, N ≤ n → IsBookCrossingNumber 8 n 3 c →
    c + (if n % 3 = 0 then 1 else if n % 3 = 1 then 3 else 2) = 7 * ((n - 1) * (n - 2) / 6) := by
  obtain ⟨N, hN⟩ := lower_bound_large
  refine ⟨N + 4, fun n c hn h => ?_⟩
  obtain ⟨⟨D, hD⟩, hmin⟩ := h
  have h1 := hN n (by omega) D
  rw [hD] at h1
  obtain ⟨D', h2⟩ := better n (by omega)
  have h3 := hmin D'
  have h4 := closed n (by omega)
  have h5 := mul_self_mod n
  have h6 : n * n % 3 = (n % 3) * (n % 3) % 3 := Nat.mul_mod n n 3
  unfold Finite.B8 Finite.r8 at h1
  generalize (n - 1) * (n - 2) = p at *
  generalize n * n = q at *
  have h7 : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
  rcases h7 with h7 | h7 | h7 <;> rw [h7] at h1 h2 h6 ⊢ <;> simp at h1 h2 h6 ⊢ <;> omega
end BookCrossing.K8
