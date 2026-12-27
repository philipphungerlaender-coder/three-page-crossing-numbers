import BookCrossing.Square.Full
import BookCrossing.Wide.Start
import BookCrossing.Few.Both
import BookCrossing.Few.Mirror
/-!
# The lower bound if the number of wrong edges is bounded by a constant

`Few C`: the number of wrong edges between opposite groups is at most `C`, no group is too large, and no pairs are in the wrong order. Then all numbers that depend on `C` are small against `a` and `b`.
If two vertices are missing in one group of the first part, but in no group of the second part, then `Cor3.master_sharp` applies (`Few.corner`). `Few.lower` treats all cases.
-/
namespace BookCrossing.Stable
open BookCrossing BookCrossing.Num BookCrossing.Flag BookCrossing.Ratio

/-- `10 ^ 24` -/
local notation "𝓔" => (1000000000000000000000000 : Int)

/-- the numbers if `B_{c+2}` has `b` vertices, but another group of the second part has not: then other numbers `k` and `l` are better -/
theorem more_num {m n a b K K' : Nat} {C T N M : Int} (hm : m + 2 = 3 * a) (hn : n + 1 = 3 * b ∨ n + 2 = 3 * b) (hK : (K : Int) ≤ C) (hK' : (K' : Int) ≤ C) (hC : 1 ≤ C) (ha : 𝓔 * (C * C) ≤ a)
    (hM : 2 * M ≤ K * K + K' * K') (h : T + 4 * (((a : Int) - 1) * (K * K + K' * K')) - 4 * ((K + K') * b) + 4 * (K * K') ≤ 4 * N + 4 * M) : ∃ k l : Nat, T ≤ 4 * N + 4 * w m n k l := by
  by_cases z : K = 0 ∧ K' = 0
  · obtain ⟨rfl, rfl⟩ := z
    refine ⟨0, 0, ?_⟩
    rw [w_zero]
    simp only [Int.ofNat_zero, Int.mul_zero, Int.add_zero, Int.zero_mul] at *
    omega
  · -- the larger one of the two numbers comes first
    have key : ∀ K K' : Nat, K' ≤ K → 1 ≤ K → (K : Int) ≤ C → 2 * M ≤ K * K + K' * K' → T + 4 * (((a : Int) - 1) * (K * K + K' * K')) - 4 * ((K + K') * b) + 4 * (K * K') ≤ 4 * N + 4 * M → T ≤ 4 * N + 4 * w m n K K' := fun K K' h1 h2 h3 h4 h => by
      have q1 := Int.mul_le_mul h3 h3 (by omega) (by omega)
      have q2 : (K' : Int) * K' ≤ K * K := Int.mul_le_mul (by omega) (by omega) (by omega) (by omega)
      have q3 : (K : Int) * 1 ≤ K * K := Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
      have q4 := Int.mul_le_mul_of_nonneg_left (by omega : (1 : Int) ≤ K) (by omega : 0 ≤ (a : Int) - 1)
      have q5 := Int.mul_nonneg (by omega : 0 ≤ (a : Int) - 1) (by omega : (0 : Int) ≤ K')
      have e1 : ((b : Int) - 1) * (K + K') - (a - 1) * (K * K - K + K' * K' - K') - K * K' = (K + K') * b - (K + K') - (a - 1) * (K * K + K' * K') + (a - 1) * K + (a - 1) * K' - K * K' := by grind
      have e2 : ((b : Int) - 1) * (K + K') - (a - 1) * (K * K - K + K' * K') - K * K' = (K + K') * b - (K + K') - (a - 1) * (K * K + K' * K') + (a - 1) * K - K * K' := by grind
      have wl := w_low (n := n) (b := b) hm K K'
      rw [e1, e2] at wl
      rcases hn with hn | hn
      · have := wl.2.1 hn; omega
      · have := wl.2.2 hn; omega
    rcases Nat.le_total K' K with g | g
    · exact ⟨K, K', key K K' g (by omega) hK hM h⟩
    · refine ⟨K', K, key K' K g (by omega) hK' (by omega) ?_⟩
      have e1 : (K' : Int) * K' + K * K = K * K + K' * K' := Int.add_comm _ _
      have e2 : (K' : Int) * K = K * K' := Int.mul_comm _ _
      have e3 : (K' : Int) + K = K + K' := Int.add_comm _ _
      rw [e1, e2, e3]; exact h

section
variable {m n L a b : Nat} {C : Int} {D : BookDrawing m n 3} {sb : Fin n → Nat} {sa : Fin m → Nat}
/-- **Two vertices are missing in one group of the first part**, and at most one in each group of the second part. -/
theorem Few.corner (h : Few C L a b D sb sa) (hC : 1 ≤ C) (hL : 𝓔 ≤ L) (ha : 𝓔 * (C * C) ≤ a) (hb : 𝓔 * (C * C) ≤ b) (hba : (b : Int) ≤ C * a) (hm : m + 2 = 3 * a) (hn : n ≤ 3 * b) (hn2 : 3 * b ≤ n + 2)
    {c : Nat} (hc : c < 3) (t0 : dev (ga sa) a c = -2) (t1 : dev (ga sa) a (pl c 1) = 0) (t2 : dev (ga sa) a (pl c 2) = 0) (hu : ∀ j, j < 3 → -1 ≤ dev (gb sb) b j)
    (h4 : 4 * (crossings D : Int) ≤ tri a (3 * a - m) * tri b (3 * b - n)) : ∃ k l : Nat, tri a (3 * a - m) * tri b (3 * b - n) ≤ 4 * (crossings D : Int) + 4 * w m n k l := by
  have CC : C * 1 ≤ C * C := Int.mul_le_mul_of_nonneg_left hC (by omega)
  have aa := Int.mul_le_mul_of_nonneg_right (by omega : C ≤ a) (by omega : 0 ≤ (a : Int))
  have sm : ((C.toNat : Nat) : Int) = C := Int.toNat_of_nonneg (by omega)
  have two : C ≤ ((2 ^ C.toNat : Nat) : Int) := by have := @Nat.lt_two_pow_self C.toNat; omega
  -- the structure
  have z : Drw C L a b D sb sa :=
    ⟨h.near, ⟨hC, ⟨C.toNat, by omega, two, by rw [sm]; omega⟩, by omega, hL, by rw [Int.mul_comm]; exact hba⟩, h.hX, by rw [h.hY]; omega,
      fun j hj => by have := Int.mul_nonneg (by omega : 0 ≤ (a : Int)) (by have := hu j hj; omega : 0 ≤ dev (gb sb) b j + 1); omega, h.hM, hm, hn, hn2, h4⟩
  obtain ⟨p, s, q⟩ := z.cor hc t0 t1 t2
  have q : Cor3 C L a b D sb sa c _ _ _ p s := ⟨q, h.hI, by omega⟩
  obtain ⟨μ, hμ⟩ : ∃ μ, μ = -dev (gb sb) b c := ⟨_, rfl⟩
  obtain ⟨τ, hτ⟩ : ∃ τ, τ = -dev (gb sb) b (pl c 1) := ⟨_, rfl⟩
  obtain ⟨β, hβ⟩ : ∃ β, β = -dev (gb sb) b (pl c 2) := ⟨_, rfl⟩
  have up := fun j (hj : j < 3) => dev_neg h.hY hj
  have d0 : μ = 0 ∨ μ = 1 := by have := hu c hc; have := up c hc; omega
  have d1 : τ = 0 ∨ τ = 1 := by have := hu _ (pl_lt c 1); have := up _ (pl_lt c 1); omega
  have d2 : β = 0 ∨ β = 1 := by have := hu _ (pl_lt c 2); have := up _ (pl_lt c 2); omega
  rw [← hμ, ← hτ, ← hβ] at q
  clear hμ hτ hβ
  have sum := q.sum
  -- the numbers of special edges
  obtain ⟨k0, l0, kl⟩ := q.kl
  obtain ⟨K, hK⟩ : ∃ K : Nat, (K : Int) = ct (OS D sb sa p) := ⟨_, Int.toNat_of_nonneg k0⟩
  obtain ⟨K', hK'⟩ : ∃ K' : Nat, (K' : Int) = ct (OS (Stable.mir D) (fun v => 6 - sb v) (fun s => 6 - sa s) s) := ⟨_, Int.toNat_of_nonneg l0⟩
  rw [← hK] at k0 kl
  rw [← hK'] at l0 kl
  have s1 := Int.mul_le_mul (by omega : (K : Int) ≤ C) (by omega : (K : Int) ≤ C) k0 (by omega)
  have s2 := Int.mul_le_mul (by omega : (K' : Int) ≤ C) (by omega : (K' : Int) ≤ C) l0 (by omega)
  -- the surplus
  have sp : 5 * (100 * SP D sb sa a b c) < a * b := by
    have t := z.surplus_le
    have rot := h.near.surplus_rot hc
    have n1 := SXB_nonneg (D := D) (sb := sb) (sa := sa) a c
    have n2 := SXB_nonneg (D := D) (sb := sb) (sa := sa) a (pl c 1)
    have k1 := Int.mul_le_mul_of_nonneg_right (by omega : 10000 * C ≤ a) (by omega : 0 ≤ (b : Int))
    have e : 10000 * C * (b : Int) = 10000 * (b * C) := by grind
    have := Int.mul_pos (by omega : 0 < (b : Int)) (by omega : 0 < C)
    unfold SP; omega
  have v0 : vq μ τ β = 0 := by rcases d0 with rfl | rfl <;> rcases d1 with rfl | rfl <;> rcases d2 with rfl | rfl <;> rfl
  obtain ⟨e, he⟩ : ∃ e : Nat, (e : Int) = pos (β - τ) := ⟨_, Int.toNat_of_nonneg (pos_nonneg _)⟩
  obtain ⟨e', he'⟩ : ∃ e' : Nat, (e' : Int) = pos (β - μ) := ⟨_, Int.toNat_of_nonneg (pos_nonneg _)⟩
  have M := q.master_sharp (q := 100) hK hK' (by omega) (by omega) (by omega) (by omega) sp (by rw [v0]; omega) rfl rfl he he' (fun _ => by omega) fun _ => by omega
  have cr : 2 * (μ * μ + τ * τ + β * β - (3 * (b : Int) - n)) = 0 := by rcases d0 with rfl | rfl <;> rcases d1 with rfl | rfl <;> rcases d2 with rfl | rfl <;> omega
  rw [q.corr_eq, cr, v0] at M
  by_cases g : τ ≤ β ∧ μ ≤ β
  · -- the drawing is one of the drawings of the formula
    obtain ⟨d, hd⟩ : ∃ d, n + d = 3 * b := ⟨3 * b - n, by omega⟩
    have r : Row d 0 μ τ β := by
      have hd' : (d : Int) = μ + τ + β := by omega
      rcases (by omega : d = 0 ∨ d = 1 ∨ d = 2) with rfl | rfl | rfl <;> rcases d0 with rfl | rfl <;> rcases d1 with rfl | rfl <;> rcases d2 with rfl | rfl <;> first | (exfalso; omega) | decide
    have more := (r.num (by omega) (by decide)).2.1
    rw [v0] at more
    have p1 : pos (β - τ) = β - τ := pos_of_nonneg (by omega)
    have p2 : pos (β - μ) = β - μ := pos_of_nonneg (by omega)
    rw [p1] at he M
    rw [p2] at he' M
    obtain ⟨k', l', _, w⟩ := r.saving (n := n) (b := b) (K := K) (K' := K') hm hd (by omega) (by decide) (by omega) he he'
    refine ⟨k', l', ?_⟩
    rw [saving_zero m n k' l' (by omega)] at w
    exact best_num M rfl (by omega) w
  · have p1 : pos (β - τ) = 0 := by unfold pos; omega
    have p2 : pos (β - μ) = 0 := by unfold pos; omega
    have b1 := bonus_le e K
    have b2 := bonus_le e' K'
    obtain rfl : β = 0 := by omega
    rw [p1, p2] at M
    refine more_num (a := a) (b := b) (K := K) (K' := K') (C := C) (M := (max (bonus e K) (bonus e' K') : Nat)) hm (by omega) (by omega) (by omega) hC ha (by omega) ?_
    rw [Int.mul_zero, Int.mul_zero, Int.mul_zero, Int.zero_mul] at M
    omega

/-- All numbers are large compared with the bound `C` for the number of wrong edges between opposite groups. -/
structure Large (C : Int) (L a b : Nat) : Prop where
  hC : 1 ≤ C
  hL : 𝓔 ≤ L
  ha : 𝓔 * (C * (C * C)) ≤ a
  hb : 𝓔 * (C * (C * C)) ≤ b
theorem Large.num {L a b : Nat} (z : Large C L a b) : 𝓔 * C ≤ 𝓔 * (C * C) ∧ 𝓔 * (C * C) ≤ a ∧ 𝓔 * (C * C) ≤ b ∧ KC C ≤ 100 * (C * (C * C)) := by
  have hC := z.hC
  have ha := z.ha
  have hb := z.hb
  have c1 := Int.mul_le_mul_of_nonneg_left hC (by omega : 0 ≤ C)
  have c2 := Int.mul_le_mul_of_nonneg_left c1 (by omega : 0 ≤ C)
  rw [Int.mul_one] at c1 c2
  have e : KC C = 48 * (C * (C * C)) + 28 * (C * C) + 8 := by unfold KC; grind
  exact ⟨by omega, by omega, by omega, by omega⟩
/-- the additional crossings are more than `(a + b + 1) C` if `b ≤ C a` -/
theorem Large.sq {L a b : Nat} (z : Large C L a b) (hba : (b : Int) ≤ C * a) : 1000 * (((a : Int) + b + 1) * C + KC C) ≤ a * a := by
  have hC := z.hC
  have ha := z.ha
  have k := z.num
  have c1 := Int.mul_le_mul_of_nonneg_left hC (by omega : 0 ≤ C)
  have a0 : (0 : Int) ≤ a := by omega
  have p1 : ((a : Int) + b + 1) * C ≤ 3 * (C * a) * C := Int.mul_le_mul_of_nonneg_right (by have := Int.mul_le_mul_of_nonneg_right hC a0; omega) (by omega)
  have p2 := Int.mul_le_mul_of_nonneg_right k.2.1 a0
  have p3 := Int.mul_le_mul_of_nonneg_left (by omega : (1 : Int) ≤ a) a0
  have e1 : 3 * (C * (a : Int)) * C = 3 * (C * C * a) := by grind
  have e2 : 𝓔 * (C * C) * (a : Int) = 𝓔 * (C * C * a) := Int.mul_assoc _ _ _
  omega

/-- **All cases together.** Either there are at least as many crossings as in the construction, or at most a constant less (only if vertices are missing in both parts, and at least three altogether),
or two vertices are missing in one group, and the formula `w` gives the bound, possibly with the two parts exchanged. -/
theorem Few.lower (h : Few C L a b D sb sa) (z : Large C L a b) (hm : m ≤ 3 * a) (hm2 : 3 * a ≤ m + 2) (hn : n ≤ 3 * b) (hn2 : 3 * b ≤ n + 2) (r1 : m + 2 = 3 * a → (b : Int) ≤ C * a) (r2 : n + 2 = 3 * b → (a : Int) ≤ C * b)
    (h4 : 4 * (crossings D : Int) ≤ tri a (3 * a - m) * tri b (3 * b - n)) :
    tri a (3 * a - m) * tri b (3 * b - n) ≤ 4 * (crossings D : Int) ∨
    (tri a (3 * a - m) * tri b (3 * b - n) ≤ 4 * (crossings D : Int) + KC C ∧ m + n + 3 ≤ 3 * a + 3 * b ∧ m + 1 ≤ 3 * a ∧ n + 1 ≤ 3 * b) ∨
    (m + 2 = 3 * a ∧ ∃ k l : Nat, tri a (3 * a - m) * tri b (3 * b - n) ≤ 4 * (crossings D : Int) + 4 * w m n k l) ∨
    (n + 2 = 3 * b ∧ ∃ k l : Nat, tri a (3 * a - m) * tri b (3 * b - n) ≤ 4 * (crossings D : Int) + 4 * w n m k l) := by
  have hC := z.hC
  have hL := z.hL
  have ha := z.ha
  have hb := z.hb
  have k := z.num
  have two : ∀ {n b : Nat} {J : Fin n → Nat} (_ : ∀ w, J w < 3) (_ : excess J b = 0) (_ : 3 * b ≤ n + 2), (∀ j, j < 3 → -1 ≤ dev J b j) ∨ (n + 2 = 3 * b ∧ ∃ j, j < 3 ∧ dev J b j = -2 ∧ dev J b (pl j 1) = 0 ∧ dev J b (pl j 2) = 0) :=
    fun {n b J} hJ h hn => by
      by_cases g : n + 2 = 3 * b
      · exact (dev_cases hJ h g).imp_right fun k => ⟨g, k⟩
      · exact Or.inl fun j hj => dev_one hJ h (by omega) hj
  rcases two h.near.ga_lt h.hX hm2 with d1 | ⟨m1, i, hi, t0, t1, t2⟩ <;> rcases two (gb_lt sb) h.hY hn2 with d2 | ⟨n1, j, hj, u0, u1, u2⟩
  · -- nowhere two missing vertices
    by_cases g : m + n + 3 ≤ 3 * a + 3 * b ∧ m + 1 ≤ 3 * a ∧ n + 1 ≤ 3 * b
    · exact Or.inr (Or.inl ⟨h.none (by omega) (by omega) (by omega) hm2 hn2 d1 d2, g⟩)
    · left
      have zero := fun {j : Nat} (hj : j < 3) one => h.zero (by omega) (by omega) (by omega) hm2 hn2 d1 d2 (j := j) hj one (by omega) (by omega)
      rcases (by omega : m = 3 * a ∨ 3 * b ≤ n + 1) with g1 | g1
      · exact zero (j := 0) (by decide) fun i j' hi _ e _ => by have := dev_none h.near.ga_lt h.hX g1.symm hi; omega
      · obtain ⟨c, hc, uc⟩ := dev_single (gb_lt sb) h.hY g1
        exact zero (pl_lt c 2) fun i j' _ hj' _ e => by rw [uc j' hj' e]; exact ((by decide : ∀ c, c < 3 → c = pl (pl c 2) 1) c hc)
  · -- the two parts change their places
    right; right; right
    refine ⟨n1, ?_⟩
    have e : ∀ i, i < 3 → dev (ga (tsa sb)) b i = dev (gb sb) b ((i + 1) % 3) := fun i hi => by unfold dev; rw [tur_gsa h.near hi]
    have rot := (by decide : ∀ j, j < 3 → (pl j 2 + 1) % 3 = j ∧ (pl (pl j 2) 1 + 1) % 3 = pl j 1 ∧ (pl (pl j 2) 2 + 1) % 3 = pl j 2) j hj
    have res := h.tur.corner hC (by omega) k.2.2.1 k.2.1 (r2 n1) n1 hm hm2 (pl_lt j 2) (by rw [e _ (pl_lt _ _), rot.1]; exact u0) (by rw [e _ (pl_lt _ _), rot.2.1]; exact u1) (by rw [e _ (pl_lt _ _), rot.2.2]; exact u2)
      (fun j hj => by unfold dev; rw [tur_gsb h.near]; exact d1 j hj) (by rw [crossings_tur h.near h.hI, Int.mul_comm (tri (b : Int) _)]; exact h4)
    rwa [crossings_tur h.near h.hI, Int.mul_comm (tri (b : Int) _)] at res
  · exact Or.inr (Or.inr (Or.inl ⟨m1, h.corner hC (by omega) k.2.1 k.2.2.1 (r1 m1) m1 hn hn2 hi t0 t1 t2 d2 h4⟩))
  · left
    have aa := z.sq (r1 m1)
    have bb := (⟨hC, z.hL, hb, ha⟩ : Large C L b a).sq (r2 n1)
    have e : ((b : Int) + a + 1) = a + b + 1 := by omega
    rw [e] at bb
    refine h.both (by omega) (by omega) (by omega) hm2 hn2 aa bb ?_ hi hj t0 u0
    rcases Nat.le_total a b with q | q
    · have := Int.mul_le_mul_of_nonneg_left (Int.ofNat_le.2 q) (Int.natCast_nonneg a); omega
    · have := Int.mul_le_mul_of_nonneg_right (Int.ofNat_le.2 q) (Int.natCast_nonneg b); omega
end
end BookCrossing.Stable
