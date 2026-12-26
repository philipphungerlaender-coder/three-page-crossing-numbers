import BookCrossing.Check.Periodic
/-! Numbers of crossings if the vertices of the first part are divided into blocks of consecutive vertices and the pages are constant on every block. -/
namespace BookCrossing.Blocks
open BookCrossing BookCrossing.Num BookCrossing.Check

theorem sumN_split (a : Nat) (F : Nat → Nat) : ∀ b, sumN (a + b) F = sumN a F + sumN b fun i => F (a + i)
  | 0 => rfl
  | b + 1 => by
    show sumN (a + b) F + F (a + b) = sumN a F + (sumN b (fun i => F (a + i)) + F (a + b))
    rw [sumN_split a F b, Nat.add_assoc]

/-- first vertex of the block `I`, for blocks of the sizes `k 0, k 1, …` -/
def off (k : Nat → Nat) (I : Nat) : Nat := sumN I k
theorem sumN_blocks (k F : Nat → Nat) : ∀ B, sumN (off k B) F = sumN B fun I => sumN (k I) fun t => F (off k I + t)
  | 0 => rfl
  | B + 1 => by
    show sumN (off k B + k B) F = _
    rw [sumN_split, sumN_blocks k F B]; rfl
theorem off_le (k : Nat → Nat) {I J : Nat} (h : I ≤ J) : off k I ≤ off k J := by
  induction J with
  | zero => rw [Nat.le_zero.mp h]; exact Nat.le_refl _
  | succ J ih =>
    rcases Nat.lt_or_ge I (J + 1) with h1 | h1
    · exact Nat.le_trans (ih (Nat.le_of_lt_succ h1)) (Nat.le_add_right _ _)
    · rw [Nat.le_antisymm h h1]; exact Nat.le_refl _
theorem off_lt (k : Nat → Nat) {I J t : Nat} (h : t < k I) : off k I + t < off k J ↔ I < J := by
  constructor
  · intro h1
    refine Nat.lt_of_not_le fun h2 => ?_
    have := off_le k h2; omega
  · intro h1
    have h2 : off k I + k I ≤ off k J := off_le k (Nat.succ_le_of_lt h1)
    omega

theorem blt_same {a b c d : Nat} (h : a < b ↔ c < d) : Nat.blt a b = Nat.blt c d := by
  rw [Bool.eq_iff_iff, Nat.blt_eq, Nat.blt_eq]; exact h
theorem ble_same {a b c d : Nat} (h : a < b ↔ c < d) : Nat.ble b a = Nat.ble d c := by
  rw [Bool.eq_iff_iff, Nat.ble_eq, Nat.ble_eq]; omega
theorem beq_false {a b : Nat} (h : a ≠ b) : Nat.beq a b = false := by
  rw [Bool.eq_false_iff]; intro h1; exact h (Nat.eq_of_beq_eq_true h1)

/-- for vertices in different blocks only the blocks matter -/
theorem K_blocks (k : Nat → Nat) {G H I J t u : Nat} (ht : t < k I) (hu : u < k J) (h : I ≠ J) : K (off k G) (off k H) (off k I + t) (off k J + u) = K G H I J := by
  have h1 : off k I + t < off k J + u ↔ I < J := by
    rcases Nat.lt_or_gt_of_ne h with h1 | h1
    · have := (off_lt k (J := J) ht).mpr h1; omega
    · have := (off_lt k (J := I) hu).mpr h1; omega
  have h2 : off k J + u < off k I + t ↔ J < I := by
    rcases Nat.lt_or_gt_of_ne h with h1 | h1
    · have := (off_lt k (J := J) ht).mpr h1; omega
    · have := (off_lt k (J := I) hu).mpr h1; omega
  unfold K
  rw [blt_same (off_lt k ht), blt_same h1, blt_same (off_lt k hu), ble_same (off_lt k (J := H) ht), ble_same (off_lt k (J := G) hu), blt_same h2, beq_false h, beq_false (by omega)]

/-- number of pairs in a set with `k` elements -/
def tri (k : Nat) : Nat := sumN k fun t => t
theorem tri_two : ∀ k, 2 * tri k + k = k * k
  | 0 => rfl
  | k + 1 => by have h := tri_two k; show 2 * (tri k + k) + (k + 1) = _; grind
theorem sumN_below (t : Nat) : ∀ k, t ≤ k → (sumN k fun u => bif Nat.blt u t then 1 else 0) = t
  | 0, h => (Nat.le_zero.mp h).symm
  | k + 1, h => by
    rcases Nat.lt_or_ge k t with h1 | h1
    · have e : t = k + 1 := by omega
      subst e
      rw [sumN_congr (G := fun _ => 1) fun u hu => by rw [(Nat.blt_eq).mpr hu]; rfl, sumN_const, Nat.mul_one]
    · show (sumN k fun u => bif Nat.blt u t then 1 else 0) + (bif Nat.blt k t then 1 else 0) = t
      have : Nat.blt k t = false := by rw [Bool.eq_false_iff]; intro h2; have := (Nat.blt_eq).mp h2; omega
      rw [sumN_below t k h1, this]; rfl
theorem sum_gt (k : Nat) : (sumN k fun t => sumN k fun u => bif Nat.blt u t then 1 else 0) = tri k :=
  sumN_congr fun t ht => sumN_below t k (Nat.le_of_lt ht)
theorem sum_lt (k : Nat) : (sumN k fun t => sumN k fun u => bif Nat.blt t u then 1 else 0) = tri k := by
  rw [sumN_comm]; exact sum_gt k

/-- two edges to the same block on the same page: exactly one of the two pairs crosses -/
theorem K_same (k : Nat → Nat) {G H I : Nat} :
    (sumN (k I) fun t => sumN (k I) fun u => bif K (off k G) (off k H) (off k I + t) (off k I + u) then 1 else 0) = tri (k I) := by
  have blt_add : ∀ t u, Nat.blt (off k I + t) (off k I + u) = Nat.blt t u := fun t u => blt_same (by omega)
  have beq_add : ∀ t u, Nat.beq (off k I + t) (off k I + u) = Nat.beq t u := by
    intro t u
    by_cases h : t = u
    · rw [h, Nat.beq_refl, Nat.beq_refl]
    · rw [beq_false h, beq_false (by omega)]
  have tr : ∀ t u : Nat, (!Nat.blt u t && !Nat.beq t u) = Nat.blt t u := by
    intro t u
    rw [Bool.eq_iff_iff, Bool.and_eq_true, Bool.not_eq_true', Bool.not_eq_true', Bool.eq_false_iff, Bool.eq_false_iff, Nat.blt_eq]
    constructor
    · rintro ⟨h1, h2⟩
      have h3 : ¬ u < t := fun h => h1 ((Nat.blt_eq).mpr h)
      have h4 : t ≠ u := fun h => h2 (by rw [h]; exact Nat.beq_refl u)
      omega
    · intro h
      exact ⟨fun h1 => by have := (Nat.blt_eq).mp h1; omega, fun h1 => by have := Nat.eq_of_beq_eq_true h1; omega⟩
  have tr2 : ∀ t u : Nat, (Nat.blt u t && !Nat.beq t u) = Nat.blt u t := by
    intro t u
    rw [Bool.eq_iff_iff, Bool.and_eq_true, Bool.not_eq_true', Bool.eq_false_iff, Nat.blt_eq]
    exact ⟨fun h => h.1, fun h => ⟨h, fun h1 => by have := Nat.eq_of_beq_eq_true h1; omega⟩⟩
  rcases Nat.lt_or_ge I G with h1 | h1
  · rw [← sum_lt]
    apply sumN_congr; intro t ht
    apply sumN_congr; intro u hu
    have e1 : Nat.blt (off k I + t) (off k G) = true := (Nat.blt_eq).mpr ((off_lt k ht).mpr h1)
    have e2 : Nat.blt (off k I + u) (off k G) = true := (Nat.blt_eq).mpr ((off_lt k hu).mpr h1)
    unfold K
    rw [e1, e2, blt_add, Bool.cond_true, Bool.and_true]
  · rcases Nat.lt_or_ge I H with h2 | h2
    · rw [← sum_gt]
      apply sumN_congr; intro t ht
      apply sumN_congr; intro u hu
      have e1 : Nat.blt (off k I + t) (off k G) = false := by rw [Bool.eq_false_iff]; intro h; have := (off_lt k ht).mp ((Nat.blt_eq).mp h); omega
      have e2 : Nat.ble (off k G) (off k I + u) = true := (Nat.ble_eq).mpr (by have := off_le k h1; omega)
      have e3 : Nat.ble (off k H) (off k I + t) = false := by rw [Bool.eq_false_iff]; intro h; have := (off_lt k (J := H) ht).mpr h2; have := (Nat.ble_eq).mp h; omega
      unfold K
      rw [e1, e2, e3, beq_add, Bool.cond_false, blt_add, Bool.true_and, Bool.false_bne, tr2]
    · rw [← sum_lt]
      apply sumN_congr; intro t ht
      apply sumN_congr; intro u hu
      have e1 : Nat.blt (off k I + t) (off k G) = false := by rw [Bool.eq_false_iff]; intro h; have := (off_lt k ht).mp ((Nat.blt_eq).mp h); omega
      have e2 : Nat.ble (off k G) (off k I + u) = true := (Nat.ble_eq).mpr (by have := off_le k h1; omega)
      have e3 : Nat.ble (off k H) (off k I + t) = true := (Nat.ble_eq).mpr (by have := off_le k h2; omega)
      unfold K
      rw [e1, e2, e3, beq_add, Bool.cond_false, blt_add, Bool.true_and, Bool.true_bne, tr]

/-- crossings counted by blocks -/
def bcost (B G H : Nat) (k p q : Nat → Nat) : Nat :=
  sumN B fun I => sumN B fun J => bif p I == q J then (bif Nat.beq I J then tri (k I) else bif K G H I J then k I * k J else 0) else 0

/-- If the pages are constant on the blocks and both gaps are at ends of blocks, the number of crossings depends only on the sizes of the blocks. -/
theorem cnt_blocks (B : Nat) {G H : Nat} (k p q f f' : Nat → Nat) (hf : ∀ I, I < B → ∀ t, t < k I → f (off k I + t) = p I)
    (hf' : ∀ I, I < B → ∀ t, t < k I → f' (off k I + t) = q I) : cnt (off k B) (off k G) (off k H) f f' = bcost B G H k p q := by
  unfold cnt bcost
  rw [sumN_blocks]
  apply sumN_congr; intro I hI
  rw [sumN_congr (G := fun t => sumN B fun J => sumN (k J) fun u => bif (p I == q J) && K (off k G) (off k H) (off k I + t) (off k J + u) then 1 else 0), sumN_comm]
  · apply sumN_congr; intro J hJ
    cases hpq : p I == q J with
    | false => simp only [Bool.false_and, Bool.cond_false, sumN_zero]
    | true =>
      simp only [Bool.true_and, Bool.cond_true]
      by_cases h : I = J
      · subst h
        rw [Nat.beq_refl, Bool.cond_true]; exact K_same k
      · rw [beq_false h, Bool.cond_false]
        rw [sumN_congr (G := fun _ => sumN (k J) fun _ => bif K G H I J then 1 else 0) fun t ht => sumN_congr fun u hu => by rw [K_blocks k ht hu h], sumN_const, sumN_const]
        cases K G H I J
        · simp only [Bool.cond_false, Nat.mul_zero]
        · simp only [Bool.cond_true, Nat.mul_one]
  · intro t ht
    rw [sumN_blocks]
    apply sumN_congr; intro J hJ
    apply sumN_congr; intro u hu
    rw [hf I hI t ht, hf' J hJ u hu]

/-- the number of crossings if the second part is exactly one period -/
theorem _root_.BookCrossing.Check.Plan.crossings_eq {m : Nat} {P : Plan m} (hm : 0 < m) (h : P.Ok) : (crossings (P.drawing P.W.length) : Int) = pairs P.Co P.W := by
  rw [crossings_eq_pairs]
  have e : ∀ p q : Fin P.W.length, p < q → (cr (P.drawing P.W.length) p q : Int) = P.Co (P.cls p.val) (P.cls q.val) := fun p q hpq => by
    rw [Plan.cr_drawing hm h (Fin.ne_of_lt hpq)]; rfl
  have e1 : pairs (fun p q => (cr (P.drawing P.W.length) p q : Int)) (List.finRange P.W.length) = pairs (fun p q : Fin P.W.length => P.Co (P.cls p.val) (P.cls q.val)) (List.finRange P.W.length) :=
    Int.le_antisymm (pairs_mono (R := fun p q => p < q) (fun p q hpq => Int.le_of_eq (e p q hpq)) _ (List.pairwise_lt_finRange _))
      (pairs_mono (R := fun p q => p < q) (fun p q hpq => Int.le_of_eq (e p q hpq).symm) _ (List.pairwise_lt_finRange _))
  rw [e1, ← pairs_map (fun p : Fin P.W.length => P.cls p.val) P.Co]
  congr 1
  apply List.ext_getElem (by rw [List.length_map, List.length_finRange])
  intro i h2 h3
  rw [List.getElem_map, List.getElem_finRange]
  show P.W.getD (i % P.W.length) 0 = _
  rw [Nat.mod_eq_of_lt h3, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h3]; rfl
theorem spread_length : ∀ L : List (Nat × Nat), (spread L).length = (L.map Prod.snd).sum
  | [] => rfl
  | (x, w) :: L => by simp only [spread, List.length_append, List.length_replicate, spread_length L, List.map_cons, List.sum_cons]
theorem mem_spread {x : Nat} : ∀ {L : List (Nat × Nat)}, x ∈ spread L → x ∈ L.map Prod.fst
  | [], h => by simp [spread] at h
  | (y, w) :: L, h => by
    simp only [spread, List.mem_append, List.mem_replicate] at h
    rcases h with h | h
    · simp [h.2]
    · exact List.mem_cons_of_mem _ (mem_spread h)
end BookCrossing.Blocks
