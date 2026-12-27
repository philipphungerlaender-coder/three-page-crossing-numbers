import BookCrossing.Wide.Rows
/-!
# The cells of all vertices without a logarithm

`two_rows_simple` is a lower bound for what the cells of two vertices cost together. `table_cost` compares the number of all cells with these costs and with the costs of the words:
`k` crossings for every cell are at most what the cells cost, up to a constant times `k ^ 2`.
-/
namespace BookCrossing.Stable
open BookCrossing BookCrossing.Num BookCrossing.Flag

/-- the local form of `two_rows_simple` -/
theorem skw_simple : ∀ x y z : Fin 3, ∀ u : Bool, bi (Nat.beq x.val 2) * bi (Nat.beq z.val 2) + bi (Nat.beq y.val 2) * bi u ≤ skw x.val y.val z.val + twoc x.val y.val + bi (Nat.beq y.val 2) * bi (Nat.beq z.val 2) := by decide

section
variable {n m : Nat} {J : Fin n → Nat} {I : Fin m → Nat} {Rb : Fin n → Fin n → Bool} {Ra : Fin m → Fin m → Bool}
/-- **The cells of two vertices** `s` before `t`, in a simple form -/
theorem two_rows_simple (hb : Ord J Rb) {z : Fin n → Bool} {j : Nat} (hz : ∀ v, z v = true → J v = j) {f : Fin n → Fin m → Nat} (hf : ∀ v s, f v s < 3) (s t : Fin m) :
    rowc z f 2 s * rowc z f 2 t ≤ ZZ Rb z f s t + rowc z f 2 t * rowc z f 2 t := by
  have out : ∀ (c : Nat) (t : Fin m) (v : Fin n), J v ≠ j → bi (z v && Nat.beq (f v t) c) = 0 := fun c t v h => by
    rw [show z v = false from Bool.eq_false_iff.2 fun e => h (hz v e)]; rfl
  have g1 := hb.prod (fun v => bi (z v && Nat.beq (f v s) 2)) (fun v => bi (z v && Nat.beq (f v t) 2)) j (out 2 s) (out 2 t)
  have g2 := hb.prod (fun v => bi (z v && Nat.beq (f v t) 2)) (fun v => bi (z v && Nat.beq (f v t) 2)) j (out 2 t) (out 2 t)
  have e2 : (su fun v => bi (z v && Nat.beq (f v t) 2) * bi (z v && Nat.beq (f v t) 2)) = rowc z f 2 t := su_congr fun v => bi_sq _
  have e1 : (su fun v => bi (z v && Nat.beq (f v s) 2) * bi (z v && Nat.beq (f v t) 2)) ≤ rowc z f 2 t := su_le fun v => by
    have := Int.mul_le_mul_of_nonneg_right (bi_01 (z v && Nat.beq (f v s) 2)).2 (bi_nonneg (z v && Nat.beq (f v t) 2)); omega
  rw [e2] at g2
  have e3 : (su fun v => su fun w => bi (Rb v w) * (bi (z v && Nat.beq (f v t) 2) * bi (z w && Nat.beq (f w t) 2) + bi (z v && Nat.beq (f v t) 2) * bi (z w && Nat.beq (f w t) 2))) =
      2 * su fun v => su fun w => bi (Rb v w) * (bi (z v && Nat.beq (f v t) 2) * bi (z w && Nat.beq (f w t) 2)) := by
    rw [← su_smul]
    refine su_congr fun v => ?_
    rw [← su_smul]
    exact su_congr fun w => by grind
  have key : (su fun v => su fun w => bi (Rb v w) * (bi (z v && Nat.beq (f v s) 2) * bi (z w && Nat.beq (f w t) 2) + bi (z v && Nat.beq (f v t) 2) * bi (z w && Nat.beq (f w s) 2))) ≤
      ZZ Rb z f s t + su fun v => su fun w => bi (Rb v w) * (bi (z v && Nat.beq (f v t) 2) * bi (z w && Nat.beq (f w t) 2)) := by
    unfold ZZ
    rw [← su_add]
    refine su_le fun v => ?_
    rw [← su_add]
    refine su_le fun w => ?_
    cases Rb v w
    · simp only [Bool.false_and, bi_false (p := false) rfl, Int.zero_mul]; omega
    · cases z v
      · simp only [Bool.false_and, Bool.and_false, bi_false (p := false) rfl, Int.zero_mul]; omega
      · cases z w
        · simp only [Bool.false_and, Bool.and_false, bi_false (p := false) rfl, Int.zero_mul, Int.mul_zero]; omega
        · have k := skw_simple ⟨f v s, hf v s⟩ ⟨f v t, hf v t⟩ ⟨f w t, hf w t⟩ (Nat.beq (f w s) 2)
          simp only [Bool.true_and, bi_true (p := true) rfl, Int.one_mul]
          exact k
  have n0 := rowc_nonneg z f 2 t
  have sq : rowc z f 2 t ≤ rowc z f 2 t * rowc z f 2 t := by
    rcases (by omega : rowc z f 2 t = 0 ∨ 1 ≤ rowc z f 2 t) with r | r
    · rw [r]; decide
    · have := Int.mul_le_mul_of_nonneg_right r n0; omega
  unfold rowc at *
  rw [e3] at g2
  rw [g1]
  omega
end

section
variable {m : Nat} {I : Fin m → Nat} {Ra : Fin m → Fin m → Bool}
/-- **All cells together.** The vertex `t` has `ν t` cells, `Z s t` is what the cells of `s` and `t` cost, and at least `r t` pairs pay for the square of `ν t`. -/
theorem table_cost (ha : Ord I Ra) {kp : Fin m → Bool} {i : Nat} (hi : ∀ t, kp t = true → I t = i) {ν r : Fin m → Int} {Z : Fin m → Fin m → Int} (hZ : ∀ s t, ν s * ν t ≤ Z s t + ν t * ν t)
    (hr : ∀ t, kp t = true → 1 + (su fun s => bi (Ra s t && kp s)) ≤ r t) (k : Int) :
    32 * (k * su fun t => bi (kp t) * ν t) ≤ (su fun s => su fun t => bi (Ra s t && (kp s && kp t)) * Z s t) + (su fun t => bi (kp t) * (r t * (ν t * ν t))) + 512 * (k * k) := by
  have sq := rows_sq ha hi ν
  have a1 : (su fun s => su fun t => bi (Ra s t && (kp s && kp t)) * (ν s * ν t)) ≤ (su fun s => su fun t => bi (Ra s t && (kp s && kp t)) * Z s t) + su fun s => su fun t => bi (Ra s t && (kp s && kp t)) * (ν t * ν t) := by
    rw [← su_add]
    refine su_le fun s => ?_
    rw [← su_add]
    exact su_le fun t => by rw [← Int.mul_add]; exact Int.mul_le_mul_of_nonneg_left (hZ s t) (bi_nonneg _)
  have a2 : (su fun t => bi (kp t) * (ν t * ν t)) + (su fun s => su fun t => bi (Ra s t && (kp s && kp t)) * (ν t * ν t)) ≤ su fun t => bi (kp t) * (r t * (ν t * ν t)) := by
    rw [su_comm fun s t => bi (Ra s t && (kp s && kp t)) * (ν t * ν t), ← su_add]
    refine su_le fun t => ?_
    rw [su_smul']
    cases g : kp t
    · rw [bi_false rfl, Int.zero_mul, Int.zero_mul, su_zero fun s => by rw [Bool.and_false, Bool.and_false]; rfl, Int.zero_mul]; exact Int.le_refl _
    · have e : (su fun s => bi (Ra s t && (kp s && true))) = su fun s => bi (Ra s t && kp s) := su_congr fun s => by rw [Bool.and_true]
      have := Int.mul_le_mul_of_nonneg_right (hr t g) (mul_self_nonneg (ν t))
      rw [Int.add_mul, Int.one_mul] at this
      rw [e, bi_true rfl, Int.one_mul, Int.one_mul]; exact this
  have a3 : 0 ≤ su fun t => bi (kp t) * (ν t * ν t) := su_nonneg fun t => Int.mul_nonneg (bi_nonneg _) (mul_self_nonneg _)
  generalize (su fun t => bi (kp t) * ν t) = N at *
  have a4 := mul_self_nonneg (N - 32 * k)
  have e : (N - 32 * k) * (N - 32 * k) = N * N - 64 * (k * N) + 1024 * (k * k) := by grind
  omega
end
end BookCrossing.Stable
