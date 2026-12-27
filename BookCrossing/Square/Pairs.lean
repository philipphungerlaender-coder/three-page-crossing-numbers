import BookCrossing.Square.Sizes
/-!
# Pairs of vertices of a group with several kinds of vertices

Every ordered pair of vertices of a group costs something, and the cost depends on the kinds `r1`, `w1`, `r0` of the two vertices. The three functions `F0`, `F1`, `F2` belong to the three remainders of `n` modulo 3.
The sums over all pairs are at least `N ^ 2 / 3`, `5 N ^ 2 / 11` and `N ^ 2 / 4`, except for a multiple of `N`, where `N` is the number of the vertices (`Ord.sum0`, `Ord.sum1`, `Ord.sum2`).
-/
namespace BookCrossing.Stable
open BookCrossing BookCrossing.Num BookCrossing.Flag

/-- the costs of a pair of vertices; the arguments are the kinds of the first and of the second vertex -/
def F0 (r w v r' w' v' : Bool) : Int := 1 - bi (r && !v') - bi ((w && !r) && v') + (bi (r && r') + bi (w && w')) + 2 * bi (v && v')
def F1 (r w v r' w' v' : Bool) : Int := 2 - 2 * bi r - bi (!r && v') - bi ((w && !r) && v') + (bi (r && r') + bi (w && w')) + 2 * bi (v && v')
def F2 (r v r' v' : Bool) : Int := 1 - bi (r || v') + 2 * bi (r && r') + 2 * bi (v && v')

/-! ## Numbers -/
theorem num0 {N p u z v S : Int} (hN : p + u = N) (p0 : 0 ≤ p) (u0 : 0 ≤ u) (zN : z ≤ N) (vN : v ≤ N) (h : p * p - p + 2 * (u * u - u) + (z * z - z) + 2 * (v * v - v) - 2 * (z * v) ≤ 2 * S) : 2 * (N * N) - 18 * N ≤ 6 * S := by
  have h1 := mul_self_nonneg (p - 2 * u)
  have h2 := mul_self_nonneg (z - v)
  have h3 := mul_self_nonneg v
  have e1 : (p - 2 * u) * (p - 2 * u) = 3 * (p * p + 2 * (u * u)) - 2 * ((p + u) * (p + u)) := by grind
  have e2 : (z - v) * (z - v) = z * z - 2 * (z * v) + v * v := by grind
  rw [hN] at e1
  omega
theorem num2 {N z u v S : Int} (hN : N ≤ z + u + v) (N0 : 0 ≤ N) (zN : z ≤ N) (uN : u ≤ N) (vN : v ≤ N) (h : z * z - z + 2 * (u * u - u) + 2 * (v * v - v) ≤ 2 * S) : N * N - 10 * N ≤ 4 * S := by
  have h1 := mul_self_nonneg (z - u - v)
  have h2 := mul_self_nonneg (u - v)
  have h3 := Int.mul_le_mul hN hN N0 (by omega)
  have e1 : (z - u - v) * (z - u - v) = 2 * (z * z) + 2 * ((u + v) * (u + v)) - (z + u + v) * (z + u + v) := by grind
  have e2 : (u - v) * (u - v) = 2 * (u * u) + 2 * (v * v) - (u + v) * (u + v) := by grind
  omega
theorem num1 {N p u z v w y S : Int} (hN : p + u = N) (hz : N ≤ z + u + v) (hy : y = u + w) (N0 : 0 ≤ N) (p0 : 0 ≤ p) (z0 : 0 ≤ z) (v0 : 0 ≤ v) (w0 : 0 ≤ w) (zN : z ≤ N) (vN : v ≤ N) (yN : y ≤ N)
    (h : p * p - p + (z * z - z) + (u * u - u) + (y * y - y) + 2 * (v * v - v) - 2 * (w * v) ≤ 2 * S) : 10 * (N * N) - 66 * N ≤ 22 * S := by
  subst hy
  have e0 : (u + w) * (u + w) = u * u + 2 * (u * w) + w * w := by grind
  have ww := mul_self_nonneg w
  have key : 10 * (N * N) ≤ 11 * (p * p + z * z + u * u + (u + w) * (u + w) + 2 * (v * v) - 2 * (w * v)) := by
    rcases (by omega : v ≤ u ∨ u ≤ v) with g | g
    · -- few vertices of the last kind
      have m1 := Int.mul_le_mul_of_nonneg_left g w0
      have e1 : u * w = w * u := Int.mul_comm _ _
      rcases (by omega : u + v ≤ N ∨ N ≤ u + v) with f | f
      · have m2 := Int.mul_le_mul (by omega : N - u - v ≤ z) (by omega : N - u - v ≤ z) (by omega) z0
        have q1 := mul_self_nonneg (4 * u + v - 2 * N)
        have q2 := mul_self_nonneg (11 * v - 2 * N)
        have e2 : 11 * ((4 * u + v - 2 * N) * (4 * u + v - 2 * N)) + (11 * v - 2 * N) * (11 * v - 2 * N) = 4 * (11 * ((N - u) * (N - u) + (N - u - v) * (N - u - v) + 2 * (u * u) + 2 * (v * v)) - 10 * (N * N)) := by grind
        have e3 : p = N - u := by omega
        rw [e3]; omega
      · have m2 := Int.mul_le_mul (by omega : p ≤ v) (by omega : p ≤ v) p0 v0
        have q1 := mul_self_nonneg (3 * p - 2 * u)
        have e2 : (3 * p - 2 * u) * (3 * p - 2 * u) = 5 * (3 * (p * p) + 2 * (u * u)) - 6 * ((p + u) * (p + u)) := by grind
        have nn := mul_self_nonneg N
        have zz := mul_self_nonneg z
        rw [hN] at e2
        omega
    · have q1 := mul_self_nonneg (w - (v - u))
      have e1 : (w - (v - u)) * (w - (v - u)) = w * w - 2 * (w * v) + 2 * (u * w) + v * v - 2 * (u * v) + u * u := by grind
      have e2 : (u + v) * (u + v) = u * u + 2 * (u * v) + v * v := by grind
      have nn := mul_self_nonneg N
      rcases (by omega : N ≤ u + v ∨ u + v ≤ N) with f | f
      · have m2 := Int.mul_le_mul f f N0 (by omega)
        have pp := mul_self_nonneg p
        have zz := mul_self_nonneg z
        omega
      · have m2 := Int.mul_le_mul (by omega : N - (u + v) ≤ z) (by omega : N - (u + v) ≤ z) (by omega) z0
        have m3 := Int.mul_le_mul (by omega : 2 * N - (u + v) ≤ 2 * p) (by omega : 2 * N - (u + v) ≤ 2 * p) (by omega) (by omega)
        have q2 := mul_self_nonneg (2 * N - 3 * (u + v))
        have e3 : (2 * N - (u + v)) * (2 * N - (u + v)) + 4 * ((N - (u + v)) * (N - (u + v))) + 4 * ((u + v) * (u + v)) = 4 * (N * N) + (2 * N - 3 * (u + v)) * (2 * N - 3 * (u + v)) := by grind
        have e4 : 2 * p * (2 * p) = 4 * (p * p) := by grind
        omega
  omega

section
variable {n : Nat} {J : Fin n → Nat} {R : Fin n → Fin n → Bool}
/-- the pairs of a vertex in `S` and a vertex in `T` -/
theorem Ord.prod_bi (h : Ord J R) (S T : Fin n → Bool) (c : Nat) (hS : ∀ v, S v = true → J v = c) (hT : ∀ v, T v = true → J v = c) :
    (su fun v => su fun w => bi (R v w) * (bi (S v && T w) + bi (T v && S w))) ≤ (su fun v => bi (S v)) * (su fun v => bi (T v)) := by
  rw [h.prod (fun v => bi (S v)) (fun v => bi (T v)) c (fun w e => bi_false (Bool.eq_false_iff.2 fun f => e (hS w f))) (fun w e => bi_false (Bool.eq_false_iff.2 fun f => e (hT w f)))]
  have n0 : 0 ≤ su fun v => bi (S v) * bi (T v) := su_nonneg fun _ => Int.mul_nonneg (bi_nonneg _) (bi_nonneg _)
  refine Int.le_trans (Int.le_of_eq ?_) (Int.le_add_of_nonneg_left n0)
  exact su_congr fun v => su_congr fun w => by rw [bi_and, bi_and]
/-- the vertices of a group of one kind -/
def kd (J : Fin n → Nat) (c : Nat) (S : Fin n → Bool) (v : Fin n) : Bool := Nat.beq (J v) c && S v
theorem kd_grp {c : Nat} {S : Fin n → Bool} (v : Fin n) (e : kd J c S v = true) : J v = c := beq_iff.1 (Bool.and_eq_true_iff.1 e).1
theorem kd_le (c : Nat) (S : Fin n → Bool) : 0 ≤ (su fun v => bi (kd J c S v)) ∧ (su fun v => bi (kd J c S v)) ≤ gs J c := ⟨su_nonneg fun _ => bi_nonneg _, su_le fun _ => bi_le fun e => (Bool.and_eq_true_iff.1 e).1⟩
theorem Ord.kd_pairs (h : Ord J R) (c : Nat) (S : Fin n → Bool) : (su fun v => bi (kd J c S v)) * (su fun v => bi (kd J c S v)) = (su fun v => bi (kd J c S v)) + 2 * su fun v => su fun w => bi (R v w) * bi (kd J c S v && kd J c S w) :=
  pairs_in h (kd J c S) c kd_grp
/-- a sum over all pairs of a group -/
theorem Ord.pair_le (h : Ord J R) (c : Nat) {G F : Fin n → Fin n → Int} (z : ∀ v w, J v ≠ c → J w ≠ c → G v w = 0) (k : ∀ v w, J v = c → J w = c → G v w ≤ F v w) :
    (su fun v => su fun w => bi (R v w) * G v w) ≤ su fun v => su fun w => bi (R v w) * (bi (Nat.beq (J v) c) * F v w) := su_le fun v => su_le fun w => by
  cases r : R v w
  · rw [bi_false (p := false) rfl, Int.zero_mul, Int.zero_mul]; exact Int.le_refl _
  · have g := h.grp v w r
    by_cases e : J v = c
    · rw [e, Nat.beq_refl, bi_true (p := true) rfl, Int.one_mul, Int.one_mul, Int.one_mul]; exact k v w e (g.symm.trans e)
    · rw [z v w e (fun f => e (g.trans f)), beq_ne e, bi_false (p := false) rfl, Int.zero_mul]; exact Int.le_refl _

variable (r w v : Fin n → Bool)
/-- **The sum for `n ≡ 0 (mod 3)`** -/
theorem Ord.sum0 (h : Ord J R) (c : Nat) (hw : ∀ x, r x = true → w x = true) :
    2 * (gs J c * gs J c) - 18 * gs J c ≤ 6 * su fun x => su fun y => bi (R x y) * (bi (Nat.beq (J x) c) * F0 (r x) (w x) (v x) (r y) (w y) (v y)) := by
  have k := h.pair_le c (F := fun x y => F0 (r x) (w x) (v x) (r y) (w y) (v y)) (G := fun x y => bi (kd J c (fun x => !r x) x && kd J c (fun x => !r x) y) + 2 * bi (kd J c r x && kd J c r y) + bi (kd J c (fun x => w x && !r x) x && kd J c (fun x => w x && !r x) y)
      + 2 * bi (kd J c (fun x => v x && !r x) x && kd J c (fun x => v x && !r x) y) - (bi (kd J c (fun x => w x && !r x) x && kd J c (fun x => v x && !r x) y) + bi (kd J c (fun x => v x && !r x) x && kd J c (fun x => w x && !r x) y)))
    (fun x y e e' => by unfold kd; rw [beq_ne e, beq_ne e']; rfl) fun x y e e' => by
      have a1 := hw x
      have a2 := hw y
      unfold kd F0; dsimp only; rw [e, e', Nat.beq_refl]
      revert a1 a2
      cases r x <;> cases w x <;> cases v x <;> cases r y <;> cases w y <;> cases v y <;> decide
  have e : ∀ A B C D E : Fin n → Fin n → Int, (su fun x => su fun y => bi (R x y) * (A x y + 2 * B x y + C x y + 2 * D x y - E x y)) = (su fun x => su fun y => bi (R x y) * A x y) + 2 * (su fun x => su fun y => bi (R x y) * B x y)
      + (su fun x => su fun y => bi (R x y) * C x y) + 2 * (su fun x => su fun y => bi (R x y) * D x y) - su fun x => su fun y => bi (R x y) * E x y := fun A B C D E => by
    rw [← su_smul, ← su_smul, ← su_add, ← su_add, ← su_add, ← su_sub]
    refine su_congr fun x => ?_
    rw [← su_smul, ← su_smul, ← su_add, ← su_add, ← su_add, ← su_sub]
    exact su_congr fun y => by grind
  rw [e] at k
  have p1 := h.kd_pairs c fun x => !r x
  have p2 := h.kd_pairs c r
  have p3 := h.kd_pairs c fun x => w x && !r x
  have p4 := h.kd_pairs c fun x => v x && !r x
  have p5 := h.prod_bi (kd J c fun x => w x && !r x) (kd J c fun x => v x && !r x) c kd_grp kd_grp
  have b1 := kd_le (J := J) c fun x => !r x
  have b2 := kd_le (J := J) c r
  have b3 := kd_le (J := J) c fun x => w x && !r x
  have b4 := kd_le (J := J) c fun x => v x && !r x
  have s : (su fun x => bi (kd J c r x)) + (su fun x => bi (kd J c (fun x => !r x) x)) = gs J c := split_group J c r
  exact num0 ((Int.add_comm _ _).trans s) b1.1 b2.1 b3.2 b4.2 (by omega)
/-- **The sum for `n ≡ 1 (mod 3)`** -/
theorem Ord.sum2 (h : Ord J R) (c : Nat) :
    gs J c * gs J c - 10 * gs J c ≤ 4 * su fun x => su fun y => bi (R x y) * (bi (Nat.beq (J x) c) * F2 (r x) (v x) (r y) (v y)) := by
  have k := h.pair_le c (F := fun x y => F2 (r x) (v x) (r y) (v y)) (G := fun x y => bi (kd J c (fun x => !r x && !v x) x && kd J c (fun x => !r x && !v x) y) + 2 * bi (kd J c r x && kd J c r y) + 2 * bi (kd J c v x && kd J c v y))
    (fun x y e e' => by unfold kd; rw [beq_ne e, beq_ne e']; rfl) fun x y e e' => by
      unfold kd F2; dsimp only; rw [e, e', Nat.beq_refl]
      cases r x <;> cases v x <;> cases r y <;> cases v y <;> decide
  have e : ∀ A B C : Fin n → Fin n → Int, (su fun x => su fun y => bi (R x y) * (A x y + 2 * B x y + 2 * C x y)) = (su fun x => su fun y => bi (R x y) * A x y) + 2 * (su fun x => su fun y => bi (R x y) * B x y)
      + 2 * (su fun x => su fun y => bi (R x y) * C x y) := fun A B C => by
    rw [← su_smul, ← su_smul, ← su_add, ← su_add]
    refine su_congr fun x => ?_
    rw [← su_smul, ← su_smul, ← su_add, ← su_add]
    exact su_congr fun y => by grind
  rw [e] at k
  have p1 := h.kd_pairs c fun x => !r x && !v x
  have p2 := h.kd_pairs c r
  have p3 := h.kd_pairs c v
  have b1 := kd_le (J := J) c fun x => !r x && !v x
  have b2 := kd_le (J := J) c r
  have b3 := kd_le (J := J) c v
  have s : gs J c ≤ (su fun x => bi (kd J c (fun x => !r x && !v x) x)) + (su fun x => bi (kd J c r x)) + su fun x => bi (kd J c v x) := by
    unfold gs kd
    rw [← su_add, ← su_add]
    exact su_le fun x => by dsimp only; cases Nat.beq (J x) c <;> cases r x <;> cases v x <;> decide
  exact num2 s (by omega) b1.2 b2.2 b3.2 (by omega)
/-- **The sum for `n ≡ 2 (mod 3)`** -/
theorem Ord.sum1 (h : Ord J R) (c : Nat) (hw : ∀ x, r x = true → w x = true) :
    10 * (gs J c * gs J c) - 66 * gs J c ≤ 22 * su fun x => su fun y => bi (R x y) * (bi (Nat.beq (J x) c) * F1 (r x) (w x) (v x) (r y) (w y) (v y)) := by
  have k := h.pair_le c (F := fun x y => F1 (r x) (w x) (v x) (r y) (w y) (v y)) (G := fun x y => bi (kd J c (fun x => !r x) x && kd J c (fun x => !r x) y) + bi (kd J c (fun x => !r x && !v x) x && kd J c (fun x => !r x && !v x) y)
      + bi (kd J c r x && kd J c r y) + bi (kd J c w x && kd J c w y) + 2 * bi (kd J c v x && kd J c v y) - (bi (kd J c (fun x => w x && !r x) x && kd J c v y) + bi (kd J c v x && kd J c (fun x => w x && !r x) y)))
    (fun x y e e' => by unfold kd; rw [beq_ne e, beq_ne e']; rfl) fun x y e e' => by
      have a1 := hw x
      have a2 := hw y
      unfold kd F1; dsimp only; rw [e, e', Nat.beq_refl]
      revert a1 a2
      cases r x <;> cases w x <;> cases v x <;> cases r y <;> cases w y <;> cases v y <;> decide
  have e : ∀ A B C D E G : Fin n → Fin n → Int, (su fun x => su fun y => bi (R x y) * (A x y + B x y + C x y + D x y + 2 * E x y - G x y)) = (su fun x => su fun y => bi (R x y) * A x y) + (su fun x => su fun y => bi (R x y) * B x y)
      + (su fun x => su fun y => bi (R x y) * C x y) + (su fun x => su fun y => bi (R x y) * D x y) + 2 * (su fun x => su fun y => bi (R x y) * E x y) - su fun x => su fun y => bi (R x y) * G x y := fun A B C D E G => by
    rw [← su_smul, ← su_add, ← su_add, ← su_add, ← su_add, ← su_sub]
    refine su_congr fun x => ?_
    rw [← su_smul, ← su_add, ← su_add, ← su_add, ← su_add, ← su_sub]
    exact su_congr fun y => by grind
  rw [e] at k
  have p1 := h.kd_pairs c fun x => !r x
  have p2 := h.kd_pairs c fun x => !r x && !v x
  have p3 := h.kd_pairs c r
  have p4 := h.kd_pairs c w
  have p5 := h.kd_pairs c v
  have p6 := h.prod_bi (kd J c fun x => w x && !r x) (kd J c v) c kd_grp kd_grp
  have b1 := kd_le (J := J) c fun x => !r x
  have b2 := kd_le (J := J) c fun x => !r x && !v x
  have b3 := kd_le (J := J) c r
  have b4 := kd_le (J := J) c w
  have b5 := kd_le (J := J) c v
  have b6 := kd_le (J := J) c fun x => w x && !r x
  have s1 : (su fun x => bi (kd J c r x)) + (su fun x => bi (kd J c (fun x => !r x) x)) = gs J c := split_group J c r
  have s2 : gs J c ≤ (su fun x => bi (kd J c (fun x => !r x && !v x) x)) + (su fun x => bi (kd J c r x)) + su fun x => bi (kd J c v x) := by
    unfold gs kd
    rw [← su_add, ← su_add]
    exact su_le fun x => by dsimp only; cases Nat.beq (J x) c <;> cases r x <;> cases v x <;> decide
  have s3 : (su fun x => bi (kd J c w x)) = (su fun x => bi (kd J c r x)) + su fun x => bi (kd J c (fun x => w x && !r x) x) := by
    unfold kd
    rw [← su_add]
    refine su_congr fun x => ?_
    have a := hw x
    dsimp only
    revert a
    cases Nat.beq (J x) c <;> cases r x <;> cases w x <;> decide
  exact num1 ((Int.add_comm _ _).trans s1) s2 s3 (by omega) b1.1 b2.1 b5.1 b6.1 b2.2 b5.2 b4.2 (by omega)
end
end BookCrossing.Stable
