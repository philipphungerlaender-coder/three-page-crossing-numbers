import BookCrossing.Check.Drawing
/-! Deleting a vertex of the first part: every crossing of a drawing of `K_{m+1,n}` survives in all but two of the `m + 1` drawings of `K_{m,n}`. -/
namespace BookCrossing

/-- the vertices different from `i` -/
def skip {m : Nat} (i : Fin (m + 1)) (j : Fin m) : Fin (m + 1) := if j.val < i.val then j.castSucc else j.succ
theorem skip_val {m : Nat} (i : Fin (m + 1)) (j : Fin m) : (skip i j).val = if j.val < i.val then j.val else j.val + 1 := by
  unfold skip; split <;> rfl
theorem skip_inj {m : Nat} (i : Fin (m + 1)) (j k : Fin m) (h : skip i j = skip i k) : j = k := by
  have h1 := congrArg Fin.val h
  rw [skip_val, skip_val] at h1
  apply Fin.ext
  split at h1 <;> split at h1 <;> omega

theorem sum_skip : ∀ (m : Nat) (i : Fin (m + 1)) (F : Fin (m + 1) → Nat), sumFin m (fun j => F (skip i j)) + F i = sumFin (m + 1) F
  | 0, i, F => by
    rw [sumFin_last]
    have : i = Fin.last 0 := Fin.ext (by have := i.isLt; show i.val = 0; omega)
    rw [this]; rfl
  | m + 1, i, F => by
    by_cases h : i.val = m + 1
    · have e : i = Fin.last (m + 1) := Fin.ext h
      rw [e, sumFin_last (m + 1) F]
      congr 1
      apply sumFin_congr; intro j
      congr 1
      apply Fin.ext
      rw [skip_val, ite_eq_left (show j.val < (Fin.last (m + 1)).val from j.isLt)]; rfl
    · have hi : i.val < m + 1 := by have := i.isLt; omega
      let i' : Fin (m + 1) := ⟨i.val, hi⟩
      have e : i = i'.castSucc := rfl
      rw [sumFin_last, sumFin_last]
      have h1 : sumFin m (fun j => F (skip i j.castSucc)) = sumFin m fun j => (fun x : Fin (m + 1) => F x.castSucc) (skip i' j) := by
        apply sumFin_congr; intro j
        show F _ = F _
        congr 1
        apply Fin.ext
        rw [skip_val]
        show _ = (skip i' j).val
        rw [skip_val]; rfl
      have h2 : skip i (Fin.last m) = Fin.last (m + 1) := by
        apply Fin.ext
        rw [skip_val, ite_eq_right (show ¬ (Fin.last m).val < i.val by show ¬ m < i.val; omega)]; rfl
      have ih := sum_skip m i' fun x => F x.castSucc
      rw [h1, h2]
      have h3 : F i = F i'.castSucc := by rw [← e]
      rw [h3]
      have ih' : sumFin m (fun j => (fun x : Fin (m + 1) => F x.castSucc) (skip i' j)) + F i'.castSucc = sumFin (m + 1) fun x => F x.castSucc := ih
      omega

/-- double sums without one index -/
theorem sum_skip2 (m : Nat) (G : Fin (m + 1) → Fin (m + 1) → Nat) (h0 : ∀ i, G i i = 0) :
    sumFin (m + 1) (fun i => sumFin m fun j => sumFin m fun k => G (skip i j) (skip i k)) + 2 * sumFin (m + 1) (fun j => sumFin (m + 1) fun k => G j k) = (m + 1) * sumFin (m + 1) fun j => sumFin (m + 1) fun k => G j k := by
  have key : ∀ i, sumFin m (fun j => sumFin m fun k => G (skip i j) (skip i k)) + (sumFin (m + 1) (fun j => G j i) + sumFin (m + 1) fun k => G i k) = sumFin (m + 1) fun j => sumFin (m + 1) fun k => G j k := by
    intro i
    have h1 := sum_skip m i fun x => sumFin (m + 1) fun k => G x k
    have h2 : sumFin m (fun j => sumFin (m + 1) fun k => G (skip i j) k) = sumFin m (fun j => sumFin m fun k => G (skip i j) (skip i k)) + sumFin m fun j => G (skip i j) i := by
      rw [← sumFin_add]
      apply sumFin_congr; intro j
      exact (sum_skip m i fun k => G (skip i j) k).symm
    have h3 := sum_skip m i fun x => G x i
    have h4 := h0 i
    omega
  have h1 : sumFin (m + 1) (fun i => sumFin m (fun j => sumFin m fun k => G (skip i j) (skip i k)) + (sumFin (m + 1) (fun j => G j i) + sumFin (m + 1) fun k => G i k)) = sumFin (m + 1) fun _ => sumFin (m + 1) fun j => sumFin (m + 1) fun k => G j k :=
    sumFin_congr key
  rw [sumFin_add, sumFin_add] at h1
  have h2 : sumFin (m + 1) (fun i => sumFin (m + 1) fun j => G j i) = sumFin (m + 1) fun j => sumFin (m + 1) fun k => G j k := sumFin_comm _ _ fun i j => G j i
  have h3 : ∀ (n c : Nat), sumFin n (fun _ => c) = n * c := by
    intro n c
    induction n with
    | zero => rw [Nat.zero_mul]; rfl
    | succ n ih => rw [sumFin_last, ih, Nat.succ_mul]
  rw [h2, h3] at h1
  omega

/-- the drawing without the vertex `a i` -/
def drop {m n k : Nat} (D : BookDrawing (m + 1) n k) (i : Fin (m + 1)) : BookDrawing m n k where
  a j := D.a (skip i j)
  b := D.b
  a_inj j j' h := skip_inj i j j' (D.a_inj _ _ h)
  b_inj := D.b_inj
  ab j p := D.ab (skip i j) p
  page j p := D.page (skip i j) p

theorem sum_drop {m n k : Nat} (D : BookDrawing (m + 1) n k) : sumFin (m + 1) (fun i => crossings (drop D i)) + 2 * crossings D = (m + 1) * crossings D := by
  have h0 : ∀ (p q : Fin n) (i : Fin (m + 1)), (if D.page i p = D.page i q ∧ Alternate (D.a i) (D.b p) (D.a i) (D.b q) then 1 else 0) = 0 := by
    intro p q i
    rw [ite_eq_right]
    intro h
    have := h.2
    unfold Alternate at this; omega
  have h1 := fun p q => sum_skip2 m (fun i j => if D.page i p = D.page j q ∧ Alternate (D.a i) (D.b p) (D.a j) (D.b q) then 1 else 0) (h0 p q)
  have mul : ∀ (n c : Nat) (F : Fin n → Nat), sumFin n (fun i => c * F i) = c * sumFin n F := by
    intro n c
    induction n with
    | zero => intro F; rfl
    | succ n ih => intro F; rw [sumFin_last, sumFin_last, ih, Nat.mul_add]
  have e1 : sumFin (m + 1) (fun i => crossings (drop D i)) = sumFin n fun p => sumFin n fun q => if p < q then sumFin (m + 1) fun i => cr (drop D i) p q else 0 := by
    show sumFin (m + 1) (fun i => sumFin n fun p => sumFin n fun q => if p < q then cr (drop D i) p q else 0) = _
    rw [sumFin_comm]
    apply sumFin_congr; intro p
    rw [sumFin_comm]
    apply sumFin_congr; intro q
    by_cases h : p < q
    · rw [ite_eq_left h]; apply sumFin_congr; intro i; rw [ite_eq_left h]
    · rw [ite_eq_right h, sumFin_congr fun i => ite_eq_right h]; exact sumFin_zero _
  have e2 : crossings D = sumFin n fun p => sumFin n fun q => if p < q then cr D p q else 0 := rfl
  rw [e1, e2, ← mul, ← mul, ← sumFin_add]
  apply sumFin_congr; intro p
  rw [← mul, ← mul, ← sumFin_add]
  apply sumFin_congr; intro q
  by_cases h : p < q
  · rw [ite_eq_left h, ite_eq_left h]; exact h1 p q
  · rw [ite_eq_right h, ite_eq_right h]; omega

/-- From `m` to `m + 1`: `x` and `y` are the coefficients for `m`, multiplied by `m (m - 1)`. In the applications `X` is `n²` and `Y` is linear in `n`. -/
theorem averaging {m n k x y z X Y : Nat} (hm : 2 ≤ m) (H : ∀ D : BookDrawing m n k, x * (m * (m - 1)) * X ≤ z * crossings D + y * (m * (m - 1)) * Y) (D : BookDrawing (m + 1) n k) :
    x * ((m + 1) * m) * X ≤ z * crossings D + y * ((m + 1) * m) * Y := by
  have h1 := sum_drop D
  have mono : ∀ (N : Nat) (F G : Fin N → Nat), (∀ i, F i ≤ G i) → sumFin N F ≤ sumFin N G := by
    intro N
    induction N with
    | zero => intro F G _; exact Nat.le_refl _
    | succ N ih => intro F G h; rw [sumFin_last, sumFin_last]; exact Nat.add_le_add (ih _ _ fun i => h i.castSucc) (h (Fin.last N))
  have const : ∀ (N c : Nat), sumFin N (fun _ => c) = N * c := by
    intro N c
    induction N with
    | zero => rw [Nat.zero_mul]; rfl
    | succ N ih => rw [sumFin_last, ih, Nat.succ_mul]
  have mul : ∀ (N c : Nat) (F : Fin N → Nat), sumFin N (fun i => c * F i) = c * sumFin N F := by
    intro N c
    induction N with
    | zero => intro F; rfl
    | succ N ih => intro F; rw [sumFin_last, sumFin_last, ih, Nat.mul_add]
  have h2 := mono (m + 1) (fun _ => x * (m * (m - 1)) * X) (fun i => z * crossings (drop D i) + y * (m * (m - 1)) * Y) fun i => H (drop D i)
  rw [const, sumFin_add, mul, const] at h2
  obtain ⟨d, rfl⟩ : ∃ d, m = d + 2 := ⟨m - 2, by omega⟩
  have e0 : d + 2 - 1 = d + 1 := rfl
  rw [e0] at h2
  have h3 : sumFin (d + 2 + 1) (fun i => crossings (drop D i)) = (d + 1) * crossings D := by
    have e : (d + 2 + 1) * crossings D = (d + 1) * crossings D + 2 * crossings D := by rw [← Nat.add_mul]
    omega
  rw [h3] at h2
  have h4 : (d + 1) * (x * ((d + 2 + 1) * (d + 2)) * X) ≤ (d + 1) * (z * crossings D + y * ((d + 2 + 1) * (d + 2)) * Y) := by
    have e1 : (d + 1) * (x * ((d + 2 + 1) * (d + 2)) * X) = (d + 2 + 1) * (x * ((d + 2) * (d + 1)) * X) := by grind
    have e2 : (d + 1) * (z * crossings D + y * ((d + 2 + 1) * (d + 2)) * Y) = z * ((d + 1) * crossings D) + (d + 2 + 1) * (y * ((d + 2) * (d + 1)) * Y) := by grind
    rw [e1, e2]; exact h2
  exact Nat.le_of_mul_le_mul_left h4 (Nat.succ_pos d)
end BookCrossing
