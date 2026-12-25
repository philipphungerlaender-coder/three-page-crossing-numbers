import BookCrossing.Flag.Config
/-! Sums over all triples of vertices in both parts. The three kinds of terms are sums of squares and have nonnegative sums. -/
namespace BookCrossing.Flag
open BookCrossing BookCrossing.Num

/-- sum over all triples -/
def S3 {α : Type} (L : List α) (F : α → α → α → Int) : Int := lsum (fun a => lsum (fun b => lsum (fun c => F a b c) L) L) L

section
variable {α : Type} (L : List α)
theorem S3_ext {F K : α → α → α → Int} (h : ∀ a b c, F a b c = K a b c) : S3 L F = S3 L K := by simp only [S3, h]
theorem S3_add (F K : α → α → α → Int) : S3 L (fun a b c => F a b c + K a b c) = S3 L F + S3 L K := by simp only [S3, lsum_add]
theorem S3_smul (r : Int) (F : α → α → α → Int) : S3 L (fun a b c => r * F a b c) = r * S3 L F := by simp only [S3, lsum_smul]
theorem S3_sub (F K : α → α → α → Int) : S3 L (fun a b c => F a b c - K a b c) = S3 L F - S3 L K := by
  have h1 := S3_add L F fun a b c => (-1) * K a b c
  rw [S3_smul] at h1
  rw [S3_ext L (fun a b c => show F a b c - K a b c = F a b c + (-1) * K a b c by omega), h1]; omega
theorem S3_mono {F K : α → α → α → Int} (h : ∀ a b c, F a b c ≤ K a b c) : S3 L F ≤ S3 L K :=
  lsum_mono fun a _ => lsum_mono fun b _ => lsum_mono fun c _ => h a b c
theorem S3_nonneg {F : α → α → α → Int} (h : ∀ a b c, 0 ≤ F a b c) : 0 ≤ S3 L F := by
  have h1 := S3_mono L (F := fun _ _ _ => 0) h
  have h2 : S3 L (fun _ _ _ => (0 : Int)) = 0 := by simp only [S3, lsum_const]; simp
  omega
theorem S3_const (r : Int) : S3 L (fun _ _ _ => r) = r * ((L.length : Int) * L.length * L.length) := by
  simp only [S3, lsum_const]; grind
theorem S3_swap23 (F : α → α → α → Int) : S3 L (fun a b c => F a c b) = S3 L F := by
  simp only [S3]
  exact lsum_ext (fun a => lsum_comm (fun b c => F a c b) L L) L
theorem S3_swap12 (F : α → α → α → Int) : S3 L (fun a b c => F b a c) = S3 L F := by
  simp only [S3]
  exact lsum_comm (fun a b => lsum (fun c => F b a c) L) L L
theorem S3_sym3 (F : α → α → α → Int) : S3 L (sym3 F) = 6 * S3 L F := by
  have h1 := S3_swap23 L F
  have h2 := S3_swap12 L F
  have h3 : S3 L (fun a b c => F b c a) = S3 L F := (S3_swap12 L fun a b c => F a c b).trans h1
  have h4 : S3 L (fun a b c => F c a b) = S3 L F := (S3_swap23 L fun a b c => F b a c).trans h2
  have h5 : S3 L (fun a b c => F c b a) = S3 L F := (S3_swap23 L fun a b c => F b c a).trans h3
  show S3 L (fun a b c => F a b c + F a c b + (F b a c + F b c a) + (F c a b + F c b a)) = _
  rw [S3_add L (fun a b c => F a b c + F a c b + (F b a c + F b c a)) (fun a b c => F c a b + F c b a), S3_add L (fun a b c => F a b c + F a c b) (fun a b c => F b a c + F b c a),
    S3_add L (fun a b c => F a b c) (fun a b c => F a c b), S3_add L (fun a b c => F b a c) (fun a b c => F b c a), S3_add L (fun a b c => F c a b) (fun a b c => F c b a), h1, h2, h3, h4, h5]
  show S3 L F + S3 L F + _ + _ = _
  omega
theorem S3_lsum {β : Type} (L' : List β) (F : α → α → α → β → Int) : S3 L (fun a b c => lsum (F a b c) L') = lsum (fun d => S3 L fun a b c => F a b c d) L' := by
  simp only [S3]
  rw [← lsum_comm (fun a d => lsum (fun b => lsum (fun c => F a b c d) L) L)]
  refine lsum_ext (fun a => ?_) L
  rw [← lsum_comm (fun b d => lsum (fun c => F a b c d) L)]
  refine lsum_ext (fun b => ?_) L
  rw [← lsum_comm (fun c d => F a b c d)]
end
theorem S3_comm {α β : Type} (L : List α) (L' : List β) (F : α → α → α → β → β → β → Int) :
    S3 L (fun a b c => S3 L' (F a b c)) = S3 L' fun a' b' c' => S3 L fun a b c => F a b c a' b' c' := by
  show S3 L (fun a b c => lsum (fun a' => lsum (fun b' => lsum (fun c' => F a b c a' b' c') L') L') L') = lsum (fun a' => lsum (fun b' => lsum (fun c' => S3 L fun a b c => F a b c a' b' c') L') L') L'
  rw [S3_lsum L L' fun a b c a' => lsum (fun b' => lsum (fun c' => F a b c a' b' c') L') L']
  refine lsum_ext (fun a' => ?_) L'
  rw [S3_lsum L L' fun a b c b' => lsum (fun c' => F a b c a' b' c') L']
  refine lsum_ext (fun b' => ?_) L'
  rw [S3_lsum L L' fun a b c c' => F a b c a' b' c']

theorem S3_sym3_out {α β : Type} (J : List β) (F : α → α → α → β → β → β → Int) (a b c : α) :
    S3 J (fun u v w => sym3 (fun i0 i1 i2 => F i0 i1 i2 u v w) a b c) = sym3 (fun i0 i1 i2 => S3 J (F i0 i1 i2)) a b c := by
  simp only [sym3, S3_add]

/-! ## Sums of squares -/
theorem lsum_mul2 {β : Type} (u v : β → Int) (L : List β) : lsum (fun a => lsum (fun b => u a * v b) L) L = lsum u L * lsum v L := lsum_mul u v L
theorem gram {β ρ : Type} (T : List ρ) (u : ρ → β → Int) (L : List β) : 0 ≤ lsum (fun a => lsum (fun b => lsum (fun R => u R a * u R b) T) L) L := by
  induction T with
  | nil =>
    have : lsum (fun a => lsum (fun b => lsum (fun R => u R a * u R b) []) L) L = 0 := by simp only [lsum, lsum_const]; simp
    omega
  | cons R T ih =>
    have h : lsum (fun a => lsum (fun b => lsum (fun R => u R a * u R b) (R :: T)) L) L = lsum (u R) L * lsum (u R) L + lsum (fun a => lsum (fun b => lsum (fun R => u R a * u R b) T) L) L := by
      simp only [lsum]
      rw [← lsum_mul, ← lsum_add]
      exact lsum_ext (fun a => lsum_add _ _ _) _
    have := mul_self_nonneg (lsum (u R) L)
    omega
theorem gram2 {α β ρ : Type} (T : List ρ) (u : ρ → α → β → Int) (I : List α) (J : List β) :
    0 ≤ lsum (fun i => lsum (fun i' => lsum (fun j => lsum (fun j' => lsum (fun R => u R i j * u R i' j') T) J) J) I) I := by
  induction T with
  | nil =>
    have : lsum (fun i => lsum (fun i' => lsum (fun j => lsum (fun j' => lsum (fun R => u R i j * u R i' j') []) J) J) I) I = 0 := by simp only [lsum, lsum_const]; simp
    omega
  | cons R T ih =>
    have h : lsum (fun i => lsum (fun i' => lsum (fun j => lsum (fun j' => lsum (fun R => u R i j * u R i' j') (R :: T)) J) J) I) I =
        lsum (fun i => lsum (u R i) J) I * lsum (fun i => lsum (u R i) J) I + lsum (fun i => lsum (fun i' => lsum (fun j => lsum (fun j' => lsum (fun R => u R i j * u R i' j') T) J) J) I) I := by
      simp only [lsum]
      rw [← lsum_mul, ← lsum_add]
      refine lsum_ext (fun i => ?_) _
      rw [← lsum_add]
      refine lsum_ext (fun i' => ?_) _
      rw [← lsum_mul, ← lsum_add]
      exact lsum_ext (fun j => lsum_add _ _ _) _
    have := mul_self_nonneg (lsum (fun i => lsum (u R i) J) I)
    omega

section
variable {ι κ : Type} (x : ι → Nat) (y : κ → Nat) (c : ι → κ → Nat) (I : List ι) (J : List κ)
theorem T1_sum (i0 i1 i2 : ι) (j0 : κ) : 0 ≤ lsum (fun j1 => lsum (fun j2 => T1 x y c i0 i1 i2 j0 j1 j2) J) J := by
  unfold T1 t1
  cases (cyc (x i0) (x i1) (x i2) && cyc (x i2) (y j0) (x i0))
  · simp only [Bool.cond_false, lsum_const]; simp
  · simp only [Bool.cond_true]
    exact gram (tb (c i0 j0) (c i1 j0) (c i2 j0)) (fun R j => vl (prm (c i0 j0) (c i1 j0) (c i2 j0)) (ent R (gap1 (x i0) (x i1) (x i2) (y j0) (y j))) (c i0 j) (c i1 j) (c i2 j)) J
theorem T1_nonneg : 0 ≤ S3 I fun i0 i1 i2 => S3 J (T1 x y c i0 i1 i2) := by
  apply S3_nonneg
  intro i0 i1 i2
  have h := lsum_mono (F := fun _ => 0) (L := J) fun j0 _ => T1_sum x y c J i0 i1 i2 j0
  rw [lsum_const] at h
  show 0 ≤ lsum (fun j0 => lsum (fun j1 => lsum (fun j2 => T1 x y c i0 i1 i2 j0 j1 j2) J) J) J
  omega
theorem T2_nonneg : 0 ≤ S3 I fun i0 i1 i2 => S3 J (T2 x y c i0 i1 i2) := by
  rw [S3_comm]
  exact T1_nonneg y x (fun j i => c i j) J I
theorem T3_nonneg : 0 ≤ S3 I fun i0 i1 i2 => S3 J (T3 x y c i0 i1 i2) := by
  have key : ∀ i0 j0, 0 ≤ lsum (fun i1 => lsum (fun i2 => lsum (fun j1 => lsum (fun j2 => T3 x y c i0 i1 i2 j0 j1 j2) J) J) I) I := by
    intro i0 j0
    unfold T3 t3
    exact gram2 tab3 (fun R i j => vl (prm (c i0 j0) (c i0 j0) (c i0 j0)) (ent R (gap3 (x i0) (y j0) (x i) (y j))) (c i j0) (c i0 j) (c i j)) I J
  have h1 : ∀ i0, 0 ≤ lsum (fun i1 => lsum (fun i2 => S3 J (T3 x y c i0 i1 i2)) I) I := by
    intro i0
    have e : lsum (fun i1 => lsum (fun i2 => S3 J (T3 x y c i0 i1 i2)) I) I = lsum (fun j0 => lsum (fun i1 => lsum (fun i2 => lsum (fun j1 => lsum (fun j2 => T3 x y c i0 i1 i2 j0 j1 j2) J) J) I) I) J := by
      rw [← lsum_comm (fun i1 j0 => lsum (fun i2 => lsum (fun j1 => lsum (fun j2 => T3 x y c i0 i1 i2 j0 j1 j2) J) J) I)]
      refine lsum_ext (fun i1 => ?_) I
      rw [← lsum_comm (fun i2 j0 => lsum (fun j1 => lsum (fun j2 => T3 x y c i0 i1 i2 j0 j1 j2) J) J)]
      rfl
    have h := lsum_mono (F := fun _ => 0) (L := J) fun j0 _ => key i0 j0
    rw [lsum_const] at h
    rw [e]; omega
  have h := lsum_mono (F := fun _ => 0) (L := I) fun i0 _ => h1 i0
  rw [lsum_const] at h
  show 0 ≤ lsum (fun i0 => lsum (fun i1 => lsum (fun i2 => S3 J (T3 x y c i0 i1 i2)) I) I) I
  omega
end
end BookCrossing.Flag
