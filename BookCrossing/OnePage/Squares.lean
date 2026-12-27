import BookCrossing.OnePage.Terms
/-! Sums over all triples and quadruples of vertices. The sum of the terms `T1` is a sum of squares and therefore nonnegative. -/
namespace BookCrossing.OnePage
open BookCrossing

/-- sum over all triples -/
def S3 {α : Type} (L : List α) (F : α → α → α → Int) : Int := lsum (fun a => lsum (fun b => lsum (fun c => F a b c) L) L) L

section
variable {α : Type} (L : List α)
theorem S3_ext {F K : α → α → α → Int} (h : ∀ a b c, F a b c = K a b c) : S3 L F = S3 L K := by simp only [S3, h]
theorem S3_add (F K : α → α → α → Int) : S3 L (fun a b c => F a b c + K a b c) = S3 L F + S3 L K := by simp only [S3, lsum_add]
theorem S3_smul (r : Int) (F : α → α → α → Int) : S3 L (fun a b c => r * F a b c) = r * S3 L F := by simp only [S3, lsum_smul]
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
/-- sum over all quadruples -/
def S4 {α : Type} (L : List α) (F : α → α → α → α → Int) : Int := lsum (fun a => S3 L (F a)) L

section
variable {α : Type} (L : List α)
theorem S4_ext {F K : α → α → α → α → Int} (h : ∀ a b c d, F a b c d = K a b c d) : S4 L F = S4 L K := lsum_ext (fun a => S3_ext L (h a)) L
theorem S4_add (F K : α → α → α → α → Int) : S4 L (fun a b c d => F a b c d + K a b c d) = S4 L F + S4 L K := by simp only [S4, S3_add, lsum_add]
theorem S4_smul (r : Int) (F : α → α → α → α → Int) : S4 L (fun a b c d => r * F a b c d) = r * S4 L F := by simp only [S4, S3_smul, lsum_smul]
theorem S4_sub (F K : α → α → α → α → Int) : S4 L (fun a b c d => F a b c d - K a b c d) = S4 L F - S4 L K := by
  have h1 := S4_add L F fun a b c d => (-1) * K a b c d
  rw [S4_smul] at h1
  rw [S4_ext L (fun a b c d => show F a b c d - K a b c d = F a b c d + (-1) * K a b c d by omega), h1]; omega
theorem S4_nonneg {F : α → α → α → α → Int} (h : ∀ a b c d, 0 ≤ F a b c d) : 0 ≤ S4 L F := by
  have h1 := lsum_mono (F := fun _ => 0) (L := L) fun a _ => S3_nonneg L (h a)
  rw [lsum_const] at h1
  show 0 ≤ lsum (fun a => S3 L (F a)) L
  omega
theorem S4_const (r : Int) : S4 L (fun _ _ _ _ => r) = r * ((L.length : Int) * L.length * L.length * L.length) := by
  simp only [S4, S3_const, lsum_const]; grind
theorem S4_swap12 (F : α → α → α → α → Int) : S4 L (fun a b c d => F b a c d) = S4 L F := by
  simp only [S4, S3]
  exact lsum_comm (fun a b => lsum (fun c => lsum (fun d => F b a c d) L) L) L L
theorem S4_swap23 (F : α → α → α → α → Int) : S4 L (fun a b c d => F a c b d) = S4 L F := lsum_ext (fun a => S3_swap12 L (F a)) L
theorem S4_swap34 (F : α → α → α → α → Int) : S4 L (fun a b c d => F a b d c) = S4 L F := lsum_ext (fun a => S3_swap23 L (F a)) L
theorem S4_sym4 (F : α → α → α → α → Int) : S4 L (sym4 F) = 24 * S4 L F := by
  have h1 : ∀ K : α → α → α → α → Int, S4 L (fun a b c d => sym3 (K a) b c d) = 6 * S4 L K := by
    intro K
    show lsum (fun a => S3 L (sym3 (K a))) L = 6 * lsum (fun a => S3 L (K a)) L
    rw [lsum_ext fun a => S3_sym3 L (K a), lsum_smul]
  have h2 : S4 L (fun a b c d => sym3 (F b) a c d) = 6 * S4 L F := (S4_swap12 L fun a b c d => sym3 (F a) b c d).trans (h1 F)
  have h3 : S4 L (fun a b c d => sym3 (F c) a b d) = 6 * S4 L F := (S4_swap23 L fun a b c d => sym3 (F b) a c d).trans h2
  have h4 : S4 L (fun a b c d => sym3 (F d) a b c) = 6 * S4 L F := (S4_swap34 L fun a b c d => sym3 (F c) a b d).trans h3
  show S4 L (fun a b c d => sym3 (F a) b c d + sym3 (F b) a c d + (sym3 (F c) a b d + sym3 (F d) a b c)) = _
  rw [S4_add L (fun a b c d => sym3 (F a) b c d + sym3 (F b) a c d) (fun a b c d => sym3 (F c) a b d + sym3 (F d) a b c), S4_add L (fun a b c d => sym3 (F a) b c d) (fun a b c d => sym3 (F b) a c d),
    S4_add L (fun a b c d => sym3 (F c) a b d) (fun a b c d => sym3 (F d) a b c), h1, h2, h3, h4]
  omega
end
/-! ## Sums of squares -/
theorem square2 {α β ρ : Type} (T : List ρ) (u : ρ → α → β → Int) (I : List α) (J : List β) :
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
variable {ι κ : Type} (C : Cert) (x : ι → Nat) (y : κ → Nat) (g : ι → κ → Bool) (I : List ι) (J : List κ)
theorem lsum_nonneg {α : Type} {F : α → Int} (h : ∀ a, 0 ≤ F a) (L : List α) : 0 ≤ lsum F L := by
  have h1 := lsum_mono (F := fun _ => 0) (L := L) fun a _ => h a
  rw [lsum_const] at h1; omega
/-- the rows of a table as one list -/
def prL (L : List Nat) : List (Nat × Nat) := L.flatMap fun N => three.map fun i => (N, i)
theorem lsum_prL (F : Nat → Nat → Int) : ∀ L : List Nat, lsum (fun N => lsum (F N) three) L = lsum (fun p => F p.1 p.2) (prL L)
  | [] => rfl
  | N :: L => by
    show lsum (F N) three + lsum (fun N => lsum (F N) three) L = lsum (fun p => F p.1 p.2) (three.map (fun i => (N, i)) ++ prL L)
    rw [lsum_append, lsum_map, lsum_prL F L]
/-- a row as a function of the gap and the other arguments -/
def row (m q : Nat) (p : Nat × Nat) (g : Nat) (f : Nat → Bool) : Int := ph 48 (m + q) (p.1 % W 48 (m + q)) p.2 (fix m g f)
theorem gram_prL (m q : Nat) (L : List Nat) (g h : Nat) (f f' : Nat → Bool) : gram m q L g h f f' = lsum (fun p => row m q p g f * row m q p h f') (prL L) :=
  lsum_prL (fun N i => ph 48 (m + q) (N % W 48 (m + q)) i (fix m g f) * ph 48 (m + q) (N % W 48 (m + q)) i (fix m h f')) L
theorem T1_sum (w : Bool) (i0 i1 : ι) (j0 j1 : κ) : 0 ≤ lsum (fun i2 => lsum (fun i3 => lsum (fun j2 => lsum (fun j3 => T1 C x y g w i0 i1 i2 i3 j0 j1 j2 j3) J) J) I) I := by
  unfold T1
  generalize (bif w then y j0 else x i1) = r1
  generalize (bif w then x i1 else y j0) = r2
  cases srt (x i0) r1 r2 (y j1)
  · simp only [Bool.cond_false, lsum_const]; simp
  · simp only [Bool.cond_true, gram_prL]
    exact square2 (prL _) (fun p i j => row 5 5 p (gap44 (x i0) r1 r2 (y j1) (x i) (y j)) (bl [g i j0, g i j1, g i0 j, g i1 j, g i j])) I J
theorem T1_nonneg (w : Bool) : 0 ≤ S4 I fun i0 i1 i2 i3 => S4 J (T1 C x y g w i0 i1 i2 i3) := by
  refine lsum_nonneg (fun i0 => lsum_nonneg (fun i1 => ?_) I) I
  have e : lsum (fun i2 => lsum (fun i3 => S4 J (T1 C x y g w i0 i1 i2 i3)) I) I = lsum (fun j0 => lsum (fun j1 => lsum (fun i2 => lsum (fun i3 => lsum (fun j2 => lsum (fun j3 => T1 C x y g w i0 i1 i2 i3 j0 j1 j2 j3) J) J) I) I) J) J := by
    have h1 : ∀ i2, lsum (fun i3 => S4 J (T1 C x y g w i0 i1 i2 i3)) I = lsum (fun j0 => lsum (fun j1 => lsum (fun i3 => lsum (fun j2 => lsum (fun j3 => T1 C x y g w i0 i1 i2 i3 j0 j1 j2 j3) J) J) I) J) J := by
      intro i2
      show lsum (fun i3 => lsum (fun j0 => lsum (fun j1 => lsum (fun j2 => lsum (fun j3 => T1 C x y g w i0 i1 i2 i3 j0 j1 j2 j3) J) J) J) J) I = _
      rw [lsum_comm]
      exact lsum_ext (fun j0 => lsum_comm _ _ _) J
    rw [lsum_ext h1, lsum_comm]
    exact lsum_ext (fun j0 => lsum_comm _ _ _) J
  rw [e]
  exact lsum_nonneg (fun j0 => lsum_nonneg (fun j1 => T1_sum C x y g I J w i0 i1 j0 j1) J) J
/-- the sum of all squares over all choices of the vertices -/
theorem SQ_nonneg : 0 ≤ S4 I fun i0 i1 i2 i3 => S4 J (SQ C x y g i0 i1 i2 i3) := by
  have e : ∀ i0 i1 i2 i3, S4 J (SQ C x y g i0 i1 i2 i3) = S4 J (T1 C x y g false i0 i1 i2 i3) + S4 J (T1 C x y g true i0 i1 i2 i3) := by
    intro i0 i1 i2 i3
    rw [← S4_add]; rfl
  rw [S4_ext I e, S4_add I (fun i0 i1 i2 i3 => S4 J (T1 C x y g false i0 i1 i2 i3)) (fun i0 i1 i2 i3 => S4 J (T1 C x y g true i0 i1 i2 i3))]
  have h1 := T1_nonneg C x y g I J false
  have h2 := T1_nonneg C x y g I J true
  omega
end
end BookCrossing.OnePage
