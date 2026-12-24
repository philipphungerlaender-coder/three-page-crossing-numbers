/-! Sums of integers over lists. -/
namespace BookCrossing

def lsum {ι : Type} (F : ι → Int) : List ι → Int
  | [] => 0
  | a :: L => F a + lsum F L
/-- double sum over all ordered pairs -/
def dsum {ι : Type} (F : ι → ι → Int) (L : List ι) : Int := lsum (fun x => lsum (F x) L) L

theorem lsum_congr {ι : Type} {F G : ι → Int} : ∀ {L : List ι}, (∀ a, a ∈ L → F a = G a) → lsum F L = lsum G L
  | [], _ => rfl
  | a :: L, h => by
    simp only [lsum]
    rw [h a (by simp), lsum_congr fun b hb => h b (by simp [hb])]
theorem lsum_ext {ι : Type} {F G : ι → Int} (h : ∀ a, F a = G a) (L : List ι) : lsum F L = lsum G L := lsum_congr fun a _ => h a
theorem lsum_add {ι : Type} (F G : ι → Int) : ∀ L, lsum (fun a => F a + G a) L = lsum F L + lsum G L
  | [] => rfl
  | a :: L => by simp only [lsum, lsum_add F G L]; omega
theorem lsum_smul {ι : Type} (c : Int) (F : ι → Int) : ∀ L, lsum (fun a => c * F a) L = c * lsum F L
  | [] => by simp [lsum]
  | a :: L => by simp only [lsum, lsum_smul c F L]; grind
theorem lsum_smul_right {ι : Type} (c : Int) (F : ι → Int) (L : List ι) : lsum (fun a => F a * c) L = lsum F L * c := by
  rw [lsum_ext (fun a => Int.mul_comm (F a) c), lsum_smul, Int.mul_comm]
theorem lsum_const {ι : Type} (c : Int) : ∀ L : List ι, lsum (fun _ => c) L = c * L.length
  | [] => by simp [lsum]
  | a :: L => by simp only [lsum, lsum_const c L, List.length_cons, Int.natCast_add]; grind
theorem lsum_mono {ι : Type} {F G : ι → Int} : ∀ {L : List ι}, (∀ a, a ∈ L → F a ≤ G a) → lsum F L ≤ lsum G L
  | [], _ => Int.le_refl _
  | a :: L, h => by
    simp only [lsum]
    exact Int.add_le_add (h a (by simp)) (lsum_mono fun b hb => h b (by simp [hb]))
theorem lsum_append {ι : Type} (F : ι → Int) : ∀ L L' : List ι, lsum F (L ++ L') = lsum F L + lsum F L'
  | [], L' => by simp [lsum]
  | a :: L, L' => by simp only [List.cons_append, lsum, lsum_append F L L']; omega
theorem lsum_map {ι κ : Type} (φ : κ → ι) (F : ι → Int) : ∀ L : List κ, lsum F (L.map φ) = lsum (fun a => F (φ a)) L
  | [] => rfl
  | a :: L => by simp only [List.map_cons, lsum, lsum_map φ F L]
theorem lsum_comm {ι κ : Type} (F : ι → κ → Int) (L' : List κ) : ∀ L : List ι, lsum (fun a => lsum (F a) L') L = lsum (fun b => lsum (fun a => F a b) L) L'
  | [] => by simp only [lsum]; rw [lsum_const]; simp
  | a :: L => by simp only [lsum]; rw [lsum_comm F L' L, ← lsum_add]
theorem lsum_mul {ι : Type} (u v : ι → Int) (L : List ι) : lsum (fun a => lsum (fun b => u a * v b) L) L = lsum u L * lsum v L := by
  rw [lsum_ext (fun a => lsum_smul (u a) v L), lsum_smul_right]

theorem dsum_add {ι : Type} (F G : ι → ι → Int) (L : List ι) : dsum (fun a b => F a b + G a b) L = dsum F L + dsum G L := by
  simp only [dsum]
  rw [lsum_ext (fun a => lsum_add (F a) (G a) L), lsum_add]
theorem dsum_smul {ι : Type} (c : Int) (F : ι → ι → Int) (L : List ι) : dsum (fun a b => c * F a b) L = c * dsum F L := by
  simp only [dsum]
  rw [lsum_ext (fun a => lsum_smul c (F a) L), lsum_smul]
theorem dsum_const {ι : Type} (c : Int) (L : List ι) : dsum (fun _ _ => c) L = c * (L.length * L.length) := by
  simp only [dsum, lsum_const]; grind
theorem dsum_mono {ι : Type} {F G : ι → ι → Int} {L : List ι} (h : ∀ a, a ∈ L → ∀ b, b ∈ L → F a b ≤ G a b) : dsum F L ≤ dsum G L :=
  lsum_mono fun a ha => lsum_mono fun b hb => h a ha b hb
theorem dsum_map {ι κ : Type} (φ : κ → ι) (F : ι → ι → Int) (L : List κ) : dsum F (L.map φ) = dsum (fun a b => F (φ a) (φ b)) L := by
  simp only [dsum, lsum_map]

theorem mul_self_nonneg (x : Int) : 0 ≤ x * x := by
  rcases Int.le_total 0 x with h | h
  · exact Int.mul_nonneg h h
  · exact Int.mul_nonneg_of_nonpos_of_nonpos h h
/-- a square -/
theorem dsum_sq {ι : Type} (e : Nat) (u : ι → Int) (L : List ι) : 0 ≤ dsum (fun a b => (e : Int) * (u a * u b)) L := by
  rw [dsum_smul]
  exact Int.mul_nonneg (Int.natCast_nonneg e) (by rw [dsum, lsum_mul]; exact mul_self_nonneg _)

/-! Repetition of a list -/
def rep {ι : Type} (L : List ι) : Nat → List ι
  | 0 => []
  | k + 1 => L ++ rep L k
theorem lsum_rep {ι : Type} (F : ι → Int) (L : List ι) : ∀ k : Nat, lsum F (rep L k) = k * lsum F L
  | 0 => by simp [rep, lsum]
  | k + 1 => by simp only [rep, lsum_append, lsum_rep F L k, Int.natCast_add]; grind
theorem length_rep {ι : Type} (L : List ι) : ∀ k : Nat, (rep L k).length = k * L.length
  | 0 => by simp [rep]
  | k + 1 => by simp only [rep, List.length_append, length_rep L k]; grind
theorem dsum_rep {ι : Type} (F : ι → ι → Int) (L : List ι) (k : Nat) : dsum F (rep L k) = (k * k : Int) * dsum F L := by
  simp only [dsum]
  rw [lsum_ext (fun a => lsum_rep (F a) L k), lsum_smul, lsum_rep]; grind
end BookCrossing
