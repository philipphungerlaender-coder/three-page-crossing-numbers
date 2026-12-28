import BookCrossing.Cyclic.LocCheck
/-!
Several cases for the lists of types with a root. For a set of types, given by a function of the distance from the root and of the page function, a list has at least `k + 1` elements in the set or at least `n - 1 - k` elements in the complement.
The certificate of every case may use the conditions of the case.
-/
namespace BookCrossing.Cyclic
open BookCrossing BookCrossing.Check

/-- 1 for the types of the set, 0 for all other types -/
def inA (q : Nat → Nat → Bool) (x y : Ty 8) : Int := bif q (dist x y) (code 8 (rel y)) then 1 else 0
/-- the list has at least `k` elements in the set -/
def Cnt (q : Nat → Nat → Bool) (x : Ty 8) (J : List (Ty 8)) (k : Nat) : Prop := (k : Int) ≤ lsum (inA q x) J
/-- the complement -/
def cpl (q : Nat → Nat → Bool) (d c : Nat) : Bool := !q d c
theorem inA_sum (q : Nat → Nat → Bool) (x : Ty 8) : ∀ J : List (Ty 8), lsum (inA q x) J + lsum (inA (cpl q) x) J = J.length
  | [] => rfl
  | y :: J => by
    have h := inA_sum q x J
    have h1 : inA q x y + inA (cpl q) x y = 1 := by unfold inA cpl; cases q (dist x y) (code 8 (rel y)) <;> rfl
    simp only [lsum, List.length_cons, Int.natCast_add, Int.cast_ofNat_Int]; omega
/-- the two cases -/
theorem cnt_split (q : Nat → Nat → Bool) (k k' : Nat) (x : Ty 8) (J : List (Ty 8)) {n : Nat} (hl : J.length + 1 = n) (hk : k + k' + 1 = n) : Cnt (cpl q) x J k' ∨ Cnt q x J (k + 1) := by
  have h := inA_sum q x J
  unfold Cnt
  omega
theorem inA_le (q : Nat → Nat → Bool) (x y : Ty 8) : inA q x y ≤ 1 := by unfold inA; cases q (dist x y) (code 8 (rel y)) <;> decide
/-- all elements belong to the set -/
theorem cnt_all {q : Nat → Nat → Bool} {x : Ty 8} {J : List (Ty 8)} (h : Cnt q x J J.length) {y : Ty 8} (hy : y ∈ J) : q (dist x y) (code 8 (rel y)) = true := by
  obtain ⟨A, p⟩ := perm_cons hy
  have h1 : lsum (inA q x) A ≤ lsum (fun _ => 1) A := lsum_mono fun z _ => inA_le q x z
  have h2 := p.length_eq
  unfold Cnt at h
  rw [lsum_perm _ p] at h
  rw [lsum_const] at h1
  simp only [lsum, List.length_cons] at h h2
  cases h3 : q (dist x y) (code 8 (rel y)) with
  | true => rfl
  | false => exfalso; have h4 : inA q x y = 0 := by unfold inA; rw [h3]; rfl
             omega
/-- the page functions of the lists `Ex` are excluded by the lists `Ex0` or by one of the conditions -/
def exA (Ex0 Ex : List (List Nat)) (S : List (Nat → Nat → Bool)) : Bool := (List.range 8).all fun d => (Ex.getD d []).all fun c => (Ex0.getD d []).any (fun c' => Nat.beq c' c) || S.any fun q => !q d c
theorem exA_sound {Ex0 Ex : List (List Nat)} {S : List (Nat → Nat → Bool)} (ht : exA Ex0 Ex S = true) {x : Ty 8} {J : List (Ty 8)} (h0 : ∀ y, y ∈ J → code 8 (rel y) ∉ Ex0.getD (dist x y) []) (hS : ∀ q, q ∈ S → Cnt q x J J.length) (y : Ty 8) (hy : y ∈ J) :
    code 8 (rel y) ∉ Ex.getD (dist x y) [] := fun h => by
  have h1 := List.all_eq_true.mp (List.all_eq_true.mp ht (dist x y) (List.mem_range.mpr (dist_lt x y))) _ h
  rw [Bool.or_eq_true, List.any_eq_true, List.any_eq_true] at h1
  rcases h1 with ⟨c, h2, h3⟩ | ⟨q, h2, h3⟩
  · rw [Nat.eq_of_beq_eq_true h3] at h2; exact h0 y hy h2
  · rw [cnt_all (hS q h2) hy] at h3; exact absurd h3 (by decide)
theorem zip_mem {α β : Type} {a : α} : ∀ {A : List α} {B : List β}, B.length = A.length → a ∈ A → ∃ b, (a, b) ∈ A.zip B
  | [], _, _, h => absurd h (by simp)
  | _ :: _, [], h, _ => absurd h (by simp)
  | a' :: A, b :: B, h, h1 => by
    rcases List.mem_cons.mp h1 with h1 | h1
    · subst h1; exact ⟨b, by simp⟩
    · obtain ⟨c, h2⟩ := zip_mem (A := A) (B := B) (by simpa using h) h1
      exact ⟨c, by rw [List.zip_cons_cons]; exact List.mem_cons_of_mem _ h2⟩
/-- the packed values of the conditions are at least 1 on the sets -/
noncomputable def LocC.brT (L : LocC) (Q : List (Nat → Nat → Bool)) (E : Nat → List Nat) (O : Nat → Nat) : Bool :=
  allL (fun s : LPr × (Nat → Nat → Bool) => allB (fun d => allX (fun i c => bif s.2 d c then Nat.ble 1 (dgt L.t s.1.A i) else true) (E d) (O d)) 8) (L.P.zip Q)
theorem brT_sound {L : LocC} {Q : List (Nat → Nat → Bool)} {E : Nat → List Nat} {O : Nat → Nat} (h : L.brT Q E O = true) {x y : Ty 8} (hd : dist x y < 8) {k : Nat} (hk : (E (dist x y))[k]? = some (code 8 (rel y))) {s : LPr × (Nat → Nat → Bool)} (hs : s ∈ L.P.zip Q) :
    inA s.2 x y ≤ (dgt L.t s.1.A (O (dist x y) + k) : Int) := by
  have h1 := allX_sound (allB_sound (allL_sound h s hs) _ hd) k _ hk
  unfold inA
  cases h2 : s.2 (dist x y) (code 8 (rel y)) with
  | false => exact Int.natCast_nonneg _
  | true =>
    rw [h2] at h1
    have h1 := Nat.le_of_ble_eq_true h1
    simp only [Bool.cond_true]; omega
/-- all types with the distance `d0` -/
def sD (d0 d _c : Nat) : Bool := Nat.beq d d0
/-- all types with the distance `d0` whose page functions belong to a list -/
def sL (d0 : Nat) (A : List Nat) (d c : Nat) : Bool := and (Nat.beq d d0) (A.any fun c' => Nat.beq c' c)
/-- types whose page functions belong to a list for their distance -/
def sA (A : List (List Nat)) (d c : Nat) : Bool := (A.getD d []).any fun c' => Nat.beq c' c
/-- the conditions for all products -/
def CntP (x : Ty 8) (J : List (Ty 8)) : List LPr → List (Nat → Nat → Bool) → Prop
  | p :: P, q :: Q => Cnt q x J p.k ∧ CntP x J P Q
  | _, _ => True
theorem cntP_zip {x : Ty 8} {J : List (Ty 8)} : ∀ {P : List LPr} {Q : List (Nat → Nat → Bool)}, CntP x J P Q → ∀ s, s ∈ P.zip Q → Cnt s.2 x J s.1.k
  | [], _, _, s, h => absurd h (by simp)
  | _ :: _, [], _, s, h => absurd h (by simp)
  | p :: P, q :: Q, h, s, hs => by
    rw [List.zip_cons_cons] at hs
    rcases List.mem_cons.mp hs with h1 | h1
    · subst h1; exact h.1
    · exact cntP_zip h.2 s h1
/-- all elements belong to all sets of the list -/
def CntS (x : Ty 8) (J : List (Ty 8)) : List (Nat → Nat → Bool) → Prop
  | [] => True
  | q :: S => Cnt q x J J.length ∧ CntS x J S
theorem cntS_mem {x : Ty 8} {J : List (Ty 8)} : ∀ {S : List (Nat → Nat → Bool)}, CntS x J S → ∀ q, q ∈ S → Cnt q x J J.length
  | [], _, q, h => absurd h (by simp)
  | p :: S, h, q, hq => by
    rcases List.mem_cons.mp hq with h1 | h1
    · subst h1; exact h.1
    · exact cntS_mem h.2 q h1
theorem cnt_len {q : Nat → Nat → Bool} {x : Ty 8} {J : List (Ty 8)} {n k : Nat} (hl : J.length + 1 = n) (hk : k + 1 = n) (h : Cnt q x J k) : Cnt q x J J.length := by
  have e : k = J.length := by omega
  rw [← e]; exact h
end BookCrossing.Cyclic
