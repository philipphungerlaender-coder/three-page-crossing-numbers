import BookCrossing.Cyclic.DenseRow
/-!
Bounds for lists of a fixed length whose types belong to a given set. A certificate (`DC`) gives slacks for all pairs of types of the set.
In a list with few crossings there is a type (the root) whose slacks with all other types have a small sum. For every possible root there are two cases:
either all slacks of the root are too large, or all other types belong to a short list, and then a certificate for this list (`LocC`) is used.
-/
namespace BookCrossing.Cyclic
open BookCrossing BookCrossing.Check
open BookCrossing.Num (sumN sumN_congr)

namespace DC
variable (C : DC)
/-! ### Slacks -/
/-- the constant part of the form -/
def k0 : Nat := Nat.mul 6 (Nat.mul C.idx.length (Nat.mul C.off C.off))
/-- numbers that are used for all roots -/
structure Tb where
  T : List Nat
  R : List Nat
  L : List (List Nat)
  ns : Nat
  q : Nat
  q9 : Nat
  one : Nat
  top : Nat
noncomputable def tb : Tb := ⟨C.fam, C.fam.map C.rev, C.crL, C.nsK, C.q, C.q9, C.one, C.top⟩
/-- The number whose digits are the slacks of the inequality `s` plus `2 ^ c`. `S` contains the sums of products, `cr` the crossings, and `no`, `qo` are the digits of `ns` and `q` for the root. -/
noncomputable def yz (B : Tb) (s : Nat × Nat × Nat) (S cr no qo : Nat) : Nat :=
  Nat.sub (sumR (fun p : Nat × Nat => Nat.mul p.1 p.2) [(Nat.mul s.1 C.M, cr), (Nat.mul s.1 C.off, B.ns), (Nat.add (Nat.pow 2 C.c) (Nat.mul s.1 (Nat.mul C.off no)), B.one)])
    (sumR (fun p : Nat × Nat => Nat.mul p.1 p.2) [(s.1, S), (Nat.mul s.2.1 C.u, B.q9), (Nat.add (Nat.mul s.1 (Nat.add C.k0 s.2.2)) (Nat.mul (Nat.mul s.2.1 C.u) qo), B.one)])
/-- slack for two elements; `τ` is the value of the cluster term -/
def sl (s : Nat × Nat × Nat) (d o j : Nat) (τ : Int) : Int :=
  (s.1 : Int) * (C.M * (crel 8 d (uncode (C.cdA o)) (uncode (C.cdA j)) : Int)) - ((s.1 : Int) * (s.2.2 + (C.P0 d o j + C.mu * τ)) + s.2.1 * (C.u * (dgt C.t C.q (16 * o) : Int) + C.u * (dgt C.t C.q (16 * j) : Int)))
/-- bounds for the digits -/
structure CapS (s : Nat × Nat × Nat) : Prop where
  b1 : s.1 * C.M * 64 + (s.1 * C.off * (2 * (6 * (C.idx.length * (1 * 2 ^ C.v)))) + s.1 * (C.off * (6 * (C.idx.length * 2 ^ C.v)))) < 2 ^ C.c
  b2 : s.1 * (2 * (6 * (C.idx.length * (2 ^ C.v * 2 ^ C.v)))) + (s.2.1 * C.u * 2 ^ C.w + (s.1 * (C.k0 + s.2.2) + s.2.1 * C.u * 2 ^ C.w)) ≤ 2 ^ C.c
  b3 : s.1 * C.mu < 2 ^ C.c
instance (s : Nat × Nat × Nat) : Decidable (C.CapS s) := decidable_of_iff (_ ∧ _ ∧ _) ⟨fun h => ⟨h.1, h.2.1, h.2.2⟩, fun h => ⟨h.b1, h.b2, h.b3⟩⟩
/-- the number that belongs to the inequality `s` and the element `o` -/
noncomputable def yn (s : Nat × Nat × Nat) (o : Nat) : Nat := C.yz C.tb s (C.rowK o) (crN (C.cdA o) C.crL 0) (dgt C.t C.nsK (16 * o)) (dgt C.t C.q (16 * o))
variable {C}
theorem yz_dgt (h : C.Facts) (hc : C.Cap) {s : Nat × Nat × Nat} (hs : C.CapS s) {d o j : Nat} (hd : d < 9) (ho : o < C.N) (hj : j < C.N) :
    dgt C.t (C.yn s o) (16 * j + d) = 0 ∨ (dgt C.t (C.yn s o) (16 * j + d) : Int) = 2 ^ C.c + C.sl s d o j 0 := by
  have h0 : 0 < C.N := by omega
  have ht : 2 ^ C.t = 2 ^ C.c * 2 := Nat.pow_succ ..
  obtain ⟨n1, n1'⟩ := dgt_nsK h hc h0
  obtain ⟨n2, n2'⟩ := dgt_rowK h hc ho
  have l1 : C.ls path o ≤ 6 * (C.idx.length * 2 ^ C.v) := ls_le h path ho
  have en : dgt C.t C.nsK (16 * o) = C.ls path o := n1' o ho 0 (by decide)
  have hq := Nat.mul_le_mul_left (s.2.1 * C.u) (Nat.le_of_lt (h.qs o ho).1)
  have hb1 := hs.b1
  have hb2 := hs.b2
  let H := sumG (fun p : Nat × Nat => p.1 * p.2) [(s.1 * C.M, crN (C.cdA o) C.crL 0), (s.1 * C.off, C.nsK), (2 ^ C.c + s.1 * (C.off * C.ls path o), C.one)]
  let G := sumG (fun p : Nat × Nat => p.1 * p.2) [(s.1, C.rowK o), (s.2.1 * C.u, C.q9), (s.1 * (C.k0 + s.2.2) + s.2.1 * C.u * dgt C.t C.q (16 * o), C.one)]
  have eX : C.yn s o = H - G := by
    unfold yn yz; rw [en, sumR_eq, sumR_eq]; rfl
  have aH : ∀ J, J < 16 * C.N → sumG (fun p : Nat × Nat => p.1 * dgt C.t p.2 J) [(s.1 * C.M, crN (C.cdA o) C.crL 0), (s.1 * C.off, C.nsK), (2 ^ C.c + s.1 * (C.off * C.ls path o), C.one)]
      = s.1 * C.M * dgt C.t (crN (C.cdA o) C.crL 0) J + (s.1 * C.off * dgt C.t C.nsK J + (2 ^ C.c + s.1 * (C.off * C.ls path o))) := fun J hJ => by
    simp only [sumG]; rw [one_dgt hJ, Nat.mul_one, Nat.add_zero]
  have aG : ∀ J, J < 16 * C.N → sumG (fun p : Nat × Nat => p.1 * dgt C.t p.2 J) [(s.1, C.rowK o), (s.2.1 * C.u, C.q9), (s.1 * (C.k0 + s.2.2) + s.2.1 * C.u * dgt C.t C.q (16 * o), C.one)]
      = s.1 * dgt C.t (C.rowK o) J + (s.2.1 * C.u * dgt C.t C.q9 J + (s.1 * (C.k0 + s.2.2) + s.2.1 * C.u * dgt C.t C.q (16 * o))) := fun J hJ => by
    simp only [sumG]; rw [one_dgt hJ, Nat.mul_one, Nat.add_zero]
  have lH : ∀ J, J < 16 * C.N - 7 → s.1 * C.M * dgt C.t (crN (C.cdA o) C.crL 0) J + (s.1 * C.off * dgt C.t C.nsK J + (2 ^ C.c + s.1 * (C.off * C.ls path o))) < 2 ^ C.t := fun J hJ => by
    have a0 : dgt C.t (crN (C.cdA o) C.crL 0) J ≤ 64 := by
      have := dgt_crN h hc (C.cdA o) (j := J / 16) (k := J % 16) (by omega) (Nat.mod_lt _ (by decide))
      rw [Nat.div_add_mod J 16] at this; rw [this]
      split
      · exact crel_le 8 _ _ _
      · exact Nat.zero_le _
    have a1 := Nat.mul_le_mul_left (s.1 * C.M) a0
    have a2 := Nat.mul_le_mul_left (s.1 * C.off) (n1 J hJ)
    have a3 := Nat.mul_le_mul_left s.1 (Nat.mul_le_mul_left C.off l1)
    omega
  have lG : ∀ J, J < 16 * C.N - 7 → s.1 * dgt C.t (C.rowK o) J + (s.2.1 * C.u * dgt C.t C.q9 J + (s.1 * (C.k0 + s.2.2) + s.2.1 * C.u * dgt C.t C.q (16 * o))) ≤ 2 ^ C.c := fun J hJ => by
    have a0 : dgt C.t C.q9 J ≤ 2 ^ C.w := by
      have := dgt_q9 h hc (j := J / 16) (k := J % 16) (by omega) (Nat.mod_lt _ (by decide))
      rw [Nat.div_add_mod J 16] at this; rw [this]
      split
      · exact Nat.le_of_lt (h.qs _ (by omega)).1
      · exact Nat.zero_le _
    have a2 := Nat.mul_le_mul_left s.1 (n2 J hJ)
    have a3 := Nat.mul_le_mul_left (s.2.1 * C.u) a0
    omega
  have pc : 0 < 2 ^ C.c := Nat.pow_pos (by decide)
  have dH : ∀ J, J < 16 * C.N - 7 → dgt C.t H J = _ := fun J hJ => (dgt_sum C.t (16 * C.N - 7) (fun p : Nat × Nat => p.1) (fun p => p.2) _ (fun J hJ => by rw [aH J (by omega)]; exact lH J hJ) J hJ).trans (aH J (by omega))
  have dG : ∀ J, J < 16 * C.N - 7 → dgt C.t G J = _ := fun J hJ => (dgt_sum C.t (16 * C.N - 7) (fun p : Nat × Nat => p.1) (fun p => p.2) _ (fun J hJ => by rw [aG J (by omega)]; have := lG J hJ; omega) J hJ).trans (aG J (by omega))
  have hJ : 16 * j + d < 16 * C.N - 7 := by omega
  rw [eX]
  rcases Nat.lt_or_ge H G with hl | hl
  · left; rw [Nat.sub_eq_zero_of_le (Nat.le_of_lt hl)]; exact dgt_zero _ _
  · right
    have h1 := dgt_sub (t := C.t) (N := 16 * C.N - 7) (Nat.sub_add_cancel hl) (fun J hJ => by rw [dH J hJ, dG J hJ]; have := lG J hJ; omega) _ hJ
    rw [dH _ hJ, dG _ hJ, dgt_crN h hc _ hj (by omega), ite_eq_left hd, n1' j hj d hd, n2' j hj d hd, dgt_q9 h hc hj (by omega), ite_eq_left hd] at h1
    have h2 := congrArg (Nat.cast (R := Int)) h1
    simp only [Int.natCast_add, Int.natCast_mul, Int.natCast_pow, Int.cast_ofNat_Int] at h2
    have h3 := P0_parts (C := C) d o j
    have e0 : ((6 * (C.idx.length * (C.off * C.off)) : Nat) : Int) = (C.k0 : Int) := rfl
    rw [e0] at h3
    unfold sl
    generalize (dgt C.t (H - G) (16 * j + d) : Int) = X at *
    generalize (C.rz d path o j : Int) = p1 at *
    generalize (C.ls path o : Int) = k1' at *
    generalize (C.ls path j : Int) = k2' at *
    generalize C.P0 d o j = p at *
    generalize (crel 8 d (uncode (C.cdA o)) (uncode (C.cdA j)) : Int) = cr at *
    generalize (dgt C.t C.q (16 * o) : Int) = qo at *
    generalize (dgt C.t C.q (16 * j) : Int) = qj at *
    generalize (2 : Int) ^ C.c = z at *
    generalize (C.k0 : Int) = kk at *
    have h4 : (s.1 : Int) * (p + C.off * (k1' + k2')) = s.1 * (p1 + kk) := by rw [h3]
    simp only [Int.mul_add, Int.mul_zero, Int.add_zero] at h2 h4 ⊢
    have e1 : (s.1 : Int) * C.M * cr = s.1 * (C.M * cr) := Int.mul_assoc _ _ _
    have e2 : (s.2.1 : Int) * C.u * qj = s.2.1 * (C.u * qj) := Int.mul_assoc _ _ _
    have e3 : (s.2.1 : Int) * C.u * qo = s.2.1 * (C.u * qo) := Int.mul_assoc _ _ _
    have e4 : (s.1 : Int) * C.off * k2' = s.1 * (C.off * k2') := Int.mul_assoc _ _ _
    rw [e1, e2, e3, e4] at h2
    omega

/-! ### Marks -/
variable (C)
def mark (X J : Nat) : Bool := Nat.testBit X (Nat.add (Nat.mul C.t J) C.c)
/-- number with marks at the digits of a list -/
noncomputable def mks (L : List Nat) : Nat := List.rec (motive := fun _ => Nat) 0 (fun J _ ih => Nat.lor (Nat.pow 2 (Nat.add (Nat.mul C.t J) C.c)) ih) L
/-- digit of the element with the page function `e` for the distance `d` -/
def pos (d e : Nat) : Nat := Nat.add (Nat.mul 16 (C.ix e)) d
/-- marks at the page functions of the list `E d`, for all distances `d` -/
noncomputable def mkL (E : Nat → List Nat) : Nat := Nat.rec (motive := fun _ => Nat) 0 (fun d ih => Nat.lor ih (C.mks ((E (Nat.mod d 8)).map (C.pos d)))) 9
/-- all digits are marked -/
noncomputable def okB (tp y : Nat) : Bool := Nat.beq (Nat.land y tp) tp
variable {C}
theorem mark_zero (J : Nat) : C.mark 0 J = false := Nat.zero_testBit _
theorem mark_lor (X Y J : Nat) : C.mark (Nat.lor X Y) J = (C.mark X J || C.mark Y J) := Nat.testBit_or X Y _
theorem mks_sound {J : Nat} : ∀ {L : List Nat}, C.mark (C.mks L) J = true → J ∈ L
  | [], h => by
    have h' : C.mark 0 J = true := h
    rw [mark_zero] at h'; exact absurd h' (by decide)
  | a :: L, h => by
    have h' : C.mark (Nat.lor (2 ^ (C.t * a + C.c)) (C.mks L)) J = true := h
    rw [mark_lor, Bool.or_eq_true] at h'
    rcases h' with h1 | h1
    · have h2 : Nat.testBit (2 ^ (C.t * a + C.c)) (C.t * J + C.c) = true := h1
      rw [Nat.testBit_two_pow, decide_eq_true_iff] at h2
      have h3 : a = J := Nat.eq_of_mul_eq_mul_left t_pos (Nat.add_right_cancel h2)
      rw [h3]; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (mks_sound h1)
theorem mkL_sound {E : Nat → List Nat} {j d : Nat} (hd : d < 9) (h : C.mark (C.mkL E) (16 * j + d) = true) : ∃ e, e ∈ E (d % 8) ∧ C.ix e = j := by
  have key : ∀ n, n ≤ 9 → C.mark (Nat.rec (motive := fun _ => Nat) 0 (fun d ih => Nat.lor ih (C.mks ((E (Nat.mod d 8)).map (C.pos d)))) n) (16 * j + d) = true → ∃ e, e ∈ E (d % 8) ∧ C.ix e = j := by
    intro n
    induction n with
    | zero => intro _ h; have h : C.mark 0 (16 * j + d) = true := h; rw [mark_zero] at h; exact absurd h (by decide)
    | succ n ih =>
      intro hn h
      have h : C.mark (Nat.lor _ (C.mks ((E (n % 8)).map (C.pos n)))) (16 * j + d) = true := h
      rw [mark_lor, Bool.or_eq_true] at h
      rcases h with h | h
      · exact ih (by omega) h
      · obtain ⟨e, h1, h2⟩ := List.mem_map.mp (mks_sound h)
        have h2 : 16 * C.ix e + n = 16 * j + d := h2
        have h3 : n = d := by omega
        have h4 : C.ix e = j := by omega
        rw [h3] at h1; exact ⟨e, h1, h4⟩
  exact key 9 (Nat.le_refl _) h
theorem mark_dgt (X J : Nat) : C.mark X J = Nat.testBit (dgt C.t X J) C.c := testBit_dgt C.t X J C.c (Nat.lt_succ_self _)
theorem okB_sound (hc : C.Cap) {y : Nat} (h : okB C.top y = true) {j d : Nat} (hj : j < C.N) (hd : d < 9) : C.mark y (16 * j + d) = true := by
  have h1 : y &&& C.top = C.top := Nat.eq_of_beq_eq_true h
  have pc : 2 ^ C.c < 2 ^ C.t := Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _)
  have hJ : 16 * j + d < 16 * C.N := by omega
  have k1 : ∀ J, J < 16 * C.N → dgt C.t C.o9 J ≤ 1 := fun J hJ => by
    have := dgt_o9 hc (j := J / 16) (k := J % 16) (by omega) (Nat.mod_lt _ (by decide))
    rw [Nat.div_add_mod J 16] at this; rw [this]; split <;> omega
  have h2 : C.mark C.top (16 * j + d) = true := by
    have h3 := dgt_sum C.t (16 * C.N) (fun _ : Unit => 2 ^ C.c) (fun _ => C.o9) [()] (fun J hJ => by
      simp only [sumG]; have := Nat.mul_le_mul_left (2 ^ C.c) (k1 J hJ); omega) _ hJ
    simp only [sumG] at h3
    rw [dgt_o9 hc hj (by omega), ite_eq_left hd] at h3
    have h4 : dgt C.t C.top (16 * j + d) = 2 ^ C.c := by
      have e : C.top = 2 ^ C.c * C.o9 + 0 := rfl
      rw [e, h3]; omega
    rw [mark_dgt, h4]; exact Nat.testBit_two_pow_self
  have h3 : (C.mark y (16 * j + d) && C.mark C.top (16 * j + d)) = C.mark C.top (16 * j + d) := by
    have := congrArg (fun Y => Nat.testBit Y (C.t * (16 * j + d) + C.c)) h1
    simp only [Nat.testBit_and] at this; exact this
  rw [h2, Bool.and_true] at h3; exact h3

/-! ### Tests -/
variable (C)
/-- the page functions in the cluster of `e` with their distances -/
def prs (e : Nat) : List (Nat × Nat) :=
  match get C.opt e with
  | none => []
  | some a => (List.range 9).flatMap fun d => (C.opt.filter fun b => and (Nat.beq a.k b.k) (Nat.beq (Nat.mod (Nat.add a.g d) 8) b.g)).map fun b => (d, b.c)
/-- the slack with the page function `e'` is at least `v` -/
noncomputable def t1 (s : Nat × Nat × Nat) (y e v d e' : Nat) : Bool :=
  Nat.ble (Nat.add (Nat.add (Nat.pow 2 C.c) v) (Nat.mul (Nat.mul s.1 C.mu) (sgn C.opt 8 (Nat.mod d 8) e e'))) (Nat.add (dgt C.t y (C.pos d e')) (Nat.mul s.1 C.mu))
/-- all elements that are not marked in `X` satisfy the inequality with the row `y` -/
noncomputable def tS (tp : Nat) (s : Nat × Nat × Nat) (X y e : Nat) : Bool :=
  and (okB tp (Nat.lor y (Nat.lor X (C.mks ((C.prs e).map fun p => C.pos p.1 p.2))))) (allL (fun p : Nat × Nat => or (C.mark X (C.pos p.1 p.2)) (C.t1 s y e 0 p.1 p.2)) (C.prs e))
/-- the page functions of the clusters belong to the set -/
def optIn : Bool := C.opt.all fun b => Nat.beq (C.cdA (C.ix b.c)) b.c
variable {C}
theorem prs_mem {e : Nat} {p : Nat × Nat} (h : p ∈ C.prs e) : p.1 < 9 ∧ ∃ b, b ∈ C.opt ∧ b.c = p.2 := by
  unfold prs at h
  split at h
  · exact absurd h (by simp)
  · obtain ⟨d, h1, h2⟩ := List.mem_flatMap.mp h
    obtain ⟨b, h3, rfl⟩ := List.mem_map.mp h2
    exact ⟨List.mem_range.mp h1, b, (List.mem_filter.mp h3).1, rfl⟩
/-- all other page functions are not in the cluster -/
theorem sgn_prs {e e' d : Nat} (hd : d < 9) (h : (d, e') ∉ C.prs e) : sgn C.opt 8 (d % 8) e e' = 1 := by
  unfold prs at h
  unfold sgn
  cases h1 : get C.opt e with
  | none => rfl
  | some a =>
    cases h2 : get C.opt e' with
    | none => rfl
    | some b =>
      rw [h1] at h
      obtain ⟨h3, h4⟩ := get_some h2
      show sg2 8 (d % 8) a b = 1
      unfold sg2
      cases h5 : (and (Nat.beq a.k b.k) (Nat.beq (Nat.mod (Nat.add a.g (d % 8)) 8) b.g)) with
      | false => rfl
      | true =>
        exfalso; apply h
        refine List.mem_flatMap.mpr ⟨d, List.mem_range.mpr hd, List.mem_map.mpr ⟨b, List.mem_filter.mpr ⟨h3, ?_⟩, by rw [h4]⟩⟩
        have e1 : Nat.mod (Nat.add a.g (d % 8)) 8 = Nat.mod (Nat.add a.g d) 8 := by show (a.g + d % 8) % 8 = (a.g + d) % 8; omega
        rw [← e1]; exact h5
theorem t1_sound (h : C.Facts) (hc : C.Cap) {s : Nat × Nat × Nat} (hs : C.CapS s) {d o e' v : Nat} (hd : d < 9) (ho : o < C.N) (he : C.In e') (h1 : C.t1 s (C.yn s o) (C.cdA o) v d e' = true) :
    (v : Int) ≤ C.sl s d o (C.ix e') ((sgn C.opt 8 (d % 8) (C.cdA o) e' : Int) - 1) := by
  have h2 : 2 ^ C.c + v + s.1 * C.mu * sgn C.opt 8 (d % 8) (C.cdA o) e' ≤ dgt C.t (C.yn s o) (16 * C.ix e' + d) + s.1 * C.mu := Nat.le_of_ble_eq_true h1
  have h3 := hs.b3
  rcases yz_dgt h hc hs hd ho he.1 with h4 | h4
  · rw [h4] at h2; omega
  · have h5 := Int.ofNat_le.mpr h2
    simp only [Int.natCast_add, Int.natCast_mul, Int.natCast_pow, Int.cast_ofNat_Int] at h5
    rw [h4] at h5
    unfold sl at h5 ⊢
    generalize (sgn C.opt 8 (d % 8) (C.cdA o) e' : Int) = z at *
    simp only [Int.mul_add, Int.mul_sub, Int.mul_zero, Int.mul_one, Int.add_zero] at h5 ⊢
    have e1 : (s.1 : Int) * C.mu * z = s.1 * (C.mu * z) := Int.mul_assoc _ _ _
    rw [e1] at h5
    omega
theorem mark_sl (h : C.Facts) (hc : C.Cap) {s : Nat × Nat × Nat} (hs : C.CapS s) {d o j : Nat} (hd : d < 9) (ho : o < C.N) (hj : j < C.N) (h1 : C.mark (C.yn s o) (16 * j + d) = true) : 0 ≤ C.sl s d o j 0 := by
  rw [mark_dgt] at h1
  have h2 := Nat.ge_two_pow_of_testBit h1
  have pc : 0 < 2 ^ C.c := Nat.pow_pos (by decide)
  rcases yz_dgt h hc hs hd ho hj with h4 | h4
  · omega
  · have h5 := Int.ofNat_le.mpr h2
    simp only [Int.natCast_pow, Int.cast_ofNat_Int] at h5
    omega
theorem tS_sound (h : C.Facts) (hc : C.Cap) (hO : C.optIn = true) {s : Nat × Nat × Nat} (hs : C.CapS s) {X d o e' : Nat} (hd : d < 9) (ho : o < C.N) (he : C.In e') (h1 : C.tS C.top s X (C.yn s o) (C.cdA o) = true) :
    C.mark X (16 * C.ix e' + d) = true ∨ 0 ≤ C.sl s d o (C.ix e') ((sgn C.opt 8 (d % 8) (C.cdA o) e' : Int) - 1) := by
  unfold tS at h1
  rw [Bool.and_eq_true] at h1
  by_cases hp : (d, e') ∈ C.prs (C.cdA o)
  · have h6 := allL_sound h1.2 _ hp
    rw [Bool.or_eq_true] at h6
    rcases h6 with h6 | h6
    · exact .inl h6
    · right; have := t1_sound h hc hs hd ho he h6; simpa using this
  · have h2 := okB_sound hc h1.1 he.1 hd
    rw [mark_lor, mark_lor, Bool.or_eq_true, Bool.or_eq_true] at h2
    rcases h2 with h2 | h2 | h2
    · right; rw [sgn_prs hd hp]; exact mark_sl h hc hs hd ho he.1 h2
    · exact .inl h2
    · exfalso
      obtain ⟨p, h4, h5⟩ := List.mem_map.mp (mks_sound h2)
      obtain ⟨h7, b, h8, h9⟩ := prs_mem h4
      have h5 : 16 * C.ix p.2 + p.1 = 16 * C.ix e' + d := h5
      have h10 : p.1 = d := by omega
      have h11 : C.ix p.2 = C.ix e' := by omega
      have h6 := Nat.eq_of_beq_eq_true (List.all_eq_true.mp hO b h8)
      rw [h9, h11, he.2] at h6
      apply hp; rw [← h10, h6]; exact h4

/-! ### Slacks for types -/
variable (C)
def Om (x y : Ty 8) : Int := wcl (6 * 8) (cno C.opt) (par C.opt) x y
def qq (x : Ty 8) : Int := C.u * (dgt C.t C.q (16 * C.ix (code 8 (rel x))) : Int)
def Sl (s : Nat × Nat × Nat) (x y : Ty 8) : Int := (s.1 : Int) * (C.M * (Ty.co x y : Int)) - ((s.1 : Int) * (s.2.2 + (C.P x y + C.mu * C.Om x y)) + s.2.1 * (C.qq x + C.qq y))
variable {C}
theorem Sl_symm (s : Nat × Nat × Nat) (x y : Ty 8) : C.Sl s x y = C.Sl s y x := by
  unfold Sl Om; rw [Ty.co_symm, P_symm, wcl_symm, Int.add_comm (C.qq x)]
theorem Sl_lam (a e l l' : Nat) (x y : Ty 8) : C.Sl (a, e, l) x y = C.Sl (a, e, l') x y + a * ((l' : Int) - l) := by
  unfold Sl
  simp only [Int.mul_add, Int.mul_sub]; omega
theorem Sl_sl (hG : Geo 8) (h : C.Facts) (s : Nat × Nat × Nat) (x y : Ty 8) (hx : C.In (code 8 (rel x))) (hy : C.In (code 8 (rel y))) :
    ∃ d, d < 9 ∧ d % 8 = dist x y ∧ C.Sl s x y = C.sl s d (C.ix (code 8 (rel x))) (C.ix (code 8 (rel y))) ((sgn C.opt 8 (d % 8) (code 8 (rel x)) (code 8 (rel y)) : Int) - 1) := by
  obtain ⟨d, h1, h2, h3⟩ := co_crel hG x y
  refine ⟨d, by omega, h2, ?_⟩
  unfold Sl sl Om qq
  rw [wcl_sgn h.opt, h3, P_eq, hx.2, hy.2, crel_congr d (uncode_code (rel_lt x)) (uncode_code (rel_lt y)), h2]
  have e : lsum (fun w => C.e0 (dist x y) (C.nu w x) (C.nu w y)) pws = C.P0 d (C.ix (code 8 (rel x))) (C.ix (code 8 (rel y))) := by
    unfold P0; apply lsum_ext; intro w
    unfold nu; rw [(ix_pm h w x hx).2, (ix_pm h w y hy).2, ← h2, e0_mod]
  rw [e]
end DC
end BookCrossing.Cyclic
