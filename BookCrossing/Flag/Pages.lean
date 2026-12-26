import BookCrossing.Flag.Bound
/-! The sum over all orders does not depend on the names of the pages. -/
namespace BookCrossing.Flag
open BookCrossing BookCrossing.Num

/-- `P` holds for all lists of length `n` with entries below 3 -/
def allL : Nat → (List Nat → Bool) → Bool
  | 0, P => P []
  | n + 1, P => three.all fun a => allL n fun L => P (a :: L)
theorem allL_spec : ∀ (n : Nat) (P : List Nat → Bool), allL n P = true → ∀ L : List Nat, L.length = n → (∀ a, a ∈ L → a < 3) → P L = true
  | 0, P, h, L, hl, _ => by
    have : L = [] := List.length_eq_zero_iff.1 hl
    rw [this]; exact h
  | n + 1, P, h, [], hl, _ => by simp at hl
  | n + 1, P, h, a :: L, hl, hL => by
    have h1 := List.all_eq_true.1 h a (mem_threeL (hL a (List.mem_cons_self)))
    exact allL_spec n (fun L => P (a :: L)) h1 L (by simpa using hl) fun b hb => hL b (List.mem_cons_of_mem _ hb)

def eqOn (p p' : Nat → Nat) : Bool := three.all fun a => Nat.beq (p a) (p' a)
theorem eqOn_spec {p p' : Nat → Nat} (h : eqOn p p' = true) {a : Nat} (ha : a < 3) : p a = p' a := Nat.eq_of_beq_eq_true (List.all_eq_true.1 h a (mem_threeL ha))
/-- effect of a renaming `r` on the names of the pages, for roots with the pages `c, L` -/
def nameOk (r : Nat → Nat) (c : Nat) (L : List Nat) : Bool :=
  (eqp (r c) (L.map r) == eqp c L) && ((L.all fun a => Nat.beq (ren 1 (r c) (L.map r) (r a)) (ren 1 c L a)) &&
    ((eqOn (fun a => ren 1 (r c) (L.map r) (r a)) (ren 1 c L) && (!(eqp c L) || eqOn (fun a => ren 2 (r c) [] (r a)) (ren 2 c [])))
      || (eqp c L && (eqOn (fun a => ren 1 (r c) (L.map r) (r a)) (ren 2 c []) && eqOn (fun a => ren 2 (r c) [] (r a)) (ren 1 c L)))))
def nameL (P : (Nat → Nat) → Nat → List Nat → Bool) : List Nat → Bool
  | p :: q :: c :: L => Nat.beq p q || P (rn p q) c L
  | _ => true
theorem names1 : allL (1 + 3) (nameL nameOk) = true := by decide +kernel
theorem names3 : allL (3 + 3) (nameL nameOk) = true := by decide +kernel
theorem names5 : allL (5 + 3) (nameL nameOk) = true := by decide +kernel
theorem names {p q : Nat} (hp : p < 3) (hq : q < 3) (hpq : p ≠ q) {c : Nat} {L : List Nat} (hc : c < 3) (hL : ∀ a, a ∈ L → a < 3) {n : Nat} (hn : L.length = n) (h : allL (n + 3) (nameL nameOk) = true) :
    nameOk (rn p q) c L = true := by
  have h1 := allL_spec (n + 3) (nameL nameOk) h (p :: q :: c :: L) (by simp [hn]) (by
    intro a ha
    simp only [List.mem_cons] at ha
    rcases ha with rfl | rfl | rfl | ha
    · exact hp
    · exact hq
    · exact hc
    · exact hL a ha)
  have h2 : (Nat.beq p q || nameOk (rn p q) c L) = true := h1
  have h3 : Nat.beq p q = false := by
    cases e : Nat.beq p q
    · rfl
    · exact absurd (Nat.eq_of_beq_eq_true e) hpq
  rwa [h3, Bool.false_or] at h2

theorem sq3_ren (T : List (List Nat)) {p p' r : Nat → Nat} (h : ∀ a, a < 3 → p (r a) = p' a) (g g' : Nat) {a b c a' b' c' : Nat} (ha : a < 3) (hb : b < 3) (hc : c < 3) (ha' : a' < 3) (hb' : b' < 3) (hc' : c' < 3) :
    sq3 T p g (r a) (r b) (r c) g' (r a') (r b') (r c') = sq3 T p' g a b c g' a' b' c' := by
  unfold sq3 v3
  rw [h a ha, h b hb, h c hc, h a' ha', h b' hb', h c' hc']
theorem sq4_ren (T : List (List Nat)) {p p' r : Nat → Nat} (h : ∀ a, a < 3 → p (r a) = p' a) (g g' : Nat) {a b c d a' b' c' d' : Nat} (ha : a < 3) (hb : b < 3) (hc : c < 3) (hd : d < 3) (ha' : a' < 3) (hb' : b' < 3)
    (hc' : c' < 3) (hd' : d' < 3) : sq4 T p g (r a) (r b) (r c) (r d) g' (r a') (r b') (r c') (r d') = sq4 T p' g a b c d g' a' b' c' d' := by
  unfold sq4 v4
  rw [h a ha, h b hb, h c hc, h d hd, h a' ha', h b' hb', h c' hc', h d' hd']
/-- the two sums with the two possible names of the missing pages -/
theorem two_sums (r : Nat → Nat) (c : Nat) (L : List Nat) (h : nameOk r c L = true) (Q : List (List Nat) → (Nat → Nat) → Int) (Q' : List (List Nat) → (Nat → Nat) → Int)
    (hQ : ∀ T p p', (∀ a, a < 3 → p (r a) = p' a) → Q T p = Q' T p') (h0 : ∀ p, Q [] p = 0) (h0' : ∀ p, Q' [] p = 0) (T T0 : List (List Nat)) (hT : eqp c L = true → T = T0) :
    Q T (ren 1 (r c) (L.map r)) + Q (sel (eqp (r c) (L.map r)) T0) (ren 2 (r c) []) = Q' T (ren 1 c L) + Q' (sel (eqp c L) T0) (ren 2 c []) := by
  unfold nameOk at h
  rw [Bool.and_eq_true, Bool.and_eq_true] at h
  rw [eq_of_beq h.1]
  have h2 := h.2.2
  rw [Bool.or_eq_true] at h2
  rcases h2 with h1 | h1
  · rw [Bool.and_eq_true] at h1
    rw [hQ T _ (ren 1 c L) fun a ha => eqOn_spec h1.1 ha]
    cases e : eqp c L
    · show _ + Q [] _ = _ + Q' [] _
      rw [h0, h0']
    · rw [e, Bool.not_true, Bool.false_or] at h1
      rw [hQ _ _ (ren 2 c []) fun a ha => eqOn_spec h1.2 ha]
  · rw [Bool.and_eq_true, Bool.and_eq_true] at h1
    rw [hQ T _ (ren 2 c []) fun a ha => eqOn_spec h1.2.1 ha, h1.1, hT h1.1]
    show _ + Q T0 _ = _ + Q' T0 _
    rw [hQ T0 _ (ren 1 c L) fun a ha => eqOn_spec h1.2.2 ha, Int.add_comm]
theorem root_name (r : Nat → Nat) (c : Nat) (L : List Nat) (h : nameOk r c L = true) {a : Nat} (ha : a ∈ L) : ren 1 (r c) (L.map r) (r a) = ren 1 c L a := by
  unfold nameOk at h
  rw [Bool.and_eq_true, Bool.and_eq_true] at h
  exact Nat.eq_of_beq_eq_true (List.all_eq_true.1 h.2.1 a ha)
theorem eqp_mem {c : Nat} : ∀ {L : List Nat}, eqp c L = true → ∀ a, a ∈ L → a = c
  | [], _, a, ha => by cases ha
  | b :: L, h, a, ha => by
    unfold eqp at h
    rw [Bool.and_eq_true] at h
    rcases List.mem_cons.1 ha with e | e
    · rw [e]; exact Nat.eq_of_beq_eq_true h.1
    · exact eqp_mem h.2 a e
theorem ren_root (s c : Nat) (L : List Nat) : ren s c L c = 0 := by unfold ren rn; rw [Nat.beq_refl]; rfl
theorem beq_ren : ∀ p, p < 3 → ∀ q, q < 3 → p ≠ q → ∀ a, a < 3 → ∀ b, b < 3 → Nat.beq (rn p q a) (rn p q b) = Nat.beq a b := by decide +kernel

section
variable {p q : Nat} (hp : p < 3) (hq : q < 3) (hpq : p ≠ q)
include hp hq hpq
theorem t1_ren (T : List (List (List (List Nat)))) (o : Bool) (r0 r1 r2 r3 r4 z z' : Nat) {c0 c1 c2 c3 c4 c5 a b c a' b' c' : Nat} (h0 : c0 < 3) (h1 : c1 < 3) (h2 : c2 < 3) (h3 : c3 < 3) (h4 : c4 < 3) (h5 : c5 < 3)
    (ha : a < 3) (hb : b < 3) (hc : c < 3) (ha' : a' < 3) (hb' : b' < 3) (hc' : c' < 3) :
    t1 T o r0 r1 r2 r3 r4 (rn p q c0) (rn p q c1) (rn p q c2) (rn p q c3) (rn p q c4) (rn p q c5) z (rn p q a) (rn p q b) (rn p q c) z' (rn p q a') (rn p q b') (rn p q c') =
      t1 T o r0 r1 r2 r3 r4 c0 c1 c2 c3 c4 c5 z a b c z' a' b' c' := by
  have N := names hp hq hpq h0 (L := [c1, c2, c3, c4, c5]) (by simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro x (rfl | rfl | rfl | rfl | rfl) <;> assumption) (n := 5) rfl names5
  have R := fun {a} ha => root_name _ _ _ N (a := a) ha
  simp only [List.map_cons, List.map_nil] at R
  unfold t1
  rw [R (a := c1) (by simp), R (a := c2) (by simp), R (a := c3) (by simp), R (a := c4) (by simp), R (a := c5) (by simp)]
  cases srt o r0 r1 r2 r3 r4
  · simp only [Bool.cond_false]
  · refine two_sums _ _ _ N (fun T n => sq3 T n (gap5 o r0 r1 r2 r3 r4 z) (rn p q a) (rn p q b) (rn p q c) (gap5 o r0 r1 r2 r3 r4 z') (rn p q a') (rn p q b') (rn p q c'))
      (fun T n => sq3 T n (gap5 o r0 r1 r2 r3 r4 z) a b c (gap5 o r0 r1 r2 r3 r4 z') a' b' c') (fun T n n' h => sq3_ren T h _ _ ha hb hc ha' hb' hc') (fun _ => rfl) (fun _ => rfl) _ _ fun e => ?_
    have E := eqp_mem e
    rw [E c1 (by simp), E c2 (by simp), E c3 (by simp), E c4 (by simp), E c5 (by simp), ren_root]
theorem t2_ren (T : List (List (List Nat))) (o : Bool) (r0 r1 r2 r3 r4 z z' : Nat) {c0 c1 c2 c3 a b c d a' b' c' d' : Nat} (h0 : c0 < 3) (h1 : c1 < 3) (h2 : c2 < 3) (h3 : c3 < 3)
    (ha : a < 3) (hb : b < 3) (hc : c < 3) (hd : d < 3) (ha' : a' < 3) (hb' : b' < 3) (hc' : c' < 3) (hd' : d' < 3) :
    t2 T o r0 r1 r2 r3 r4 (rn p q c0) (rn p q c1) (rn p q c2) (rn p q c3) z (rn p q a) (rn p q b) (rn p q c) (rn p q d) z' (rn p q a') (rn p q b') (rn p q c') (rn p q d') =
      t2 T o r0 r1 r2 r3 r4 c0 c1 c2 c3 z a b c d z' a' b' c' d' := by
  have N := names hp hq hpq h0 (L := [c1, c2, c3]) (by simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro x (rfl | rfl | rfl) <;> assumption) (n := 3) rfl names3
  have R := fun {a} ha => root_name _ _ _ N (a := a) ha
  simp only [List.map_cons, List.map_nil] at R
  unfold t2
  rw [R (a := c1) (by simp), R (a := c2) (by simp), R (a := c3) (by simp)]
  cases srt o r0 r1 r2 r3 r4
  · simp only [Bool.cond_false]
  · refine two_sums _ _ _ N (fun T n => sq4 T n (gap5 o r0 r1 r2 r3 r4 z) (rn p q a) (rn p q b) (rn p q c) (rn p q d) (gap5 o r0 r1 r2 r3 r4 z') (rn p q a') (rn p q b') (rn p q c') (rn p q d'))
      (fun T n => sq4 T n (gap5 o r0 r1 r2 r3 r4 z) a b c d (gap5 o r0 r1 r2 r3 r4 z') a' b' c' d') (fun T n n' h => sq4_ren T h _ _ ha hb hc hd ha' hb' hc' hd') (fun _ => rfl) (fun _ => rfl) _ _ fun e => ?_
    have E := eqp_mem e
    rw [E c1 (by simp), E c2 (by simp), E c3 (by simp), ren_root]
theorem t3_ren (T : List (List (List Nat))) (o : Bool) (r0 r1 r2 u z u' z' : Nat) {c0 c1 a b c d a' b' c' d' : Nat} (h0 : c0 < 3) (h1 : c1 < 3)
    (ha : a < 3) (hb : b < 3) (hc : c < 3) (hd : d < 3) (ha' : a' < 3) (hb' : b' < 3) (hc' : c' < 3) (hd' : d' < 3) :
    t3 T o r0 r1 r2 (rn p q c0) (rn p q c1) u z (rn p q a) (rn p q b) (rn p q c) (rn p q d) u' z' (rn p q a') (rn p q b') (rn p q c') (rn p q d') = t3 T o r0 r1 r2 c0 c1 u z a b c d u' z' a' b' c' d' := by
  have N := names hp hq hpq h0 (L := [c1]) (by simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro x rfl; assumption) (n := 1) rfl names1
  have R := fun {a} ha => root_name _ _ _ N (a := a) ha
  simp only [List.map_cons, List.map_nil] at R
  unfold t3
  rw [R (a := c1) (by simp)]
  cases cy o r0 r1 r2
  · simp only [Bool.cond_false]
  · refine two_sums _ _ _ N (fun T n => sq4 T n (gap33 o r0 r1 r2 u z) (rn p q a) (rn p q b) (rn p q c) (rn p q d) (gap33 o r0 r1 r2 u' z') (rn p q a') (rn p q b') (rn p q c') (rn p q d'))
      (fun T n => sq4 T n (gap33 o r0 r1 r2 u z) a b c d (gap33 o r0 r1 r2 u' z') a' b' c' d') (fun T n n' h => sq4_ren T h _ _ ha hb hc hd ha' hb' hc' hd') (fun _ => rfl) (fun _ => rfl) _ _ fun e => ?_
    have E := eqp_mem e
    rw [E c1 (by simp), ren_root]
theorem H_ren {ι κ : Type} (x : ι → Nat) (y : κ → Nat) (c : ι → κ → Nat) (hc : ∀ i j, c i j < 3) (i0 i1 i2 : ι) (j0 j1 j2 j3 : κ) :
    H x y (fun i j => rn p q (c i j)) i0 i1 i2 j0 j1 j2 j3 = H x y c i0 i1 i2 j0 j1 j2 j3 := by
  unfold H
  refine sym3_ext (fun i0 i1 i2 => sym4_ext (fun j0 j1 j2 j3 => ?_) _ _ _ _) _ _ _
  unfold G
  congr 1
  · congr 1
    · congr 1
      · congr 1
        unfold E0 T0 Pa Pb t0
        rw [beq_ren p hp q hq hpq _ (hc _ _) _ (hc _ _), beq_ren p hp q hq hpq _ (hc _ _) _ (hc _ _), beq_ren p hp q hq hpq _ (hc _ _) _ (hc _ _)]
      · exact bs_ext fun w => bs_ext fun o => t1_ren hp hq hpq _ _ _ _ _ _ _ _ _ (hc _ _) (hc _ _) (hc _ _) (hc _ _) (hc _ _) (hc _ _) (hc _ _) (hc _ _) (hc _ _) (hc _ _) (hc _ _) (hc _ _)
    · exact bs_ext fun o => t2_ren hp hq hpq _ _ _ _ _ _ _ _ _ (hc _ _) (hc _ _) (hc _ _) (hc _ _) (hc _ _) (hc _ _) (hc _ _) (hc _ _) (hc _ _) (hc _ _) (hc _ _) (hc _ _)
  · exact bs_ext fun o => t3_ren hp hq hpq _ _ _ _ _ _ _ _ _ (hc _ _) (hc _ _) (hc _ _) (hc _ _) (hc _ _) (hc _ _) (hc _ _) (hc _ _) (hc _ _) (hc _ _)
end

/-- a renaming after which the pages `L` are named in the order of their first occurrence -/
def firstOk : List Nat → Bool
  | c :: L => (Nat.blt (sd 1 c L) 3 && !(Nat.beq c (sd 1 c L))) && (Nat.beq (ren 1 c L c) 0 && nrm (L.map (ren 1 c L)))
  | [] => true
theorem first : allL 4 firstOk = true := by decide +kernel
theorem word_all (x y : Nat → Nat) (hr : rOK x y = true) (h : ∀ b c d, b < 3 → c < 3 → d < 3 → okV x y b c d = true) (f : Nat → Nat) (hf : ∀ i, f i < 3) : 0 ≤ H x y (cf f) 0 1 2 0 1 2 3 := by
  have h1 := allL_spec 4 firstOk first [f 8, f 9, f 10, f 11] rfl (by simp [hf])
  have h2 : ((Nat.blt (sd 1 (f 8) [f 9, f 10, f 11]) 3 && !(Nat.beq (f 8) (sd 1 (f 8) [f 9, f 10, f 11]))) &&
      (Nat.beq (ren 1 (f 8) [f 9, f 10, f 11] (f 8)) 0 && nrm ([f 9, f 10, f 11].map (ren 1 (f 8) [f 9, f 10, f 11])))) = true := h1
  simp only [Bool.and_eq_true] at h2
  obtain ⟨⟨h3, h4⟩, h5, h6⟩ := h2
  have hq : sd 1 (f 8) [f 9, f 10, f 11] < 3 := Nat.le_of_ble_eq_true h3
  have hne : f 8 ≠ sd 1 (f 8) [f 9, f 10, f 11] := by
    intro e
    rw [← e, Nat.beq_refl] at h4
    exact Bool.noConfusion h4
  rw [← H_ren (hf 8) hq hne x y (cf f) (fun i j => hf _) 0 1 2 0 1 2 3]
  refine word_nonneg x y hr h (fun e => rn (f 8) (sd 1 (f 8) [f 9, f 10, f 11]) (f e)) (fun e => ?_) (Nat.eq_of_beq_eq_true h5) h6
  exact rn_lt _ _ _
end BookCrossing.Flag
