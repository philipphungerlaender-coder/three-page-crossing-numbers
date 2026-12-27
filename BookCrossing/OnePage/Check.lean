import BookCrossing.OnePage.Fast
/-! The computation that proves the inequality for one page, for all graphs with sixteen edges at once. -/
namespace BookCrossing.OnePage
open BookCrossing

def linN (l : List Nat) : Nat := nsum (fun e => Nat.mul (ent l e) (bitN 48 e 16)) sixteen
/-- the left side of the inequality in packed form -/
def lhsN (C : Cert) (w : Nat) : Nat :=
  Nat.add (Nat.mul C.A (nsum (fun p => mask 1 48 p.1 p.2 true true 16) (litX w)))
    (Nat.add (Nat.mul (Nat.add (ent C.dd w) (Nat.mul CC (litT w).length)) (rep 48 16)) (linN (gl [] C.wn w)))
/-- the same with recursors -/
noncomputable def linR (l : List Nat) : Nat := nsumR (fun e => Nat.mul (ent l e) (bitR 48 e 16)) sixteen
noncomputable def lhsR (C : Cert) (w : Nat) : Nat :=
  Nat.add (Nat.mul C.A (nsumR (fun p => maskR 1 48 p.1 p.2 true true 16) (litX w)))
    (Nat.add (Nat.mul (Nat.add (ent C.dd w) (Nat.mul CC (litT w).length)) (repR 48 16)) (linR (gl [] C.wn w)))
/-- the pairs of edges with a common vertex in packed form -/
noncomputable def adjR : Nat := nsumR (fun p => maskR 1 48 p.1 p.2 true true 16) adj
/-- the right side -/
noncomputable def rhsR (C : Cert) (w : Nat) : Nat :=
  Nat.add (sortR (fun s => permSR s (famR C s.fam s.g s.h)) (litT w)) (Nat.add (linR (gl [] C.wp w)) (Nat.mul (Nat.mul 24 C.E) adjR))
theorem linR_eq (l : List Nat) : linR l = linN l := by
  unfold linR linN
  rw [nsumR_eq]
  exact nsum_congr fun e _ => by rw [bitR_eq]
theorem lhsR_eq (C : Cert) (w : Nat) : lhsR C w = lhsN C w := by
  unfold lhsR lhsN
  rw [nsumR_eq, repR_eq, linR_eq, nsum_congr (F := fun p : Nat × Nat => maskR 1 48 p.1 p.2 true true 16) (G := fun p => mask 1 48 p.1 p.2 true true 16) fun p _ => maskR_eq _ _ _ _ _ _ _]
noncomputable def okW (C : Cert) (w : Nat) : Bool := geR 47 16 (lhsR C w) (rhsR C w)
/-- all numbers are small enough for the digits -/
def okB (C : Cert) (w : Nat) : Bool :=
  Nat.blt (Nat.add (Nat.mul C.A (litX w).length) (Nat.add (Nat.add (ent C.dd w) (Nat.mul CC (litT w).length)) (nsum (ent (gl [] C.wn w)) sixteen))) (Nat.pow 2 47) &&
    Nat.blt (Nat.add (Nat.mul (litT w).length 549755813888) (Nat.add (nsum (ent (gl [] C.wp w)) sixteen) (Nat.mul (Nat.mul 24 C.E) 48))) (Nat.pow 2 47)
/-- the weights of the edges are large enough for `k` pages -/
def okK (C : Cert) (k w : Nat) : Bool :=
  Nat.ble (Nat.add (Nat.add (Nat.mul 576 C.B) (Nat.mul k (ent C.dd w))) (nsum (ent (gl [] C.wn w)) sixteen)) (nsum (ent (gl [] C.wp w)) sixteen)

/-! ## Correctness -/
def linF (l : List Nat) (f : Nat → Bool) : Nat := nsum (fun e => bif f e then ent l e else 0) sixteen
theorem linN_eq (l : List Nat) : pack 48 16 (linF l) = linN l := by
  unfold linN
  show pack 48 16 (fun f => nsum (fun e => bif f e then ent l e else 0) sixteen) = _
  rw [pack_nsum 48 16 fun e f => bif f e then ent l e else 0]
  apply nsum_congr
  intro e he
  have h12 : e < 16 := by
    simp only [sixteen, List.mem_cons, List.not_mem_nil, or_false] at he; omega
  show _ = ent l e * bitN 48 e 16
  rw [bitN_eq, ← pack_smul]
  apply pack_congr
  intro f _
  rw [ble_false h12, Bool.false_or]
  cases f e <;> simp
theorem linF_le (l : List Nat) (f : Nat → Bool) : linF l f ≤ nsum (ent l) sixteen := by
  apply nsum_le
  intro e _
  cases f e <;> simp
def xF (w : Nat) (f : Nat → Bool) : Nat := nsum (fun p : Nat × Nat => bif f p.1 && f p.2 then 1 else 0) (litX w)
theorem xF_le (w : Nat) (f : Nat → Bool) : xF w f ≤ (litX w).length := by
  have h := nsum_le (F := fun p : Nat × Nat => bif f p.1 && f p.2 then 1 else 0) (G := fun _ => 1) (L := litX w) fun p _ => by cases f p.1 && f p.2 <;> simp
  rw [nsum_const, Nat.mul_one] at h; exact h
theorem xN_eq {w : Nat} (hw : w ∈ ten) : pack 48 16 (xF w) = nsum (fun p => mask 1 48 p.1 p.2 true true 16) (litX w) := by
  have h := (eqX_spec _ _ (List.all_eq_true.1 litX_ok w hw)).2
  show pack 48 16 (fun f => nsum (fun p : Nat × Nat => bif f p.1 && f p.2 then 1 else 0) (litX w)) = _
  rw [pack_nsum 48 16 fun (p : Nat × Nat) f => bif f p.1 && f p.2 then 1 else 0]
  apply nsum_congr
  intro p hp
  obtain ⟨h1, h2, h3⟩ := h p hp
  rw [mask_eq 1 48 h1]
  apply pack_congr
  intro f _
  unfold cond
  rw [ble_false h2, ble_false h3]
  cases f p.1 <;> cases f p.2 <;> rfl

def yF (f : Nat → Bool) : Nat := nsum (fun p : Nat × Nat => bif f p.1 && f p.2 then 1 else 0) adj
theorem yF_le (f : Nat → Bool) : yF f ≤ 48 := by
  have h := nsum_le (F := fun p : Nat × Nat => bif f p.1 && f p.2 then 1 else 0) (G := fun _ => 1) (L := adj) fun p _ => by cases f p.1 && f p.2 <;> simp
  rw [nsum_const, Nat.mul_one] at h; exact h
theorem yN_eq : pack 48 16 yF = adjR := by
  unfold adjR
  rw [nsumR_eq]
  show pack 48 16 (fun f => nsum (fun p : Nat × Nat => bif f p.1 && f p.2 then 1 else 0) adj) = _
  rw [pack_nsum 48 16 fun (p : Nat × Nat) f => bif f p.1 && f p.2 then 1 else 0]
  apply nsum_congr
  intro p hp
  obtain ⟨h1, h2, h3⟩ := adj_ok p hp
  rw [maskR_eq, mask_eq 1 48 h1]
  apply pack_congr
  intro f _
  unfold cond
  rw [ble_false h2, ble_false h3]
  cases f p.1 <;> cases f p.2 <;> rfl
theorem yF_int (f : Nat → Bool) : ((yF f : Nat) : Int) = lsum (valX f) adj := by
  unfold yF
  rw [nsum_int]
  refine lsum_ext (fun p => ?_) _
  unfold valX
  cases f p.1 && f p.2 <;> rfl

/-- left and right side as functions of the graph -/
def lhsF (C : Cert) (w : Nat) (f : Nat → Bool) : Nat := C.A * xF w f + ((ent C.dd w + CC * (litT w).length) + linF (gl [] C.wn w) f)
def rhsF (C : Cert) (w : Nat) (f : Nat → Bool) : Nat := nsum (fun s => ((CC : Int) + valS C f s).toNat) (litT w) + (linF (gl [] C.wp w) f + 24 * C.E * yF f)
theorem lhs_pack (C : Cert) {w : Nat} (hw : w ∈ ten) : pack 48 16 (lhsF C w) = lhsN C w := by
  show pack 48 16 (fun f => C.A * xF w f + ((ent C.dd w + CC * (litT w).length) + linF (gl [] C.wn w) f)) = _
  rw [pack_add 48 16 (fun f => C.A * xF w f) (fun f => (ent C.dd w + CC * (litT w).length) + linF (gl [] C.wn w) f), pack_smul, xN_eq hw,
    pack_add 48 16 (fun _ => ent C.dd w + CC * (litT w).length) (linF (gl [] C.wn w)), pack_const, linN_eq]
  rfl
theorem famF_local (C : Cert) (fam g h : Nat) (f : Nat → Bool) (n : Nat) (x : Bool) (hn : 14 ≤ n) : famF C fam g h (upd f n x) = famF C fam g h f := by
  match fam with
  | 0 => exact tabF_local 5 5 4 (C.t false) g h f n x hn
  | _ + 1 => exact tabF_local 5 5 4 (C.t true) g h f n x hn
theorem good_all {w : Nat} (hw : w ∈ ten) : ∀ s, s ∈ litT w → goodS s = true := okL_good _ _ (litT_ok w hw)
theorem nsum_two {ι : Type} (A B : ι → Nat) : ∀ M : List ι, nsum (fun c => A c + B c) M = nsum A M + nsum B M
  | [] => rfl
  | a :: M => by show A a + B a + nsum (fun c => A c + B c) M = A a + nsum A M + (B a + nsum B M); rw [nsum_two A B M]; omega
theorem nsum_pick (a : Nat) {p : Nat} (hp : p < 16) : nsum (fun c => bif Nat.beq p c then a else 0) sixteen = a := by
  have hc : p = 0 ∨ p = 1 ∨ p = 2 ∨ p = 3 ∨ p = 4 ∨ p = 5 ∨ p = 6 ∨ p = 7 ∨ p = 8 ∨ p = 9 ∨ p = 10 ∨ p = 11 ∨ p = 12 ∨ p = 13 ∨ p = 14 ∨ p = 15 := by omega
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [sixteen, nsum]
/-- a sum over `L`, sorted by the numbers `p` -/
theorem nsum_sort (F : Ts → Nat) : ∀ L : List Ts, (∀ s, s ∈ L → s.p < 16) → nsum F L = nsum (fun c => nsum (fun s => bif Nat.beq s.p c then F s else 0) L) sixteen
  | [], _ => rfl
  | s :: L, h => by
    have e1 : ∀ c, c ∈ sixteen → nsum (fun s => bif Nat.beq s.p c then F s else 0) (s :: L) = (bif Nat.beq s.p c then F s else 0) + nsum (fun s => bif Nat.beq s.p c then F s else 0) L := fun _ _ => rfl
    have e2 := nsum_two (fun c => bif Nat.beq s.p c then F s else 0) (fun c => nsum (fun s => bif Nat.beq s.p c then F s else 0) L) sixteen
    rw [nsum_congr e1, e2, nsum_pick (F s) (h s List.mem_cons_self), ← nsum_sort F L fun t ht => h t (List.mem_cons_of_mem _ ht)]
    rfl
/-- all terms with the same last exchange -/
theorem group_pack {L : List Ts} (hg : ∀ s, s ∈ L → goodS s = true) (hlen : L.length < 256) (Φ : Ts → (Nat → Bool) → Nat) (hΦ : ∀ s f, Φ s f < 2 ^ 39) (hl : ∀ s f n x, 14 ≤ n → Φ s (upd f n x) = Φ s f)
    (P : Ts → Nat) (hP : ∀ s, s ∈ L → pack 48 14 (Φ s) = P s) {c : Nat} (hc : good 16 (last c) = true) :
    pack 48 16 (fun f => nsum (fun s => bif Nat.beq s.p c then Φ s (comp s.all f) else 0) L) = permR 48 16 (last c) (extR 48 15 (psumR c (fun s => permSR s (P s)) L)) := by
  let H : (Nat → Bool) → Nat := fun f => nsum (fun s => bif Nat.beq s.p c then Φ s (comp (s.s1 ++ s.sw) f) else 0) L
  have hH : ∀ f, H f < 2 ^ 48 := by
    intro f
    have h1 : H f ≤ nsum (fun _ => 2 ^ 39) L := nsum_le fun s _ => by
      have := hΦ s (comp (s.s1 ++ s.sw) f)
      cases Nat.beq s.p c
      · exact Nat.zero_le _
      · exact Nat.le_of_lt this
    rw [nsum_const] at h1
    have h2 := Nat.mul_le_mul_right (2 ^ 39) (Nat.le_of_lt hlen)
    exact Nat.lt_of_le_of_lt (Nat.le_trans h1 h2) (by decide)
  have hHl : ∀ f n x, 15 ≤ n → H (upd f n x) = H f := by
    intro f n x hn
    apply nsum_congr
    intro s hs
    rw [local15 (hg s hs) (Φ s) (hl s) f n x hn]
  have e1 := pack_perm 48 16 H hH (last c) hc
  have e2 := ext_pack 48 15 H hHl 1
  rw [permR_eq, extR_eq, psumR_eq]
  have e3 : pack 48 15 H = nsum (fun s => bif Nat.beq s.p c then permSR s (P s) else 0) L := by
    show pack 48 15 (fun f => nsum (fun s => bif Nat.beq s.p c then Φ s (comp (s.s1 ++ s.sw) f) else 0) L) = _
    rw [pack_nsum 48 15 fun s f => bif Nat.beq s.p c then Φ s (comp (s.s1 ++ s.sw) f) else 0]
    apply nsum_congr
    intro s hs
    cases Nat.beq s.p c
    · exact pack_zero 48 15
    · show pack 48 15 (fun f => Φ s (comp (s.s1 ++ s.sw) f)) = permSR s (P s)
      rw [permSR_eq, ← hP s hs]
      exact pack_permS (hg s hs) (Φ s) (fun f => Nat.lt_trans (hΦ s f) (by decide)) (hl s)
  rw [← e3, ← e2, ← e1]
  apply pack_congr
  intro f _
  apply nsum_congr
  intro s _
  cases h : Nat.beq s.p c
  · rfl
  · show Φ s (comp s.all f) = Φ s (comp (s.s1 ++ s.sw) (comp (last c) f))
    unfold Ts.all
    rw [Nat.eq_of_beq_eq_true h, comp_append]
theorem last_good (c : Nat) (hc : c ∈ sixteen) : good 16 (last c) = true := by
  simp only [sixteen, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
theorem sort_pack {L : List Ts} (hg : ∀ s, s ∈ L → goodS s = true) (hlen : L.length < 256) (Φ : Ts → (Nat → Bool) → Nat) (hΦ : ∀ s f, Φ s f < 2 ^ 39) (hl : ∀ s f n x, 14 ≤ n → Φ s (upd f n x) = Φ s f)
    (P : Ts → Nat) (hP : ∀ s, s ∈ L → pack 48 14 (Φ s) = P s) : pack 48 16 (fun f => nsum (fun s => Φ s (comp s.all f)) L) = sortR (fun s => permSR s (P s)) L := by
  have h1 : ∀ f, nsum (fun s => Φ s (comp s.all f)) L = nsum (fun c => nsum (fun s => bif Nat.beq s.p c then Φ s (comp s.all f) else 0) L) sixteen := fun f =>
    nsum_sort (fun s => Φ s (comp s.all f)) L fun s hs => (goodS_h (hg s hs)).2
  rw [pack_congr fun f _ => h1 f, pack_nsum 48 16 fun c f => nsum (fun s => bif Nat.beq s.p c then Φ s (comp s.all f) else 0) L]
  unfold sortR
  rw [nsumR_eq]
  exact nsum_congr fun c hc => group_pack hg hlen Φ hΦ hl P hP (last_good c hc)
theorem rhs_pack (C : Cert) (hC : shortC C = true) {w : Nat} (hw : w ∈ ten) : pack 48 16 (rhsF C w) = rhsR C w := by
  have hg := good_all hw
  have e0 : pack 48 16 (fun f => nsum (fun s => ((CC : Int) + valS C f s).toNat) (litT w)) = sortR (fun s => permSR s (famR C s.fam s.g s.h)) (litT w) :=
    sort_pack hg (lt_of_blt (List.all_eq_true.1 litT_length w hw)) (fun s f => ((CC : Int) + famF C s.fam s.g s.h f).toNat)
      (fun s f => by have h := fam_bound C hC s.fam s.g s.h f; generalize (CC : Int) + famF C s.fam s.g s.h f = z at *; have e : (2 : Nat) ^ 39 = 549755813888 := by decide
                     rw [e]; omega)
      (fun s f n x hn => by rw [famF_local C s.fam s.g s.h f n x hn]) (fun s => famR C s.fam s.g s.h) (fun s hs => by rw [famR_eq]; exact fam_pack C hC s.fam s.g (goodS_h (hg s hs)).1)
  show pack 48 16 (fun f => nsum (fun s => ((CC : Int) + valS C f s).toNat) (litT w) + (linF (gl [] C.wp w) f + 24 * C.E * yF f)) = _
  rw [pack_add 48 16 (fun f => nsum (fun s => ((CC : Int) + valS C f s).toNat) (litT w)) (fun f => linF (gl [] C.wp w) f + 24 * C.E * yF f),
    pack_add 48 16 (linF (gl [] C.wp w)) (fun f => 24 * C.E * yF f), pack_smul, linN_eq, yN_eq, e0]
  unfold rhsR
  rw [Nat.add_eq, Nat.add_eq, linR_eq]
  rfl
theorem xF_int (w : Nat) (f : Nat → Bool) : ((xF w f : Nat) : Int) = lsum (valX f) (litX w) := by
  unfold xF
  rw [nsum_int]
  refine lsum_ext (fun p => ?_) _
  unfold valX
  cases f p.1 && f p.2 <;> rfl
/-- the inequality for one page and one of the ten cyclic orders -/
theorem word_ineq (C : Cert) (hC : shortC C = true) {w : Nat} (hw : w ∈ ten) (h1 : okW C w = true) (h2 : okB C w = true) {f : Nat → Bool} (hf : Low 16 f) :
    lsum (valS C f) (litT w) + linF (gl [] C.wp w) f + 24 * C.E * lsum (valX f) adj ≤ C.A * lsum (valX f) (litX w) + ent C.dd w + linF (gl [] C.wn w) f := by
  unfold okB at h2
  rw [Bool.and_eq_true] at h2
  have b1 : C.A * (litX w).length + (ent C.dd w + CC * (litT w).length + nsum (ent (gl [] C.wn w)) sixteen) < 2 ^ 47 := lt_of_blt h2.1
  have b2 : (litT w).length * 549755813888 + (nsum (ent (gl [] C.wp w)) sixteen + 24 * C.E * 48) < 2 ^ 47 := lt_of_blt h2.2
  have k1 : ∀ f, lhsF C w f < 2 ^ 47 := by
    intro f
    refine Nat.lt_of_le_of_lt ?_ b1
    exact Nat.add_le_add (Nat.mul_le_mul_left _ (xF_le w f)) (Nat.add_le_add_left (linF_le _ f) _)
  have k2 : ∀ f, rhsF C w f < 2 ^ 47 := by
    intro f
    refine Nat.lt_of_le_of_lt ?_ b2
    refine Nat.add_le_add ?_ (Nat.add_le_add (linF_le _ f) (Nat.mul_le_mul_left _ (yF_le f)))
    rw [← nsum_const]
    apply nsum_le
    intro s _
    have h : (0 : Int) ≤ (CC : Int) + valS C f s ∧ (CC : Int) + valS C f s < 549755813888 := fam_bound C hC s.fam s.g s.h (comp s.all f)
    omega
  have h1' : geR 47 16 (pack 48 16 (lhsF C w)) (pack 48 16 (rhsF C w)) = true := by rw [lhs_pack C hw, rhs_pack C hC hw, ← lhsR_eq]; exact h1
  have h := geR_pack 47 16 (lhsF C w) (rhsF C w) k1 k2 h1' f hf
  have h' : ((rhsF C w f : Nat) : Int) ≤ ((lhsF C w f : Nat) : Int) := by exact_mod_cast h
  unfold rhsF lhsF at h'
  rw [Int.natCast_add, Int.natCast_add, Int.natCast_add, Int.natCast_add, Int.natCast_add, Int.natCast_mul (24 * C.E), Int.natCast_mul 24, Int.natCast_mul, Int.natCast_mul, xF_int, yF_int, nsum_int, show ((24 : Nat) : Int) = 24 from rfl] at h'
  have e : lsum (fun s => ((((CC : Int) + valS C f s).toNat : Nat) : Int)) (litT w) = CC * (litT w).length + lsum (valS C f) (litT w) := by
    rw [← lsum_const, ← lsum_add]
    refine lsum_ext (fun s => ?_) _
    exact Int.toNat_of_nonneg (fam_bound C hC s.fam s.g s.h (comp s.all f)).1
  rw [e] at h'
  omega
end BookCrossing.OnePage
