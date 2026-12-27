import BookCrossing.OnePage.Check
/-! Reduction to ten cyclic orders of the eight vertices, and the sum over all pages. The terms only depend on the cyclic order, and the sum over all orders of the names does not depend on the names. -/
namespace BookCrossing.OnePage
open BookCrossing

/-! ## The terms only depend on `cyc` -/
section
variable (Q : Nat → Prop) (φ : Nat → Nat) (h : ∀ u v w, Q u → Q v → Q w → cyc (φ u) (φ v) (φ w) = cyc u v w)
include h
theorem srt_map {r0 r1 r2 r3 : Nat} (h0 : Q r0) (h1 : Q r1) (h2 : Q r2) (h3 : Q r3) : srt (φ r0) (φ r1) (φ r2) (φ r3) = srt r0 r1 r2 r3 := by
  unfold srt
  rw [h _ _ _ h0 h1 h2, h _ _ _ h0 h2 h3]
theorem gap44_map {r0 r1 r2 r3 a b : Nat} (h0 : Q r0) (h1 : Q r1) (h2 : Q r2) (h3 : Q r3) (ha : Q a) (hb : Q b) : gap44 (φ r0) (φ r1) (φ r2) (φ r3) (φ a) (φ b) = gap44 r0 r1 r2 r3 a b := by
  unfold gap44 gap4 pre4
  rw [h _ _ _ h0 ha h1, h _ _ _ h1 ha h2, h _ _ _ h2 ha h3, h _ _ _ h0 hb h1, h _ _ _ h1 hb h2, h _ _ _ h2 hb h3]
  cases cyc r0 a r1
  · cases cyc r1 a r2
    · cases cyc r2 a r3
      · simp only [Bool.cond_false]; rw [h _ _ _ h3 ha hb]
      · simp only [Bool.cond_false, Bool.cond_true]; rw [h _ _ _ h2 ha hb]
    · simp only [Bool.cond_false, Bool.cond_true]; rw [h _ _ _ h1 ha hb]
  · simp only [Bool.cond_true]; rw [h _ _ _ h0 ha hb]
theorem crs_map {u v w z : Nat} (hu : Q u) (hv : Q v) (hw : Q w) (hz : Q z) : crs (φ u) (φ v) (φ w) (φ z) = crs u v w z := by
  unfold crs
  rw [h u w v hu hw hv, h u z v hu hz hv]
end
section
variable {ι κ : Type} (C : Cert) (Q : Nat → Prop) (φ : Nat → Nat) (h : ∀ u v w, Q u → Q v → Q w → cyc (φ u) (φ v) (φ w) = cyc u v w)
  (x : ι → Nat) (y : κ → Nat) (x' : ι → Nat) (y' : κ → Nat)
include h
theorem F_cyc (g : ι → κ → Bool) (i0 i1 i2 i3 : ι) (j0 j1 j2 j3 : κ) (a0 : Q (x i0)) (a1 : Q (x i1)) (a2 : Q (x i2)) (a3 : Q (x i3)) (b0 : Q (y j0)) (b1 : Q (y j1)) (b2 : Q (y j2)) (b3 : Q (y j3))
    (e0 : x' i0 = φ (x i0)) (e1 : x' i1 = φ (x i1)) (e2 : x' i2 = φ (x i2)) (e3 : x' i3 = φ (x i3)) (d0 : y' j0 = φ (y j0)) (d1 : y' j1 = φ (y j1)) (d2 : y' j2 = φ (y j2)) (d3 : y' j3 = φ (y j3)) :
    F C x' y' g i0 i1 i2 i3 j0 j1 j2 j3 = F C x y g i0 i1 i2 i3 j0 j1 j2 j3 := by
  have k0 : T0 x' y' g i0 i1 j0 j1 = T0 x y g i0 i1 j0 j1 := by
    unfold T0; rw [e0, e1, d0, d1, crs_map Q φ h a0 b0 a1 b1]
  have k1 : ∀ w, T1 C x' y' g w i0 i1 i2 i3 j0 j1 j2 j3 = T1 C x y g w i0 i1 i2 i3 j0 j1 j2 j3 := by
    intro w
    unfold T1; rw [e0, e1, e2, e3, d0, d1, d2, d3]
    cases w
    · simp only [Bool.cond_false]
      rw [srt_map Q φ h a0 a1 b0 b1, gap44_map Q φ h a0 a1 b0 b1 a2 b2, gap44_map Q φ h a0 a1 b0 b1 a3 b3]
    · simp only [Bool.cond_true]
      rw [srt_map Q φ h a0 b0 a1 b1, gap44_map Q φ h a0 b0 a1 b1 a2 b2, gap44_map Q φ h a0 b0 a1 b1 a3 b3]
  unfold F SQ
  rw [k0, k1, k1]
end

/-! ## Sum over the pages -/
section
variable {ι κ : Type} (C : Cert) (x : ι → Nat) (y : κ → Nat) (c : ι → κ → Nat) (k : Nat)
/-- the edges on page `q` -/
def pg (q : Nat) (i : ι) (j : κ) : Bool := Nat.beq (c i j) q
def G (i0 i1 i2 i3 : ι) (j0 j1 j2 j3 : κ) : Int := lsum (fun q => F C x y (pg c q) i0 i1 i2 i3 j0 j1 j2 j3) (List.range k)
end
theorem F_congr {ι κ : Type} (C : Cert) (x : ι → Nat) (y : κ → Nat) (g g' : ι → κ → Bool) (I : ι → Prop) (J : κ → Prop) (h : ∀ i j, I i → J j → g i j = g' i j)
    (i0 i1 i2 i3 : ι) (j0 j1 j2 j3 : κ) (a0 : I i0) (a1 : I i1) (a2 : I i2) (a3 : I i3) (b0 : J j0) (b1 : J j1) (b2 : J j2) (b3 : J j3) :
    F C x y g i0 i1 i2 i3 j0 j1 j2 j3 = F C x y g' i0 i1 i2 i3 j0 j1 j2 j3 := by
  unfold F SQ T0 U0 T1
  rw [h _ _ a0 b0, h _ _ a0 b1, h _ _ a0 b2, h _ _ a0 b3, h _ _ a1 b0, h _ _ a1 b1, h _ _ a1 b2, h _ _ a1 b3, h _ _ a2 b0, h _ _ a2 b1, h _ _ a2 b2, h _ _ a3 b0, h _ _ a3 b1, h _ _ a3 b3]
theorem lsum_page (k r : Nat) (h : r < k) (z : Int) : lsum (fun q => bif Nat.beq r q then z else 0) (List.range k) = z := by
  have key : ∀ L : List Nat, L.Nodup → r ∈ L → lsum (fun q => bif Nat.beq r q then z else 0) L = z := by
    intro L
    induction L with
    | nil => intro _ hr; exact absurd hr (List.not_mem_nil)
    | cons a L ih =>
      intro hn hr
      rw [List.nodup_cons] at hn
      simp only [lsum]
      by_cases e : r = a
      · subst e
        have : lsum (fun q => bif Nat.beq r q then z else 0) L = lsum (fun _ => 0) L := lsum_congr fun q hq => by
          rw [beq_ne (show r ≠ q from fun e => hn.1 (by rw [e]; exact hq))]; rfl
        rw [this, lsum_const, Nat.beq_refl]; simp
      · have hr' : r ∈ L := by
          rcases List.mem_cons.1 hr with k | k
          · exact absurd k e
          · exact k
        rw [beq_ne e, ih hn.2 hr']; simp
  exact key _ List.nodup_range (List.mem_range.2 h)
/-- the graph of page `q`, as a function of the number of the edge -/
def grf (c : Nat → Nat → Nat) (q n : Nat) : Bool := Nat.blt n 16 && Nat.beq (c (n / 4) (n % 4)) q
theorem grf_low (c : Nat → Nat → Nat) (q : Nat) : Low 16 (grf c q) := by
  intro n hn
  unfold grf
  rw [show Nat.blt n 16 = false from ble_false (Nat.lt_succ_of_le hn)]; rfl
theorem grf_cod (c : Nat → Nat → Nat) (q i j : Nat) (hi : i < 4) (hj : j < 4) : grf c q (cod i j) = pg c q i j := by
  unfold grf pg cod
  have h1 : Nat.blt (Nat.add (Nat.mul 4 i) j) 16 = true := ble_true (show 4 * i + j + 1 ≤ 16 by omega)
  have h2 : Nat.add (Nat.mul 4 i) j / 4 = i := show (4 * i + j) / 4 = i by omega
  have h3 : Nat.add (Nat.mul 4 i) j % 4 = j := show (4 * i + j) % 4 = j by omega
  rw [h1, h2, h3]; rfl
/-- every edge lies on exactly one page -/
theorem lin_pages (c : Nat → Nat → Nat) (k : Nat) (hc : ∀ a b, c a b < k) (l : List Nat) : lsum (fun q => ((linF l (grf c q) : Nat) : Int)) (List.range k) = (nsum (ent l) sixteen : Nat) := by
  have e1 : ∀ q, ((linF l (grf c q) : Nat) : Int) = lsum (fun e => (((bif grf c q e then ent l e else 0) : Nat) : Int)) sixteen := fun q => nsum_int _ _
  rw [lsum_ext e1, lsum_comm, nsum_int]
  apply lsum_congr
  intro e he
  have h12 : e < 16 := by simp only [sixteen, List.mem_cons, List.not_mem_nil, or_false] at he; omega
  rw [← lsum_page k (c (e / 4) (e % 4)) (hc _ _) (ent l e : Int)]
  refine lsum_ext (fun q => ?_) _
  unfold grf
  rw [show Nat.blt e 16 = true from ble_true h12, Bool.true_and]
  cases Nat.beq (c (e / 4) (e % 4)) q <;> rfl
def certOK (C : Cert) (k : Nat) : Prop := shortC C = true ∧ ∀ w, w ∈ ten → okW C w = true ∧ okB C w = true ∧ okK C k w = true
/-- the inequality for one of the ten cyclic orders and `k` pages -/
theorem word_pages (C : Cert) (k : Nat) (hC : certOK C k) {w : Nat} (hw : w ∈ ten) (c : Nat → Nat → Nat) (hc : ∀ a b, c a b < k) :
    576 * (C.B : Int) ≤ sym (G C (ent (wa w)) (ent (wb w)) c k) 0 1 2 3 0 1 2 3 := by
  obtain ⟨h0, h⟩ := hC
  obtain ⟨h1, h2, h3⟩ := h w hw
  have e1 : sym (G C (ent (wa w)) (ent (wb w)) c k) 0 1 2 3 0 1 2 3 = lsum (fun q => sym (F C (ent (wa w)) (ent (wb w)) (pg c q)) 0 1 2 3 0 1 2 3) (List.range k) :=
    sym_lsum (fun q => F C (ent (wa w)) (ent (wb w)) (pg c q)) (List.range k) 0 1 2 3 0 1 2 3
  have e2 : ∀ q, sym (F C (ent (wa w)) (ent (wb w)) (pg c q)) 0 1 2 3 0 1 2 3 = C.A * lsum (valX (grf c q)) (litX w) - C.E * (24 * lsum (valX (grf c q)) adj) - lsum (valS C (grf c q)) (litT w) := by
    intro q
    have e3 : sym (F C (ent (wa w)) (ent (wb w)) (pg c q)) 0 1 2 3 0 1 2 3 = sym (F C (ent (wa w)) (ent (wb w)) fun i j => grf c q (cod i j)) 0 1 2 3 0 1 2 3 := by
      unfold sym
      refine sym4_congr (P := fun i => i < 4) ?_ (by decide) (by decide) (by decide) (by decide)
      intro i0 i1 i2 i3 p0 p1 p2 p3
      refine sym4_congr (P := fun j => j < 4) ?_ (by decide) (by decide) (by decide) (by decide)
      intro j0 j1 j2 j3 q0 q1 q2 q3
      exact F_congr C _ _ _ _ (fun i => i < 4) (fun j => j < 4) (fun i j hi hj => (grf_cod c q i j hi hj).symm) _ _ _ _ _ _ _ _ p0 p1 p2 p3 q0 q1 q2 q3
    have e4 : sym (F C (ent (wa w)) (ent (wb w)) fun i j => grf c q (cod i j)) 0 1 2 3 0 1 2 3 =
        sym (fun i0 i1 _ _ j0 j1 _ _ => (C.A : Int) * T0 (ent (wa w)) (ent (wb w)) (fun i j => grf c q (cod i j)) i0 i1 j0 j1) 0 1 2 3 0 1 2 3
          - sym (fun i0 i1 _ _ j0 j1 _ _ => (C.E : Int) * U0 (fun i j => grf c q (cod i j)) i0 i1 j0 j1) 0 1 2 3 0 1 2 3 - sym (SQ C (ent (wa w)) (ent (wb w)) fun i j => grf c q (cod i j)) 0 1 2 3 0 1 2 3 :=
      (sym_sub (fun i0 i1 _ _ j0 j1 _ _ => (C.A : Int) * T0 (ent (wa w)) (ent (wb w)) (fun i j => grf c q (cod i j)) i0 i1 j0 j1 - (C.E : Int) * U0 (fun i j => grf c q (cod i j)) i0 i1 j0 j1)
        (SQ C (ent (wa w)) (ent (wb w)) fun i j => grf c q (cod i j)) 0 1 2 3 0 1 2 3).trans
        (congrArg (· - sym (SQ C (ent (wa w)) (ent (wb w)) fun i j => grf c q (cod i j)) 0 1 2 3 0 1 2 3)
          (sym_sub (fun i0 i1 _ _ j0 j1 _ _ => (C.A : Int) * T0 (ent (wa w)) (ent (wb w)) (fun i j => grf c q (cod i j)) i0 i1 j0 j1) (fun i0 i1 _ _ j0 j1 _ _ => (C.E : Int) * U0 (fun i j => grf c q (cod i j)) i0 i1 j0 j1) 0 1 2 3 0 1 2 3))
    rw [e3, e4, sym_smul (C.A : Int) fun i0 i1 _ _ j0 j1 _ _ => T0 (ent (wa w)) (ent (wb w)) (fun i j => grf c q (cod i j)) i0 i1 j0 j1,
      sym_smul (C.E : Int) fun i0 i1 _ _ j0 j1 _ _ => U0 (fun i j => grf c q (cod i j)) i0 i1 j0 j1, U0_list, T0_list, SQ_list, (eqX_spec _ _ (List.all_eq_true.1 litX_ok w hw)).1,
      okL_val C (grf_low c q) _ _ (litT_ok w hw)]
  have e5 : ∀ q, ((linF (gl [] C.wp w) (grf c q) : Nat) : Int) + (-1) * ((linF (gl [] C.wn w) (grf c q) : Nat) : Int) + -(ent C.dd w : Int) ≤ C.A * lsum (valX (grf c q)) (litX w) - C.E * (24 * lsum (valX (grf c q)) adj) - lsum (valS C (grf c q)) (litT w) := by
    intro q
    have := word_ineq C h0 hw h1 h2 (grf_low c q)
    have e : (24 : Int) * C.E * lsum (valX (grf c q)) adj = C.E * (24 * lsum (valX (grf c q)) adj) := by rw [Int.mul_comm 24, Int.mul_assoc]
    rw [e] at this
    omega
  rw [e1, lsum_ext e2]
  refine Int.le_trans ?_ (lsum_mono fun q _ => e5 q)
  rw [lsum_add, lsum_add, lsum_smul, lin_pages c k hc, lin_pages c k hc, lsum_const, List.length_range]
  have h3' : 576 * C.B + k * ent C.dd w + nsum (ent (gl [] C.wn w)) sixteen ≤ nsum (ent (gl [] C.wp w)) sixteen := Nat.le_of_ble_eq_true h3
  have h4 : (576 * (C.B : Int) + k * ent C.dd w + (nsum (ent (gl [] C.wn w)) sixteen : Nat)) ≤ (nsum (ent (gl [] C.wp w)) sixteen : Nat) := by
    have h := Int.ofNat_le.2 h3'
    rw [Int.natCast_add, Int.natCast_add, Int.natCast_mul, Int.natCast_mul] at h
    exact h
  have h5 : -(ent C.dd w : Int) * k = -(k * ent C.dd w) := by rw [Int.neg_mul, Int.mul_comm]
  rw [h5]; omega

/-! ## Ranks -/
/-- number of elements of the list below `z` -/
def rk : List Nat → Nat → Nat
  | [], _ => 0
  | u :: P, z => (if u < z then 1 else 0) + rk P z
theorem rk_le {z w : Nat} (h : z ≤ w) : ∀ P, rk P z ≤ rk P w
  | [] => Nat.le_refl _
  | u :: P => by
    have := rk_le h P
    simp only [rk]
    split <;> split <;> omega
theorem rk_lt {z w : Nat} (h : z < w) : ∀ P, z ∈ P → rk P z < rk P w
  | u :: P, hz => by
    have h1 := rk_le (Nat.le_of_lt h) P
    simp only [rk]
    rcases List.mem_cons.1 hz with e | e
    · subst e; simp only [Nat.lt_irrefl, h, ite_true, ite_false]; omega
    · have := rk_lt h P e
      split <;> split <;> omega
theorem rk_length (z : Nat) : ∀ P, rk P z ≤ P.length
  | [] => Nat.le_refl _
  | u :: P => by
    have := rk_length z P
    simp only [rk, List.length_cons]
    split <;> omega
theorem rk_lt_length (z : Nat) : ∀ P, z ∈ P → rk P z < P.length
  | u :: P, hz => by
    simp only [rk, List.length_cons]
    rcases List.mem_cons.1 hz with e | e
    · subst e; have := rk_length z P; simp only [Nat.lt_irrefl, ite_false]; omega
    · have := rk_lt_length z P e
      split <;> omega
theorem blt_eq (a b : Nat) : Nat.blt a b = decide (a < b) := by
  cases h : Nat.blt a b
  · have : ¬ a < b := fun hl => by have := Nat.ble_eq_true_of_le hl; rw [show Nat.blt a b = Nat.ble (a + 1) b from rfl] at h; rw [h] at this; exact Bool.noConfusion this
    simp [this]
  · have : a < b := Nat.le_of_ble_eq_true h
    simp [this]
theorem rk_blt {P : List Nat} {z w : Nat} (hz : z ∈ P) (_ : w ∈ P) : Nat.blt (rk P z) (rk P w) = Nat.blt z w := by
  rw [blt_eq, blt_eq]
  congr 1
  apply propext
  constructor
  · intro h
    rcases Nat.lt_or_ge z w with h1 | h1
    · exact h1
    · have := rk_le h1 P; omega
  · intro h; exact rk_lt h P hz
theorem rk_cyc {P : List Nat} {u v w : Nat} (hu : u ∈ P) (hv : v ∈ P) (hw : w ∈ P) : cyc (rk P u) (rk P v) (rk P w) = cyc u v w := by
  unfold cyc
  rw [rk_blt hu hv, rk_blt hv hw, rk_blt hw hu]
theorem rk_ne {P : List Nat} {z w : Nat} (hz : z ∈ P) (hw : w ∈ P) (h : z ≠ w) : rk P z ≠ rk P w := by
  rcases Nat.lt_or_ge z w with h1 | h1
  · have := rk_lt h1 P hz; omega
  · have := rk_lt (show w < z by omega) P hw; omega

/-! ## Rotations of eight points -/
def rot (r u : Nat) : Nat := Nat.mod (Nat.add u r) 8
def eight : List Nat := [0, 1, 2, 3, 4, 5, 6, 7]
theorem mem_eight {r : Nat} (h : r < 8) : r ∈ eight := by
  have : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 := by omega
  simp [eight, this]
theorem rot_cyc : ∀ r u v w, r < 8 → u < 8 → v < 8 → w < 8 → cyc (rot r u) (rot r v) (rot r w) = cyc u v w := by
  have h : (eight.all fun r => eight.all fun u => eight.all fun v => eight.all fun w => cyc (rot r u) (rot r v) (rot r w) == cyc u v w) = true := by decide +kernel
  intro r u v w hr hu hv hw
  have h1 := List.all_eq_true.1 h r (mem_eight hr)
  have h2 := List.all_eq_true.1 h1 u (mem_eight hu)
  have h3 := List.all_eq_true.1 h2 v (mem_eight hv)
  have h4 := List.all_eq_true.1 h3 w (mem_eight hw)
  exact eq_of_beq h4

def eq3 (A : List Nat) (u v w : Nat) : Bool := Nat.beq u (ent A 0) && (Nat.beq v (ent A 1) && Nat.beq w (ent A 2))
def eq4 (A : List Nat) (u v w z : Nat) : Bool := eq3 A u v w && Nat.beq z (ent A 3)
/-- `u, v, w, z` are the elements of `A` in some order -/
def mt4 (A : List Nat) (u v w z : Nat) : Bool :=
  eq4 A u v w z || (eq4 A u v z w || (eq4 A u w v z || (eq4 A u w z v || (eq4 A u z v w || (eq4 A u z w v || (eq4 A v u w z || (eq4 A v u z w || (eq4 A v w u z || (eq4 A v w z u || (eq4 A v z u w || (eq4 A v z w u || (eq4 A w u v z || (eq4 A w u z v || (eq4 A w v u z || (eq4 A w v z u || (eq4 A w z u v || (eq4 A w z v u || (eq4 A z u v w || (eq4 A z u w v || (eq4 A z v u w || (eq4 A z v w u || (eq4 A z w u v || (eq4 A z w v u)))))))))))))))))))))))
def ne1 (u : Nat) (L : List Nat) : Bool := L.all fun v => !(Nat.beq u v)
theorem ne1_of {u : Nat} {L : List Nat} (h : ∀ v, v ∈ L → u ≠ v) : ne1 u L = true := by
  apply List.all_eq_true.2
  intro v hv
  cases e : Nat.beq u v
  · rfl
  · exact absurd (Nat.eq_of_beq_eq_true e) (h v hv)
/-- every choice of four different points is the first part of one of the ten words, up to a rotation -/
def allGood3 : Bool :=
  eight.all fun r0 => eight.all fun r1 => !(ne1 r1 [r0]) || eight.all fun r2 => !(ne1 r2 [r0, r1]) || eight.all fun r3 => !(ne1 r3 [r0, r1, r2]) ||
    eight.any fun r => ten.any fun w => mt4 (wa w) (rot r r0) (rot r r1) (rot r r2) (rot r r3)
def allGood4 : Bool :=
  ten.all fun w => eight.all fun s0 => !(ne1 s0 (wa w)) || eight.all fun s1 => !(ne1 s1 (s0 :: wa w)) || eight.all fun s2 => !(ne1 s2 (s1 :: s0 :: wa w)) || eight.all fun s3 => !(ne1 s3 (s2 :: s1 :: s0 :: wa w)) ||
    mt4 (wb w) s0 s1 s2 s3
theorem allGood3_true : allGood3 = true := by decide +kernel
theorem allGood4_true : allGood4 = true := by decide +kernel


theorem eq3_spec {A : List Nat} {u v w : Nat} (h : eq3 A u v w = true) : ent A 0 = u ∧ ent A 1 = v ∧ ent A 2 = w := by
  unfold eq3 at h
  simp only [Bool.and_eq_true] at h
  exact ⟨(Nat.eq_of_beq_eq_true h.1).symm, (Nat.eq_of_beq_eq_true h.2.1).symm, (Nat.eq_of_beq_eq_true h.2.2).symm⟩



/-- the names of four vertices can be changed so that their positions are the elements of `A` in this order -/
theorem mt4_spec {κ : Type} (A : List Nat) (p : κ → Nat) (j0 j1 j2 j3 : κ) (h : mt4 A (p j0) (p j1) (p j2) (p j3) = true) :
    ∃ k : Nat → κ, (∀ f : κ → κ → κ → κ → Int, sym4 f j0 j1 j2 j3 = sym4 f (k 0) (k 1) (k 2) (k 3)) ∧ (∀ a, k a = j0 ∨ k a = j1 ∨ k a = j2 ∨ k a = j3) ∧
      ent A 0 = p (k 0) ∧ ent A 1 = p (k 1) ∧ ent A 2 = p (k 2) ∧ ent A 3 = p (k 3) := by
  have key : ∀ k0 k1 k2 k3 : κ, (∀ f : κ → κ → κ → κ → Int, sym4 f j0 j1 j2 j3 = sym4 f k0 k1 k2 k3) → (k0 = j0 ∨ k0 = j1 ∨ k0 = j2 ∨ k0 = j3) → (k1 = j0 ∨ k1 = j1 ∨ k1 = j2 ∨ k1 = j3) →
      (k2 = j0 ∨ k2 = j1 ∨ k2 = j2 ∨ k2 = j3) → (k3 = j0 ∨ k3 = j1 ∨ k3 = j2 ∨ k3 = j3) → eq4 A (p k0) (p k1) (p k2) (p k3) = true →
      ∃ k : Nat → κ, (∀ f : κ → κ → κ → κ → Int, sym4 f j0 j1 j2 j3 = sym4 f (k 0) (k 1) (k 2) (k 3)) ∧ (∀ a, k a = j0 ∨ k a = j1 ∨ k a = j2 ∨ k a = j3) ∧
        ent A 0 = p (k 0) ∧ ent A 1 = p (k 1) ∧ ent A 2 = p (k 2) ∧ ent A 3 = p (k 3) := by
    intro k0 k1 k2 k3 hs m0 m1 m2 m3 he
    unfold eq4 at he
    rw [Bool.and_eq_true] at he
    refine ⟨fun a => match a with | 0 => k0 | 1 => k1 | 2 => k2 | _ => k3, hs, ?_, (eq3_spec he.1).1, (eq3_spec he.1).2.1, (eq3_spec he.1).2.2, (Nat.eq_of_beq_eq_true he.2).symm⟩
    intro a
    match a with
    | 0 => exact m0
    | 1 => exact m1
    | 2 => exact m2
    | n + 3 => exact m3
  unfold mt4 at h
  simp only [Bool.or_eq_true] at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · exact key j0 j1 j2 j3 (fun _ => rfl) (by simp) (by simp) (by simp) (by simp) h
  · exact key j0 j1 j3 j2 (fun f => by simp only [sym4, sym3]; omega) (by simp) (by simp) (by simp) (by simp) h
  · exact key j0 j2 j1 j3 (fun f => by simp only [sym4, sym3]; omega) (by simp) (by simp) (by simp) (by simp) h
  · exact key j0 j2 j3 j1 (fun f => by simp only [sym4, sym3]; omega) (by simp) (by simp) (by simp) (by simp) h
  · exact key j0 j3 j1 j2 (fun f => by simp only [sym4, sym3]; omega) (by simp) (by simp) (by simp) (by simp) h
  · exact key j0 j3 j2 j1 (fun f => by simp only [sym4, sym3]; omega) (by simp) (by simp) (by simp) (by simp) h
  · exact key j1 j0 j2 j3 (fun f => by simp only [sym4, sym3]; omega) (by simp) (by simp) (by simp) (by simp) h
  · exact key j1 j0 j3 j2 (fun f => by simp only [sym4, sym3]; omega) (by simp) (by simp) (by simp) (by simp) h
  · exact key j1 j2 j0 j3 (fun f => by simp only [sym4, sym3]; omega) (by simp) (by simp) (by simp) (by simp) h
  · exact key j1 j2 j3 j0 (fun f => by simp only [sym4, sym3]; omega) (by simp) (by simp) (by simp) (by simp) h
  · exact key j1 j3 j0 j2 (fun f => by simp only [sym4, sym3]; omega) (by simp) (by simp) (by simp) (by simp) h
  · exact key j1 j3 j2 j0 (fun f => by simp only [sym4, sym3]; omega) (by simp) (by simp) (by simp) (by simp) h
  · exact key j2 j0 j1 j3 (fun f => by simp only [sym4, sym3]; omega) (by simp) (by simp) (by simp) (by simp) h
  · exact key j2 j0 j3 j1 (fun f => by simp only [sym4, sym3]; omega) (by simp) (by simp) (by simp) (by simp) h
  · exact key j2 j1 j0 j3 (fun f => by simp only [sym4, sym3]; omega) (by simp) (by simp) (by simp) (by simp) h
  · exact key j2 j1 j3 j0 (fun f => by simp only [sym4, sym3]; omega) (by simp) (by simp) (by simp) (by simp) h
  · exact key j2 j3 j0 j1 (fun f => by simp only [sym4, sym3]; omega) (by simp) (by simp) (by simp) (by simp) h
  · exact key j2 j3 j1 j0 (fun f => by simp only [sym4, sym3]; omega) (by simp) (by simp) (by simp) (by simp) h
  · exact key j3 j0 j1 j2 (fun f => by simp only [sym4, sym3]; omega) (by simp) (by simp) (by simp) (by simp) h
  · exact key j3 j0 j2 j1 (fun f => by simp only [sym4, sym3]; omega) (by simp) (by simp) (by simp) (by simp) h
  · exact key j3 j1 j0 j2 (fun f => by simp only [sym4, sym3]; omega) (by simp) (by simp) (by simp) (by simp) h
  · exact key j3 j1 j2 j0 (fun f => by simp only [sym4, sym3]; omega) (by simp) (by simp) (by simp) (by simp) h
  · exact key j3 j2 j0 j1 (fun f => by simp only [sym4, sym3]; omega) (by simp) (by simp) (by simp) (by simp) h
  · exact key j3 j2 j1 j0 (fun f => by simp only [sym4, sym3]; omega) (by simp) (by simp) (by simp) (by simp) h

/-- The inequality for four and four vertices with different positions. -/
theorem distinct (C : Cert) (k : Nat) (hC : certOK C k) {ι κ : Type} (x : ι → Nat) (y : κ → Nat) (c : ι → κ → Nat) (hc : ∀ i j, c i j < k) (hxy : ∀ i j, x i ≠ y j) (i0 i1 i2 i3 : ι) (j0 j1 j2 j3 : κ)
    (h1 : x i1 ≠ x i0) (h2 : x i2 ≠ x i0 ∧ x i2 ≠ x i1) (h2' : x i3 ≠ x i0 ∧ x i3 ≠ x i1 ∧ x i3 ≠ x i2) (h3 : y j1 ≠ y j0) (h4 : y j2 ≠ y j0 ∧ y j2 ≠ y j1) (h5 : y j3 ≠ y j0 ∧ y j3 ≠ y j1 ∧ y j3 ≠ y j2) : 576 * (C.B : Int) ≤ sym (G C x y c k) i0 i1 i2 i3 j0 j1 j2 j3 := by
  let P : List Nat := [x i0, x i1, x i2, x i3, y j0, y j1, y j2, y j3]
  have m0 : x i0 ∈ P := by simp [P]
  have m1 : x i1 ∈ P := by simp [P]
  have m2 : x i2 ∈ P := by simp [P]
  have m3 : x i3 ∈ P := by simp [P]
  have n0 : y j0 ∈ P := by simp [P]
  have n1 : y j1 ∈ P := by simp [P]
  have n2 : y j2 ∈ P := by simp [P]
  have n3 : y j3 ∈ P := by simp [P]
  have lt : ∀ z, z ∈ P → rk P z < 8 := fun z hz => rk_lt_length z P hz
  have g := allGood3_true
  unfold allGood3 at g
  have g0 := List.all_eq_true.1 g _ (mem_eight (lt _ m0))
  have g1 := List.all_eq_true.1 g0 _ (mem_eight (lt _ m1))
  rw [ne1_of (by simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro v rfl; exact rk_ne m1 m0 h1), Bool.not_true, Bool.false_or] at g1
  have g2 := List.all_eq_true.1 g1 _ (mem_eight (lt _ m2))
  rw [ne1_of (by simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro v (rfl | rfl) <;> first | exact rk_ne m2 m0 h2.1 | exact rk_ne m2 m1 h2.2), Bool.not_true, Bool.false_or] at g2
  have g3 := List.all_eq_true.1 g2 _ (mem_eight (lt _ m3))
  rw [ne1_of (by simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro v (rfl | rfl | rfl) <;> first | exact rk_ne m3 m0 h2'.1 | exact rk_ne m3 m1 h2'.2.1 | exact rk_ne m3 m2 h2'.2.2), Bool.not_true, Bool.false_or] at g3
  obtain ⟨r, hr, g⟩ := List.any_eq_true.1 g3
  obtain ⟨w, hw, g⟩ := List.any_eq_true.1 g
  have hr8 : r < 8 := by
    simp only [eight, List.mem_cons, List.not_mem_nil, or_false] at hr; omega
  let φ : Nat → Nat := fun z => rot r (rk P z)
  have hφ : ∀ u v w, u ∈ P → v ∈ P → w ∈ P → cyc (φ u) (φ v) (φ w) = cyc u v w := by
    intro u v w hu hv hw
    show cyc (rot r (rk P u)) (rot r (rk P v)) (rot r (rk P w)) = _
    rw [rot_cyc r _ _ _ hr8 (lt u hu) (lt v hv) (lt w hw), rk_cyc hu hv hw]
  have hinj : ∀ u v, u ∈ P → v ∈ P → u ≠ v → φ u ≠ φ v := by
    intro u v hu hv huv
    have k := rk_ne hu hv huv
    have l1 := lt u hu
    have l2 := lt v hv
    show (rk P u + r) % 8 ≠ (rk P v + r) % 8
    omega
  have hlt : ∀ u, φ u < 8 := fun u => Nat.mod_lt _ (by decide)
  obtain ⟨u, ks, km, k0, k1, k2, k3⟩ := mt4_spec (wa w) (fun i => φ (x i)) i0 i1 i2 i3 g
  have kP : ∀ a, x (u a) ∈ P := by
    intro a
    rcases km a with e | e | e | e <;> rw [e] <;> assumption
  have hwa : ∀ v, v ∈ wa w → ∃ a, v = φ (x (u a)) := by
    intro v hv
    have hl : wa w = [ent (wa w) 0, ent (wa w) 1, ent (wa w) 2, ent (wa w) 3] := by
      simp only [ten, List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    rw [hl, k0, k1, k2, k3] at hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩
    · exact ⟨3, rfl⟩
  have hna : ∀ j, y j ∈ P → ∀ v, v ∈ wa w → φ (y j) ≠ v := by
    intro j hj v hv
    obtain ⟨a, rfl⟩ := hwa v hv
    exact hinj _ _ hj (kP a) (hxy _ _).symm
  have g4 := allGood4_true
  unfold allGood4 at g4
  have f0 := List.all_eq_true.1 g4 w hw
  have f1 := List.all_eq_true.1 f0 (φ (y j0)) (mem_eight (hlt _))
  rw [ne1_of (hna j0 n0), Bool.not_true, Bool.false_or] at f1
  have f2 := List.all_eq_true.1 f1 (φ (y j1)) (mem_eight (hlt _))
  rw [ne1_of (by
    intro v hv
    rcases List.mem_cons.1 hv with rfl | hv
    · exact hinj _ _ n1 n0 h3
    · exact hna j1 n1 v hv), Bool.not_true, Bool.false_or] at f2
  have f3 := List.all_eq_true.1 f2 (φ (y j2)) (mem_eight (hlt _))
  rw [ne1_of (by
    intro v hv
    rcases List.mem_cons.1 hv with rfl | hv
    · exact hinj _ _ n2 n1 h4.2
    · rcases List.mem_cons.1 hv with rfl | hv
      · exact hinj _ _ n2 n0 h4.1
      · exact hna j2 n2 v hv), Bool.not_true, Bool.false_or] at f3
  have f4 := List.all_eq_true.1 f3 (φ (y j3)) (mem_eight (hlt _))
  rw [ne1_of (by
    intro v hv
    rcases List.mem_cons.1 hv with rfl | hv
    · exact hinj _ _ n3 n2 h5.2.2
    · rcases List.mem_cons.1 hv with rfl | hv
      · exact hinj _ _ n3 n1 h5.2.1
      · rcases List.mem_cons.1 hv with rfl | hv
        · exact hinj _ _ n3 n0 h5.1
        · exact hna j3 n3 v hv), Bool.not_true, Bool.false_or] at f4
  obtain ⟨l, ls, lm, l0, l1, l2, l3⟩ := mt4_spec (wb w) (fun j => φ (y j)) j0 j1 j2 j3 f4
  have lP : ∀ a, y (l a) ∈ P := by
    intro a
    rcases lm a with e | e | e | e <;> rw [e] <;> assumption
  have e1 : sym (G C x y c k) i0 i1 i2 i3 j0 j1 j2 j3 = sym (G C x y c k) (u 0) (u 1) (u 2) (u 3) (l 0) (l 1) (l 2) (l 3) := by
    unfold sym
    rw [ks]
    exact sym4_ext (fun a b d e => ls _) _ _ _ _
  have e2 : sym (G C x y c k) (u 0) (u 1) (u 2) (u 3) (l 0) (l 1) (l 2) (l 3) = sym (G C (fun a => x (u a)) (fun b => y (l b)) (fun a b => c (u a) (l b)) k) 0 1 2 3 0 1 2 3 := rfl
  have e3 : sym (G C (ent (wa w)) (ent (wb w)) (fun a b => c (u a) (l b)) k) 0 1 2 3 0 1 2 3 = sym (G C (fun a => x (u a)) (fun b => y (l b)) (fun a b => c (u a) (l b)) k) 0 1 2 3 0 1 2 3 := by
    unfold sym
    refine sym4_congr (P := fun a => x (u a) ∈ P ∧ ent (wa w) a = φ (x (u a))) ?_ ⟨kP 0, k0⟩ ⟨kP 1, k1⟩ ⟨kP 2, k2⟩ ⟨kP 3, k3⟩
    intro a0 a1 a2 a3 h0 h1 h2 h3
    refine sym4_congr (P := fun b => y (l b) ∈ P ∧ ent (wb w) b = φ (y (l b))) ?_ ⟨lP 0, l0⟩ ⟨lP 1, l1⟩ ⟨lP 2, l2⟩ ⟨lP 3, l3⟩
    intro b0 b1 b2 b3 g0 g1 g2 g3
    exact lsum_ext (fun q => F_cyc C (fun z => z ∈ P) φ hφ (fun a => x (u a)) (fun b => y (l b)) (ent (wa w)) (ent (wb w)) _ _ _ _ _ _ _ _ _ h0.1 h1.1 h2.1 h3.1 g0.1 g1.1 g2.1 g3.1 h0.2 h1.2 h2.2 h3.2 g0.2 g1.2 g2.2 g3.2) _
  rw [e1, e2, ← e3]
  exact word_pages C k hC hw _ fun a b => hc _ _
end BookCrossing.OnePage
