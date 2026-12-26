import BookCrossing.Near.Rot
import BookCrossing.Value.SmallA
/-!
# The mirror image of a drawing, and a drawing with the two parts exchanged

Both operations keep everything that we know about a drawing close to the normal drawing (`Coarse`).
-/
namespace BookCrossing.Stable
open BookCrossing BookCrossing.Num BookCrossing.Flag

theorem count_congr {n : Nat} {p q : Fin n → Prop} [DecidablePred p] [DecidablePred q] (h : ∀ i, p i ↔ q i) : count p = count q := by
  unfold count
  refine sumFin_congr fun i => ?_
  by_cases g : p i
  · rw [ite_eq_left g, ite_eq_left ((h i).1 g)]
  · rw [ite_eq_right g, ite_eq_right fun e => g ((h i).2 e)]
theorem count_none {n : Nat} {p : Fin n → Prop} [DecidablePred p] (h : ∀ i, ¬ p i) : count p = 0 := by
  have e : count p = count fun _ : Fin n => False := count_congr fun i => ⟨fun g => h i g, fun g => g.elim⟩
  rw [e]
  have := count_su (fun _ : Fin n => False) (fun _ => false) fun _ => ⟨fun g => Bool.noConfusion g, fun g => g.elim⟩
  rw [su_zero (F := fun _ : Fin n => bi false) fun _ => rfl] at this
  omega
theorem bool_congr {p q : Bool} (h : p = true ↔ q = true) : p = q := Bool.eq_iff_iff.2 h

/-- the same number of crossings, if all pairs of chords cross as before -/
theorem crossings_same {m n : Nat} {D D' : BookDrawing m n 3} (hp : ∀ i j p q, D'.page i p = D'.page j q ↔ D.page i p = D.page j q)
    (ha : ∀ i j p q, Alternate (D'.a i) (D'.b p) (D'.a j) (D'.b q) ↔ Alternate (D.a i) (D.b p) (D.a j) (D.b q)) : crossings D' = crossings D := by
  unfold crossings
  refine sumFin_congr fun p => sumFin_congr fun q => ?_
  by_cases h : p < q
  · simp only [h, ite_true]
    refine sumFin_congr fun i => sumFin_congr fun j => ?_
    have e : (D'.page i p = D'.page j q ∧ Alternate (D'.a i) (D'.b p) (D'.a j) (D'.b q)) ↔ (D.page i p = D.page j q ∧ Alternate (D.a i) (D.b p) (D.a j) (D.b q)) := and_congr (hp i j p q) (ha i j p q)
    simp only [e]
  · simp only [h, ite_false]

section
variable {m n L a b k : Nat} {M0 : Int} {D : BookDrawing m n 3} {sb : Fin n → Nat} {sa : Fin m → Nat}

/-! ## Mirror image -/
def mir (D : BookDrawing m n 3) : BookDrawing m n 3 where
  a s := Struct.big D - D.a s
  b v := Struct.big D - D.b v
  a_inj i j h := D.a_inj i j (by have := Struct.a_lt_big D i; have := Struct.a_lt_big D j; omega)
  b_inj i j h := D.b_inj i j (by have := Struct.b_lt_big D i; have := Struct.b_lt_big D j; omega)
  ab i p h := D.ab i p (by have := Struct.a_lt_big D i; have := Struct.b_lt_big D p; omega)
  page s v := ⟨2 - (D.page s v).val, by omega⟩
theorem crossings_mir : crossings (mir D) = crossings D := by
  refine crossings_same (fun i j p q => ?_) fun i j p q => ?_
  · have h1 := (D.page i p).isLt
    have h2 := (D.page j q).isLt
    show (⟨2 - (D.page i p).val, _⟩ : Fin 3) = ⟨2 - (D.page j q).val, _⟩ ↔ _
    rw [Fin.mk.injEq, Fin.ext_iff]; omega
  · have h1 := Struct.a_lt_big D i
    have h2 := Struct.a_lt_big D j
    have h3 := Struct.b_lt_big D p
    have h4 := Struct.b_lt_big D q
    show Alternate (Struct.big D - D.a i) (Struct.big D - D.b p) (Struct.big D - D.a j) (Struct.big D - D.b q) ↔ _
    unfold Alternate; omega

section
variable (h : NearAny L a b D sb sa)
include h
theorem mir_gb (v : Fin n) : gb (fun v => 6 - sb v) v = (3 - gb sb v) % 3 := by have := h.rb v; show (6 - sb v) / 2 % 3 = (3 - sb v / 2 % 3) % 3; omega
theorem mir_ga (s : Fin m) : ga (fun s => 6 - sa s) s = 2 - ga sa s := by have := h.ra s; show (6 - sa s) / 2 = 2 - sa s / 2; omega
theorem mir_off (v : Fin n) (s : Fin m) : off (mir D) (fun v => 6 - sb v) (fun s => 6 - sa s) v s = (3 - off D sb sa v s) % 3 := by
  have h1 := (D.page s v).isLt
  have h2 := gb_lt sb v
  have h3 := h.ga_lt s
  have h4 := mir_gb h v
  have h5 := mir_ga h s
  show ((2 - (D.page s v).val) + 6 - gb (fun v => 6 - sb v) v - ga (fun s => 6 - sa s) s) % 3 = _
  unfold off
  rw [h4, h5]
  generalize (D.page s v).val = x at *
  generalize gb sb v = y at *
  generalize ga sa s = z at *
  omega
theorem mir_off0 (v : Fin n) (s : Fin m) : off (mir D) (fun v => 6 - sb v) (fun s => 6 - sa s) v s ≠ 0 ↔ off D sb sa v s ≠ 0 := by
  have := off_lt D sb sa v s
  rw [mir_off h]; omega
theorem mir_lb (v w : Fin n) : lb (mir D) (fun v => 6 - sb v) v w ↔ lb D sb w v := by
  have h1 := h.rb v
  have h2 := h.rb w
  have h3 := Struct.b_lt_big D v
  have h4 := Struct.b_lt_big D w
  show 6 - sb v = 6 - sb w ∧ Struct.big D - D.b v < Struct.big D - D.b w ∨ 6 - sb v = 6 ∧ 6 - sb w = 0 ↔ sb w = sb v ∧ D.b w < D.b v ∨ sb w = 6 ∧ sb v = 0
  omega
theorem mir_la (s t : Fin m) : la (mir D) (fun s => 6 - sa s) s t ↔ la D sa t s := by
  have h1 := h.ra s
  have h2 := h.ra t
  have h3 := Struct.a_lt_big D s
  have h4 := Struct.a_lt_big D t
  show 6 - sa s = 6 - sa t ∧ Struct.big D - D.a s < Struct.big D - D.a t ↔ sa t = sa s ∧ D.a t < D.a s
  omega
theorem mir_inv (v : Fin n) (s : Fin m) : inv (mir D) (fun v => 6 - sb v) (fun s => 6 - sa s) v s ↔ inv D sb sa v s := by
  have h1 := h.rb v
  have h2 := h.ra s
  have h3 := Struct.b_lt_big D v
  have h4 := Struct.a_lt_big D s
  show 6 - sa s = 6 - sb v + 1 ∧ Struct.big D - D.a s < Struct.big D - D.b v ∨ 6 - sb v = 6 - sa s + 1 ∧ Struct.big D - D.b v < Struct.big D - D.a s ↔ sa s = sb v + 1 ∧ D.a s < D.b v ∨ sb v = sa s + 1 ∧ D.b v < D.a s
  omega

theorem NearAny.mir : NearAny L a b (mir D) (fun v => 6 - sb v) (fun s => 6 - sa s) where
  rb v := by have := h.rb v; omega
  ra s := by have := h.ra s; omega
  obb v w g := by
    have g : 6 - sb v + 2 ≤ 6 - sb w := g
    have := h.obb w v (by have := h.rb v; omega)
    have := Struct.b_lt_big D v
    show Struct.big D - D.b v < Struct.big D - D.b w
    omega
  oaa s t g := by
    have g : 6 - sa s + 2 ≤ 6 - sa t := g
    have := h.oaa t s (by have := h.ra s; omega)
    have := Struct.a_lt_big D s
    show Struct.big D - D.a s < Struct.big D - D.a t
    omega
  oba v s g := by
    have g : 6 - sb v + 2 ≤ 6 - sa s := g
    have := h.oab v s (by have := h.rb v; omega)
    have := Struct.b_lt_big D v
    show Struct.big D - D.b v < Struct.big D - D.a s
    omega
  oab v s g := by
    have g : 6 - sa s + 2 ≤ 6 - sb v := g
    have := h.oba v s (by have := h.ra s; omega)
    have := Struct.a_lt_big D s
    show Struct.big D - D.a s < Struct.big D - D.b v
    omega
  sizea i hi := by
    rw [count_congr fun s => (by rw [mir_ga h s]; have := h.ga_lt s; omega : ga (fun s => 6 - sa s) s = i ↔ ga sa s = 2 - i)]
    exact h.sizea _ (by omega)
  sizeb j hj := by
    rw [count_congr fun v => (by rw [mir_gb h v]; have := gb_lt sb v; omega : gb (fun v => 6 - sb v) v = j ↔ gb sb v = (3 - j) % 3)]
    exact h.sizeb _ (by omega)
  oppb v := by
    rw [count_congr fun s => and_congr (by rw [mir_ga h s, mir_gb h v]; have := h.ga_lt s; have := gb_lt sb v; omega : ga (fun s => 6 - sa s) s = (gb (fun v => 6 - sb v) v + 1) % 3 ↔ ga sa s = (gb sb v + 1) % 3) (mir_off0 h v s)]
    exact h.oppb v
  oppa s := by
    rw [count_congr fun v => and_congr (by rw [mir_ga h s, mir_gb h v]; have := h.ga_lt s; have := gb_lt sb v; omega : ga (fun s => 6 - sa s) s = (gb (fun v => 6 - sb v) v + 1) % 3 ↔ ga sa s = (gb sb v + 1) % 3) (mir_off0 h v s)]
    exact h.oppa s
  rightb v g := by
    rw [count_congr fun w => mir_lb h v w] at g
    rw [count_congr fun s => and_congr (by rw [mir_ga h s, mir_gb h v]; have := h.ga_lt s; have := gb_lt sb v; omega : ga (fun s => 6 - sa s) s = gb (fun v => 6 - sb v) v ↔ ga sa s = (gb sb v + 2) % 3) (mir_off0 h v s)]
    exact h.leftb v g
  leftb v g := by
    rw [count_congr fun w => mir_lb h w v] at g
    rw [count_congr fun s => and_congr (by rw [mir_ga h s, mir_gb h v]; have := h.ga_lt s; have := gb_lt sb v; omega : ga (fun s => 6 - sa s) s = (gb (fun v => 6 - sb v) v + 2) % 3 ↔ ga sa s = gb sb v) (mir_off0 h v s)]
    exact h.rightb v g
  righta s g := by
    rw [count_congr fun w => mir_la h s w] at g
    rw [count_congr fun v => and_congr (by rw [mir_ga h s, mir_gb h v]; have := h.ga_lt s; have := gb_lt sb v; omega : gb (fun v => 6 - sb v) v = (ga (fun s => 6 - sa s) s + 1) % 3 ↔ gb sb v = ga sa s) (mir_off0 h v s)]
    exact h.lefta s g
  lefta s g := by
    rw [count_congr fun w => mir_la h w s] at g
    rw [count_congr fun v => and_congr (by rw [mir_ga h s, mir_gb h v]; have := h.ga_lt s; have := gb_lt sb v; omega : gb (fun v => 6 - sb v) v = ga (fun s => 6 - sa s) s ↔ gb sb v = (ga sa s + 1) % 3) (mir_off0 h v s)]
    exact h.righta s g
  total := by
    rw [sumFin_congr fun v => count_congr fun s => mir_off0 h v s]
    exact h.total
  invb v := by rw [count_congr fun s => mir_inv h v s]; exact h.invb v
  inva s := by rw [count_congr fun v => mir_inv h v s]; exact h.inva s

theorem mir_gsb {j : Nat} (hj : j < 3) : gs (gb fun v => 6 - sb v) j = gs (gb sb) ((3 - j) % 3) :=
  su_congr fun v => congrArg bi (bool_congr (by rw [beq_iff, beq_iff, mir_gb h v]; have := gb_lt sb v; omega))
theorem mir_gsa {i : Nat} (hi : i < 3) : gs (ga fun s => 6 - sa s) i = gs (ga sa) (2 - i) :=
  su_congr fun s => congrArg bi (bool_congr (by rw [beq_iff, beq_iff, mir_ga h s]; have := h.ga_lt s; omega))
theorem mir_mm : MM (mir D) (fun v => 6 - sb v) (fun s => 6 - sa s) = MM D sb sa :=
  su_congr fun v => su_congr fun s => congrArg bi (bool_congr (by
    unfold OP
    rw [Bool.and_eq_true, Bool.and_eq_true, beq_iff, beq_iff, not_beq_iff, not_beq_iff]
    refine and_congr ?_ (mir_off0 h v s)
    show ga (fun s => 6 - sa s) s = (gb (fun v => 6 - sb v) v + 1) % 3 ↔ ga sa s = (gb sb v + 1) % 3
    rw [mir_ga h s, mir_gb h v]; have := h.ga_lt s; have := gb_lt sb v; omega))
end

theorem Coarse.mir (h : Coarse L a b k M0 D sb sa) : Coarse L a b k M0 (mir D) (fun v => 6 - sb v) (fun s => 6 - sa s) where
  near := h.near.mir
  hk := h.hk
  hL := h.hL
  hm := h.hm
  hn := h.hn
  ha := h.ha
  hb := h.hb
  xa := by
    have := h.xa
    unfold excess dev at this ⊢
    rw [mir_gsa h.near (by decide : 0 < 3), mir_gsa h.near (by decide : 1 < 3), mir_gsa h.near (by decide : 2 < 3)]
    show pos (gs (ga sa) 2 - a) + pos (gs (ga sa) 1 - a) + pos (gs (ga sa) 0 - a) = 0
    omega
  xb := by
    have := h.xb
    unfold excess dev at this ⊢
    rw [mir_gsb h.near (by decide : 0 < 3), mir_gsb h.near (by decide : 1 < 3), mir_gsb h.near (by decide : 2 < 3)]
    show pos (gs (gb sb) 0 - b) + pos (gs (gb sb) 2 - b) + pos (gs (gb sb) 1 - b) = 0
    omega
  hI q p := Bool.eq_false_iff.2 fun e => by
    have := (IV_iff q p).2 ((mir_inv h.near q p).1 ((IV_iff q p).1 e))
    rw [h.hI] at this; exact Bool.noConfusion this
  hM := by rw [mir_mm h.near]; exact h.hM
  a0 := h.a0
  b0 := h.b0
  r1 := h.r1
  r2 := h.r2
  r1' := h.r1'
  r2' := h.r2'

/-! ## The two parts exchanged -/
/-- the line begins at the end of the part of `B₀` on the right -/
def tur0 (D : BookDrawing m n 3) (sb : Fin n → Nat) : BookDrawing m n 3 where
  a := D.a
  b v := if sb v = 0 then D.b v + Struct.big D else D.b v
  a_inj := D.a_inj
  b_inj i j h := D.b_inj i j (by have := Struct.b_lt_big D i; have := Struct.b_lt_big D j; split at h <;> split at h <;> omega)
  ab i p h := D.ab i p (by have := Struct.a_lt_big D i; split at h <;> omega)
  page s v := ⟨((D.page s v).val + 2) % 3, Nat.mod_lt _ (by decide)⟩
def tur (D : BookDrawing m n 3) (sb : Fin n → Nat) : BookDrawing n m 3 := other (tur0 D sb)
/-- the sections after the exchange -/
def tsa (sb : Fin n → Nat) (v : Fin n) : Nat := if sb v = 0 then 5 else sb v - 1

section
variable (h : NearAny L a b D sb sa) (hI : ∀ q p, IV D sb sa q p = false)
include h hI
omit h in
theorem no_inv (v : Fin n) (s : Fin m) : ¬ inv D sb sa v s := fun g => by
  have := (IV_iff v s).2 g
  rw [hI] at this; exact Bool.noConfusion this
theorem first_b (v : Fin n) (s : Fin m) (g : sb v = 0) : D.b v < D.a s := by
  have h1 := h.ra s
  have h2 := no_inv hI v s
  have h3 := h.oba v s
  have h4 := D.ab s v
  unfold inv at h2
  omega
theorem crossings_tur : crossings (tur D sb) = crossings D := by
  show crossings (other (tur0 D sb)) = _
  rw [crossings_other]
  refine crossings_same (fun i j p q => ?_) fun i j p q => ?_
  · have h1 := (D.page i p).isLt
    have h2 := (D.page j q).isLt
    show (⟨((D.page i p).val + 2) % 3, _⟩ : Fin 3) = ⟨((D.page j q).val + 2) % 3, _⟩ ↔ _
    rw [Fin.mk.injEq, Fin.ext_iff]; omega
  · have h1 := Struct.a_lt_big D i
    have h2 := Struct.a_lt_big D j
    have h3 := Struct.b_lt_big D p
    have h4 := Struct.b_lt_big D q
    have g1 := first_b h hI p i
    have g2 := first_b h hI p j
    have g3 := first_b h hI q i
    have g4 := first_b h hI q j
    have g5 : sb p = 0 → sb q ≠ 0 → D.b p < D.b q := fun e1 e2 => h.obb p q (by have := h.rb q; omega)
    have g6 : sb q = 0 → sb p ≠ 0 → D.b q < D.b p := fun e1 e2 => h.obb q p (by have := h.rb p; omega)
    show Alternate (D.a i) (if sb p = 0 then D.b p + Struct.big D else D.b p) (D.a j) (if sb q = 0 then D.b q + Struct.big D else D.b q) ↔ _
    unfold Alternate
    split <;> split <;> omega

omit hI in
theorem tur_gb (s : Fin m) : gb (fun s => sa s - 1) s = ga sa s := by have := h.ra s; show (sa s - 1) / 2 % 3 = sa s / 2; omega
omit hI in
theorem tur_ga (v : Fin n) : ga (tsa sb) v = (gb sb v + 2) % 3 := by have := h.rb v; unfold gb ga tsa; split <;> omega
omit hI in
theorem tur_off (s : Fin m) (v : Fin n) : off (tur D sb) (fun s => sa s - 1) (tsa sb) s v = off D sb sa v s := by
  have h1 := (D.page s v).isLt
  have h2 := gb_lt sb v
  have h3 := h.ga_lt s
  have h4 := tur_gb h s
  have h5 := tur_ga h v
  show (((D.page s v).val + 2) % 3 + 6 - gb (fun s => sa s - 1) s - ga (tsa sb) v) % 3 = _
  unfold off
  rw [h4, h5]
  generalize (D.page s v).val = x at *
  generalize gb sb v = y at *
  generalize ga sa s = z at *
  omega
omit hI in
theorem tur_lb (s t : Fin m) : lb (tur D sb) (fun s => sa s - 1) s t ↔ la D sa s t := by
  have h1 := h.ra s
  have h2 := h.ra t
  show sa s - 1 = sa t - 1 ∧ D.a s < D.a t ∨ sa s - 1 = 6 ∧ sa t - 1 = 0 ↔ sa s = sa t ∧ D.a s < D.a t
  omega
omit hI in
theorem tur_la (v w : Fin n) : la (tur D sb) (tsa sb) v w ↔ lb D sb v w := by
  have h1 := h.rb v
  have h2 := h.rb w
  have h3 := Struct.b_lt_big D v
  have h4 := Struct.b_lt_big D w
  show (if sb v = 0 then 5 else sb v - 1) = (if sb w = 0 then 5 else sb w - 1) ∧ (if sb v = 0 then D.b v + Struct.big D else D.b v) < (if sb w = 0 then D.b w + Struct.big D else D.b w) ↔
    sb v = sb w ∧ D.b v < D.b w ∨ sb v = 6 ∧ sb w = 0
  split <;> split <;> omega
theorem tur_inv (s : Fin m) (v : Fin n) : ¬ inv (tur D sb) (fun s => sa s - 1) (tsa sb) s v := by
  have h1 := h.rb v
  have h2 := h.ra s
  have h3 := Struct.b_lt_big D v
  have h4 := Struct.a_lt_big D s
  have h5 := no_inv hI v s
  unfold inv at h5
  show ¬ ((if sb v = 0 then 5 else sb v - 1) = sa s - 1 + 1 ∧ (if sb v = 0 then D.b v + Struct.big D else D.b v) < D.a s ∨ sa s - 1 = (if sb v = 0 then 5 else sb v - 1) + 1 ∧ D.a s < (if sb v = 0 then D.b v + Struct.big D else D.b v))
  split <;> omega

theorem NearAny.tur : NearAny L b a (tur D sb) (fun s => sa s - 1) (tsa sb) where
  rb s := by have := h.ra s; omega
  ra v := by have := h.rb v; unfold tsa; split <;> omega
  obb s t g := h.oaa s t (by have g : sa s - 1 + 2 ≤ sa t - 1 := g; have := h.ra s; omega)
  oaa v w g := by
    have h1 := h.rb v
    have h2 := h.rb w
    have h3 := Struct.b_lt_big D v
    have h5 := h.obb v w
    unfold tsa at g
    show (if sb v = 0 then D.b v + Struct.big D else D.b v) < (if sb w = 0 then D.b w + Struct.big D else D.b w)
    split <;> split <;> split at g <;> omega
  oba s v g := by
    have h1 := h.rb v
    have h2 := h.ra s
    have h3 := Struct.a_lt_big D s
    have h5 := h.oab v s
    have g : sa s - 1 + 2 ≤ tsa sb v := g
    unfold tsa at g
    show D.a s < (if sb v = 0 then D.b v + Struct.big D else D.b v)
    split <;> split at g <;> omega
  oab s v g := by
    have h1 := h.rb v
    have h2 := h.ra s
    have h5 := h.oba v s
    have g : tsa sb v + 2 ≤ sa s - 1 := g
    unfold tsa at g
    show (if sb v = 0 then D.b v + Struct.big D else D.b v) < D.a s
    split <;> split at g <;> omega
  sizea i hi := by
    rw [count_congr fun v => (by rw [tur_ga h v]; have := gb_lt sb v; omega : ga (tsa sb) v = i ↔ gb sb v = (i + 1) % 3)]
    exact h.sizeb _ (by omega)
  sizeb j hj := by
    rw [count_congr fun s => (by rw [tur_gb h s] : gb (fun s => sa s - 1) s = j ↔ ga sa s = j)]
    exact h.sizea _ hj
  oppb s := by
    rw [count_congr fun v => and_congr (by rw [tur_ga h v, tur_gb h s]; have := h.ga_lt s; have := gb_lt sb v; omega : ga (tsa sb) v = (gb (fun s => sa s - 1) s + 1) % 3 ↔ ga sa s = (gb sb v + 1) % 3) (by rw [tur_off h s v] : off (BookCrossing.Stable.tur D sb) (fun s => sa s - 1) (tsa sb) s v ≠ 0 ↔ off D sb sa v s ≠ 0)]
    exact h.oppa s
  oppa v := by
    rw [count_congr fun s => and_congr (by rw [tur_ga h v, tur_gb h s]; have := h.ga_lt s; have := gb_lt sb v; omega : ga (tsa sb) v = (gb (fun s => sa s - 1) s + 1) % 3 ↔ ga sa s = (gb sb v + 1) % 3) (by rw [tur_off h s v] : off (BookCrossing.Stable.tur D sb) (fun s => sa s - 1) (tsa sb) s v ≠ 0 ↔ off D sb sa v s ≠ 0)]
    exact h.oppb v
  rightb s g := by
    rw [count_congr fun t => tur_lb h s t] at g
    rw [count_congr fun v => and_congr (by rw [tur_ga h v, tur_gb h s]; have := h.ga_lt s; have := gb_lt sb v; omega : ga (tsa sb) v = gb (fun s => sa s - 1) s ↔ gb sb v = (ga sa s + 1) % 3) (by rw [tur_off h s v] : off (BookCrossing.Stable.tur D sb) (fun s => sa s - 1) (tsa sb) s v ≠ 0 ↔ off D sb sa v s ≠ 0)]
    exact h.righta s g
  leftb s g := by
    rw [count_congr fun t => tur_lb h t s] at g
    rw [count_congr fun v => and_congr (by rw [tur_ga h v, tur_gb h s]; have := h.ga_lt s; have := gb_lt sb v; omega : ga (tsa sb) v = (gb (fun s => sa s - 1) s + 2) % 3 ↔ gb sb v = ga sa s) (by rw [tur_off h s v] : off (BookCrossing.Stable.tur D sb) (fun s => sa s - 1) (tsa sb) s v ≠ 0 ↔ off D sb sa v s ≠ 0)]
    exact h.lefta s g
  righta v g := by
    rw [count_congr fun w => tur_la h v w] at g
    rw [count_congr fun s => and_congr (by rw [tur_ga h v, tur_gb h s]; have := h.ga_lt s; have := gb_lt sb v; omega : gb (fun s => sa s - 1) s = (ga (tsa sb) v + 1) % 3 ↔ ga sa s = gb sb v) (by rw [tur_off h s v] : off (BookCrossing.Stable.tur D sb) (fun s => sa s - 1) (tsa sb) s v ≠ 0 ↔ off D sb sa v s ≠ 0)]
    exact h.rightb v g
  lefta v g := by
    rw [count_congr fun w => tur_la h w v] at g
    rw [count_congr fun s => and_congr (by rw [tur_ga h v, tur_gb h s] : gb (fun s => sa s - 1) s = ga (tsa sb) v ↔ ga sa s = (gb sb v + 2) % 3) (by rw [tur_off h s v] : off (BookCrossing.Stable.tur D sb) (fun s => sa s - 1) (tsa sb) s v ≠ 0 ↔ off D sb sa v s ≠ 0)]
    exact h.leftb v g
  total := by
    have e : (sumFin m fun s => count fun v => off (BookCrossing.Stable.tur D sb) (fun s => sa s - 1) (tsa sb) s v ≠ 0) = sumFin n fun v => count fun s => off D sb sa v s ≠ 0 := by
      rw [sumFin_congr fun s => count_congr fun v => (by rw [tur_off h s v] : off (BookCrossing.Stable.tur D sb) (fun s => sa s - 1) (tsa sb) s v ≠ 0 ↔ off D sb sa v s ≠ 0)]
      unfold count
      exact sumFin_comm m n fun s v => if off D sb sa v s ≠ 0 then 1 else 0
    rw [e, Nat.mul_comm b a]; exact h.total
  invb s := by rw [count_none fun v => tur_inv h hI s v]; omega
  inva v := by rw [count_none fun s => tur_inv h hI s v]; omega

omit hI in
theorem tur_gsb (j : Nat) : gs (gb fun s => sa s - 1) j = gs (ga sa) j := su_congr fun s => by rw [tur_gb h s]
omit hI in
theorem tur_gsa {i : Nat} (hi : i < 3) : gs (ga (tsa sb)) i = gs (gb sb) ((i + 1) % 3) :=
  su_congr fun v => congrArg bi (bool_congr (by rw [beq_iff, beq_iff, tur_ga h v]; have := gb_lt sb v; omega))
omit hI in
theorem tur_mm : MM (tur D sb) (fun s => sa s - 1) (tsa sb) = MM D sb sa := by
  unfold MM
  rw [su_comm fun v s => bi (OP D sb sa v s)]
  refine su_congr fun s => su_congr fun v => congrArg bi (bool_congr ?_)
  unfold OP
  rw [Bool.and_eq_true, Bool.and_eq_true, beq_iff, beq_iff, not_beq_iff, not_beq_iff, tur_off h s v]
  refine and_congr ?_ Iff.rfl
  show ga (tsa sb) v = (gb (fun s => sa s - 1) s + 1) % 3 ↔ ga sa s = (gb sb v + 1) % 3
  rw [tur_ga h v, tur_gb h s]; have := h.ga_lt s; have := gb_lt sb v; omega
end

theorem Coarse.tur (h : Coarse L a b k M0 D sb sa) : Coarse L b a k M0 (tur D sb) (fun s => sa s - 1) (tsa sb) where
  near := h.near.tur h.hI
  hk := h.hk
  hL := h.hL
  hm := h.hn
  hn := h.hm
  ha := h.hb
  hb := h.ha
  xa := by
    have := h.xb
    unfold excess dev at this ⊢
    rw [tur_gsa h.near (by decide : 0 < 3), tur_gsa h.near (by decide : 1 < 3), tur_gsa h.near (by decide : 2 < 3)]
    show pos (gs (gb sb) 1 - b) + pos (gs (gb sb) 2 - b) + pos (gs (gb sb) 0 - b) = 0
    omega
  xb := by
    have := h.xa
    unfold excess dev at this ⊢
    rw [tur_gsb h.near, tur_gsb h.near, tur_gsb h.near]; exact this
  hI s v := Bool.eq_false_iff.2 fun e => tur_inv h.near h.hI s v ((IV_iff s v).1 e)
  hM := by rw [tur_mm h.near]; exact h.hM
  a0 := h.b0
  b0 := h.a0
  r1 := h.r1'
  r2 := h.r2'
  r1' := h.r1
  r2' := h.r2
end
end BookCrossing.Stable
