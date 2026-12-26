import BookCrossing.Cyclic.Fast
/-! Two cases for a list of types: either many pairs have slack, or all types belong to a short list. -/
namespace BookCrossing.Cyclic
open BookCrossing BookCrossing.Check

/-! ### Checks -/
/-- the type `f` is the type with index `a`, up to a permutation of the pages -/
def Norm (m a : Nat) (f : Nat → Nat) : Prop := ∃ w, ∀ i, i < m → act w (f i) = uncode a i
/-- one word for every permutation of the pages -/
def words : List (List Bool) := [[], [true], [false], [true, false], [false, true], [true, false, true]]
def allN (p : Nat → Bool) : Nat → Bool
  | 0 => true
  | n + 1 => and (p n) (allN p n)
theorem allN_sound (p : Nat → Bool) : ∀ n, allN p n = true → ∀ i, i < n → p i = true
  | 0, _, _, hi => absurd hi (Nat.not_lt_zero _)
  | n + 1, h, i, hi => by
    have h' : (p n && allN p n) = true := h
    rw [Bool.and_eq_true] at h'
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with c | c
    · exact allN_sound p n h'.2 i c
    · rw [c]; exact h'.1
def isNorm (m a c : Nat) : Bool := words.any fun w => allN (fun i => Nat.beq (act w (uncode c i)) (uncode a i)) m
theorem isNorm_sound {m a : Nat} {f : Nat → Nat} (hf : ∀ i, i < m → f i < 3) (h : isNorm m a (code m f) = true) : Norm m a f := by
  unfold isNorm at h
  rw [List.any_eq_true] at h
  obtain ⟨w, _, h1⟩ := h
  refine ⟨w, fun i hi => ?_⟩
  have h2 := Nat.eq_of_beq_eq_true (allN_sound _ m h1 i hi)
  rw [uncode_code hf i hi] at h2; exact h2

namespace CC
variable (C : CC)
/-- test of the first function: its value is at least 2 except for two types and their permutations; `v` is the value plus `3 o` -/
def hTest (o a1 a2 c v : Nat) : Bool :=
  or (Nat.ble (Nat.add (Nat.mul 3 o) 2) v) (and (Nat.ble (Nat.mul 3 o) v) (or (isNorm C.m a1 c) (isNorm C.m a2 c)))
noncomputable def hTree (φ : CFn) : T Nat C.m := tabF C.m (fld C.b C.m (φ.lit 0))
noncomputable def hCheck (φ : CFn) (a1 a2 : Nat) : Bool :=
  all3C (fun c x y z => C.hTest φ.o a1 a2 c (Nat.add x (Nat.add y z))) C.m 0 (C.hTree φ) (C.hTree φ) (C.hTree φ)
/-- the terms of the diagonal inequality that belong to one page, except for the digit of the row -/
noncomputable def dLeaf (K : List CFn) (al : List Int) (s : Nat → Bool) : Int := (C.M : Int) * (cXF C.m s : Int) + 2 * C.lin1 s K al
noncomputable def dTree (K : List CFn) (al : List Int) (q q1 q2 : Nat) : T (Nat × Int) C.m :=
  Cert.leaf.zipR (fun x t => (x, t)) C.m (C.leaf 0 q q1 q2) (tabF C.m (C.dLeaf K al))
noncomputable def dTest (s c : Nat) (u v w : Nat × Int) : Bool :=
  decide (((Nat.pow 2 C.c : Nat) : Int) + (u.2 + (v.2 + w.2)) ≤ ((Nat.add (ent C.b (Nat.add u.1 (Nat.add v.1 (Nat.add w.1 (C.stat 0)))) c) (Nat.mul C.M s) : Nat) : Int))
/-- the last three a-vertices are on the pages `x`, `y`, `z` -/
noncomputable def dCheckP (K : List CFn) (al : List Int) (s x y z : Nat) : Bool :=
  all3C (C.dTest s) C.k (Nat.add (Nat.add (Nat.mul x (Nat.pow 3 (Nat.add C.k 2))) (Nat.mul y (Nat.pow 3 (Nat.add C.k 1)))) (Nat.mul z (Nat.pow 3 C.k)))
    (sub3 0 x y z (C.dTree K al 0 1 2)) (sub3 1 x y z (C.dTree K al 1 0 2)) (sub3 2 x y z (C.dTree K al 2 0 1))
def DCheck (K : List CFn) (al : List Int) (s : Nat) : Prop :=
  C.dCheckP K al s 0 0 0 = true ∧ C.dCheckP K al s 0 0 1 = true ∧ C.dCheckP K al s 0 1 0 = true ∧ C.dCheckP K al s 0 1 1 = true ∧ C.dCheckP K al s 0 1 2 = true
/-- the slack of a type with itself is small -/
noncomputable def selfT (S a : Nat) : Bool := Nat.blt (dig C.b C.m (C.row 0 (uncode a)) (uncode a)) (Nat.add (Nat.pow 2 C.c) S)

variable {C}
theorem hCheck_sound {φ : CFn} {a1 a2 : Nat} (h : C.hCheck φ a1 a2 = true) (f : Nat → Nat) (hf : ∀ i, i < C.m → f i < 3) :
    2 ≤ C.val φ f ∨ (0 ≤ C.val φ f ∧ (Norm C.m a1 f ∨ Norm C.m a2 f)) := by
  have h1 := all3C_sound _ C.m 0 _ _ _ h f hf
  have e : ∀ q, look C.m (C.hTree φ) (part f q) = tv C.b C.m (φ.lit 0) f q := fun q => look_tabF C.m _ (fun s s' hs => fld_congr _ _ _ _ _ hs) _
  rw [Nat.zero_add, e, e, e] at h1
  have h2 : (Nat.ble (3 * φ.o + 2) (tv C.b C.m (φ.lit 0) f 0 + (tv C.b C.m (φ.lit 0) f 1 + tv C.b C.m (φ.lit 0) f 2))
      || (Nat.ble (3 * φ.o) (tv C.b C.m (φ.lit 0) f 0 + (tv C.b C.m (φ.lit 0) f 1 + tv C.b C.m (φ.lit 0) f 2)) && (isNorm C.m a1 (code C.m f) || isNorm C.m a2 (code C.m f)))) = true := h1
  rw [Bool.or_eq_true, Bool.and_eq_true, Bool.or_eq_true] at h2
  unfold val vT
  rcases h2 with h2 | ⟨h2, h3 | h3⟩
  · have := Nat.le_of_ble_eq_true h2; left; omega
  · have := Nat.le_of_ble_eq_true h2; exact .inr ⟨by omega, .inl (isNorm_sound hf h3)⟩
  · have := Nat.le_of_ble_eq_true h2; exact .inr ⟨by omega, .inr (isNorm_sound hf h3)⟩
/-- the inequality for the diagonal -/
def Diag (C : CC) (K : List CFn) (al : List Int) (s : Nat) (f : Nat → Nat) : Prop := C.P0 0 f f + 2 * C.lin f K al ≤ C.M * s - C.lam
theorem look_dTree (hm : C.m * C.m < 128) (K : List CFn) (al : List Int) (q q1 q2 : Nat) (s : Nat → Bool) :
    look C.m (C.dTree K al q q1 q2) s = (look C.m (C.leaf 0 q q1 q2) s, (C.M : Int) * (cX C.m 0 s s : Int) + 2 * C.lin1 s K al) := by
  unfold dTree
  rw [Cert.look_zipR, look_tabF C.m (C.dLeaf K al) (fun s s' hs => ?_) s]
  · unfold dLeaf; rw [cXF_eq hm]
  · unfold dLeaf
    rw [cXF_eq hm, cXF_eq hm, CC.lin1_congr hs, cX_congr C.m 0 s hs]
    have e : cX C.m 0 s s' = cX C.m 0 s' s' := by
      unfold cX; apply BookCrossing.Num.sumN_congr; intro i hi; rw [hs i hi]
    rw [e]
theorem dCheckP_sound (hm : C.m * C.m < 128) (ho : C.Ok) (hc : C.cap 0 = true) {K : List CFn} {al : List Int} {s x y z : Nat} (h : C.dCheckP K al s x y z = true) (f : Nat → Nat) (hf : ∀ i, i < C.k + 3 → f i < 3)
    (hx : f (C.k + 2) = x) (hy : f (C.k + 1) = y) (hz : f C.k = z) : C.Diag K al s f := by
  have h1 := all3C_sound _ C.k _ _ _ _ h f fun i hi => hf i (by omega)
  have e0 : look C.k (sub3 0 x y z (C.dTree K al 0 1 2)) (part f 0) = look C.m (C.dTree K al 0 1 2) (part f 0) := look_sub3 (α := Nat × Int) (k := C.k) (C.dTree K al 0 1 2) f hx hy hz
  have e1 : look C.k (sub3 1 x y z (C.dTree K al 1 0 2)) (part f 1) = look C.m (C.dTree K al 1 0 2) (part f 1) := look_sub3 (α := Nat × Int) (k := C.k) (C.dTree K al 1 0 2) f hx hy hz
  have e2 : look C.k (sub3 2 x y z (C.dTree K al 2 0 1)) (part f 2) = look C.m (C.dTree K al 2 0 1) (part f 2) := look_sub3 (α := Nat × Int) (k := C.k) (C.dTree K al 2 0 1) f hx hy hz
  have e3 : Nat.add (Nat.add (Nat.mul x (Nat.pow 3 (Nat.add C.k 2))) (Nat.mul y (Nat.pow 3 (Nat.add C.k 1)))) (Nat.mul z (Nat.pow 3 C.k)) + code C.k f = code C.m f := by
    show x * 3 ^ (C.k + 2) + y * 3 ^ (C.k + 1) + z * 3 ^ C.k + code C.k f = code C.k f + f C.k * 3 ^ C.k + f (C.k + 1) * 3 ^ (C.k + 1) + f (C.k + 2) * 3 ^ (C.k + 2)
    rw [hx, hy, hz]; omega
  rw [e0, e1, e2, e3, look_dTree hm, look_dTree hm, look_dTree hm] at h1
  have hf : ∀ i, i < C.m → f i < 3 := hf
  have h2 := of_decide_eq_true h1
  have h3 := D_int ho hc f f hf
  have h4 : ent C.b (C.row 0 f) (code C.m f) = C.D 0 f f := by rw [ent_code C.b C.m _ f hf, dig_row ho hc f f hf hf]
  have h5 : ((2 ^ C.c : Nat) : Int) = 2 ^ C.c := by simp
  have h6 := crel_eq C.m 0 f f hf
  have h7 := lin_split (C := C) f K al
  have h8 : ((2 ^ C.c : Nat) : Int) + ((C.M : Int) * (cX C.m 0 (part f 0) (part f 0) : Int) + 2 * C.lin1 (part f 0) K al + ((C.M : Int) * (cX C.m 0 (part f 1) (part f 1) : Int) + 2 * C.lin1 (part f 1) K al
      + ((C.M : Int) * (cX C.m 0 (part f 2) (part f 2) : Int) + 2 * C.lin1 (part f 2) K al))) ≤ ((ent C.b (C.row 0 f) (code C.m f) + C.M * s : Nat) : Int) := h2
  rw [h4] at h8
  rw [← h5, ← h6] at h3
  unfold Diag
  rw [h7]
  simp only [Int.natCast_add, Int.natCast_mul, Int.mul_add] at h3 h8 ⊢
  omega
theorem dCheck_sound (hm : C.m * C.m < 128) (ho : C.Ok) (hc : C.cap 0 = true) {K : List CFn} {al : List Int} {s : Nat} (h : C.DCheck K al s) (x : Ty C.m) :
    C.P x x + 2 * C.lin (rel x) K al ≤ C.M * s - C.lam := by
  have h4 : dist x x = 0 := by unfold dist; rw [ite_eq_left (Nat.le_refl _), Nat.sub_self]
  rw [P_eq, h4]
  obtain ⟨h0, h1, h2, h3, h4⟩ := h
  refine five_patterns C.k (C.Diag K al s) (fun f hf h => ?_) (fun f hf h => ?_) (fun x y z hm f hf hx hy hz => ?_) (rel x) (rel_lt x)
  · unfold Diag at h ⊢
    rw [← lin_swA (C := C) hf, ← P0_act (C := C) 0 [true] hf hf]; exact h
  · unfold Diag at h ⊢
    rw [← lin_swB (C := C) hf, ← P0_act (C := C) 0 [false] hf hf]; exact h
  · simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
    rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact dCheckP_sound hm ho hc h0 f hf hx hy hz
    · exact dCheckP_sound hm ho hc h1 f hf hx hy hz
    · exact dCheckP_sound hm ho hc h2 f hf hx hy hz
    · exact dCheckP_sound hm ho hc h3 f hf hx hy hz
    · exact dCheckP_sound hm ho hc h4 f hf hx hy hz
theorem selfT_sound (ho : C.Ok) (hG : Geo C.m) (hc : C.cap 0 = true) {S a : Nat} (h : C.selfT S a = true) (x : Ty C.m) (hx : Norm C.m a (rel x)) : C.gapF x x < S := by
  obtain ⟨w, hw⟩ := hx
  have h1 := Nat.le_of_ble_eq_true h
  have hu : ∀ i, i < C.m → uncode a i < 3 := fun i _ => uncode_lt a i
  rw [dig_row ho hc _ _ hu hu] at h1
  have h2 := D_sl ho hc (uncode a) (uncode a) hu
  have h4 : dist x x = 0 := by unfold dist; rw [ite_eq_left (Nat.le_refl _), Nat.sub_self]
  have h5 : C.gapF x x = C.sl 0 (rel x) (rel x) := by
    unfold gapF sl; rw [co_rel0 hG x x h4, P_eq, h4, Nat.min_self]
  rw [h5, ← sl_act 0 w (rel_lt x) (rel_lt x), sl_congr 0 hw hw]
  have h6 : C.D 0 (uncode a) (uncode a) + 1 ≤ 2 ^ C.c + S := h1
  omega

/-! ### The two cases -/
theorem two_cases (hm : C.m * C.m < 128) (ho : C.Ok) (hG : Geo C.m) (φ : CFn) (K : List CFn) (al : List Int) (hK : C.kT = φ :: K) (l s S a1 a2 : Nat) (L1 L2 : Loc)
    (hc : ∀ d, d ≤ C.m → C.cap d = true) (Hp : ∀ x y : Ty C.m, (C.lam : Int) + C.P x y ≤ C.M * (Ty.co x y : Int)) (hd : C.DCheck K al s) (hh : C.hCheck φ a1 a2 = true)
    (hL1 : L1.Ok C.m l s) (hL2 : L2.Ok C.m l s) (hn1 : ∀ d, d ≤ C.m → C.near S a1 L1.F d = true) (hn2 : ∀ d, d ≤ C.m → C.near S a2 L2.F d = true)
    (hs1 : C.selfT S a1 = true) (hs2 : C.selfT S a2 = true) (T : List (Ty C.m)) :
    (∃ u : Int, 0 ≤ u ∧ u ≤ T.length ∧ (C.lam : Int) * (T.length * T.length) + (φ.e : Int) * (4 * (u * u)) + S * (T.length - u)
        ≤ C.M * (2 * pairs (fun x y => (Ty.co x y : Int)) T + s * T.length) + off K al)
      ∨ ∃ (L : Loc) (S1 S2 : Int), (0 < L.E ∧ 0 < L.g1 ∧ 0 < L.g2) ∧ ((L.E * l : Nat) : Int) * (T.length * T.length) + ((L.g1 : Int) * (S1 * S1) + (L.g2 : Int) * (S2 * S2))
          ≤ L.E * (2 * pairs (fun x y => (Ty.co x y : Int)) T + s * T.length) ∧ ((T.length : Int) + (S1 + S2)) % 3 = 0 := by
  have nn : ∀ x y : Ty C.m, 0 ≤ C.gapF x y := fun x y => by have := Hp x y; unfold gapF; omega
  have hv := fun x : Ty C.m => hCheck_sound hh (rel x) (rel_lt x)
  by_cases H : ∃ x, x ∈ T ∧ C.val φ (rel x) < 2 ∧ ∀ y, y ∈ T → C.gapF x y < S
  · right
    obtain ⟨x, _, h2, h3⟩ := H
    have use : ∀ (a : Nat) (L : Loc), L.Ok C.m l s → (∀ d, d ≤ C.m → C.near S a L.F d = true) → Norm C.m a (rel x) →
        ∃ (L : Loc) (S1 S2 : Int), (0 < L.E ∧ 0 < L.g1 ∧ 0 < L.g2) ∧ ((L.E * l : Nat) : Int) * (T.length * T.length) + ((L.g1 : Int) * (S1 * S1) + (L.g2 : Int) * (S2 * S2))
          ≤ L.E * (2 * pairs (fun x y => (Ty.co x y : Int)) T + s * T.length) ∧ ((T.length : Int) + (S1 + S2)) % 3 = 0 := by
      intro a L hL hn hx
      obtain ⟨w, hw⟩ := hx
      have h4 : ∀ y, y ∈ T → ∃ e, e ∈ L.F ∧ e.d = dist x y ∧ e.c = code C.m fun i => act w (rel y i) := by
        intro y hy
        rcases near_types ho hG hc hn x w hw y with h | h
        · exact absurd (h3 y hy) (by omega)
        · exact h
      let e : Ty C.m → Ent := fun y => if h : ∃ e, e ∈ L.F ∧ e.d = dist x y ∧ e.c = code C.m fun i => act w (rel y i) then Classical.choose h else ⟨0, 0, []⟩
      have he : ∀ y, y ∈ T → e y ∈ L.F ∧ (e y).d = dist x y ∧ (e y).c = code C.m fun i => act w (rel y i) := by
        intro y hy
        have h := h4 y hy
        have : e y = Classical.choose h := dite_eq_left h
        rw [this]; exact Classical.choose_spec h
      obtain ⟨S1, S2, h5, h6⟩ := local_bound L hL T (fun y z => (Ty.co y z : Int)) e (fun y hy => (he y hy).1) fun y hy z hz =>
        congrArg Nat.cast (co_ent hG w x y z (e y) (e z) (he y hy).2.1 (he y hy).2.2 (he z hz).2.1 (he z hz).2.2)
      exact ⟨L, S1, S2, hL.pos, h5, h6⟩
    rcases hv x with h | ⟨_, h | h⟩
    · omega
    · exact use a1 L1 hL1 hn1 h
    · exact use a2 L2 hL2 hn2 h
  · left
    let O : Ty C.m → Int := fun x => if 2 ≤ C.val φ (rel x) then 1 else 0
    have hO : ∀ x, 0 ≤ O x ∧ O x ≤ 1 ∧ 2 * O x ≤ C.val φ (rel x) := by
      intro x
      show 0 ≤ (if 2 ≤ C.val φ (rel x) then (1 : Int) else 0) ∧ (if 2 ≤ C.val φ (rel x) then (1 : Int) else 0) ≤ 1 ∧ 2 * (if 2 ≤ C.val φ (rel x) then (1 : Int) else 0) ≤ C.val φ (rel x)
      split
      · omega
      · rcases hv x with h | h
        · omega
        · have := h.1; omega
    have hw : ∀ x, x ∈ T → C.gapF x x + S * (1 - O x) ≤ lsum (fun y => C.gapF x y) T := by
      intro x hx
      by_cases h : 2 ≤ C.val φ (rel x)
      · have : O x = 1 := ite_eq_left h
        rw [this]
        have := le_lsum (F := fun y => C.gapF x y) (fun y _ => nn x y) hx
        simpa using this
      · have h0 : O x = 0 := ite_eq_right h
        rw [h0]
        have h1 : ∃ y, y ∈ T ∧ (S : Int) ≤ C.gapF x y := by
          apply Classical.byContradiction; intro h2
          exact H ⟨x, hx, by omega, fun y hy => by
            apply Classical.byContradiction; intro h3
            exact h2 ⟨y, hy, by omega⟩⟩
        obtain ⟨y, hy, h2⟩ := h1
        have h3 : C.gapF x x < S := by
          rcases hv x with h4 | ⟨_, h4 | h4⟩
          · exact absurd h4 h
          · exact selfT_sound ho hG (hc 0 (Nat.zero_le _)) hs1 x h4
          · exact selfT_sound ho hG (hc 0 (Nat.zero_le _)) hs2 x h4
        have h4 : x ≠ y := by intro e; rw [← e] at h2; omega
        have h5 := le_lsum2 (F := fun y => C.gapF x y) (fun y _ => nn x y) hx hy h4
        have h6 : (S : Int) * (1 - 0) = S := by omega
        rw [h6]
        have h7 : C.gapF x x + C.gapF x y ≤ lsum (fun y => C.gapF x y) T := h5
        omega
    have hb := border φ K al hK s (dCheck_sound hm ho (hc 0 (Nat.zero_le _)) hd) T (fun x => S * (1 - O x)) hw
    refine ⟨lsum O T, lsum_nonneg fun x _ => (hO x).1, ?_, ?_⟩
    · have := lsum_mono (L := T) fun x _ => (hO x).2.1
      rw [lsum_const] at this; omega
    · have h1 : lsum (fun x => (S : Int) * (1 - O x)) T = S * (T.length - lsum O T) := by
        rw [lsum_smul, lsum_sub, lsum_const]; congr 1; omega
      have h2 : 2 * lsum O T ≤ lsum (fun x => C.val φ (rel x)) T := by
        rw [← lsum_smul]; exact lsum_mono fun x _ => (hO x).2.2
      have h3 : 0 ≤ lsum O T := lsum_nonneg fun x _ => (hO x).1
      have h4 : 4 * (lsum O T * lsum O T) ≤ lsum (fun x => C.val φ (rel x)) T * lsum (fun x => C.val φ (rel x)) T := by
        have := Int.mul_le_mul h2 h2 (by omega) (by omega)
        have e : 2 * lsum O T * (2 * lsum O T) = 4 * (lsum O T * lsum O T) := by grind
        rw [e] at this; exact this
      have h5 := Int.mul_le_mul_of_nonneg_left h4 (Int.natCast_nonneg φ.e)
      rw [h1] at hb
      omega

/-- Everything that is checked for a certificate with a constant error term: `l` is the bound for pairs of types, `s` the least number of self-crossings,
`S` the slack outside the two lists. -/
structure Good (C : CC) (φ : CFn) (K : List CFn) (al : List Int) (l s S a1 a2 : Nat) (L1 L2 : Loc) : Prop where
  small : C.m * C.m < 128
  ok : C.Ok
  geo : Geo C.m
  kT : C.kT = φ :: K
  lam : C.lam = l * C.M
  cap : ∀ d, d ≤ C.m → C.cap d = true
  pairs : ∀ d, 2 * d ≤ C.m → C.Checks d
  diag : C.DCheck K al s
  first : C.hCheck φ a1 a2 = true
  ok1 : L1.Ok C.m l s
  ok2 : L2.Ok C.m l s
  near1 : ∀ d, d ≤ C.m → C.near S a1 L1.F d = true
  near2 : ∀ d, d ≤ C.m → C.near S a2 L2.F d = true
  self1 : C.selfT S a1 = true
  self2 : C.selfT S a2 = true

/-- `t` is the integer at which `4 e u² - S u` is least -/
theorem least_at (e S t : Nat) (h1 : S ≤ 8 * e * t + 4 * e) (h2 : 8 * e * t ≤ S + 4 * e) (u : Int) : 4 * (e : Int) * (t * t) - S * t ≤ 4 * (e : Int) * (u * u) - S * u := by
  have key : ∀ v A B : Int, -A ≤ B → B ≤ A → 0 ≤ v * (A * v + B) := by
    intro v A B h3 h4
    rcases Int.lt_trichotomy v 0 with h | h | h
    · have h5 : A * v ≤ A * (-1) := Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
      exact Int.mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
    · rw [h]; simp
    · have h5 : A * 1 ≤ A * v := Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
      exact Int.mul_nonneg (by omega) (by omega)
  have h5 := key (u - t) (4 * e) (8 * e * t - S) (by have := Int.ofNat_le.mpr h1; simp only [Int.natCast_add, Int.natCast_mul, Int.cast_ofNat_Int] at this; omega)
    (by have := Int.ofNat_le.mpr h2; simp only [Int.natCast_add, Int.natCast_mul, Int.cast_ofNat_Int] at this; omega)
  have h6 : (u - t) * (4 * (e : Int) * (u - t) + (8 * e * t - S)) = 4 * (e : Int) * (u * u) - S * u - (4 * (e : Int) * (t * t) - S * t) := by grind
  omega

/-- The lower bound for all `n` and the improvement for `n ≥ n0`. -/
theorem lower_of_good {φ : CFn} {K : List CFn} {al : List Int} {l s S a1 a2 : Nat} {L1 L2 : Loc} (H : C.Good φ K al l s S a1 a2 L1 L2) (n0 t k : Nat)
    (h1 : off K al < C.M * (k + 1)) (h2 : S ≤ 8 * φ.e * t + 4 * φ.e ∧ 8 * φ.e * t ≤ S + 4 * φ.e) (h3 : off K al + S * t < S * n0 + 4 * φ.e * (t * t)) (n : Nat) (D : BookDrawing C.m n 3) :
    l * (n * n) ≤ 2 * crossings D + s * n + k ∧ (n0 ≤ n → l * (n * n) + 1 ≤ 2 * crossings D + s * n ∨ (l * (n * n) ≤ 2 * crossings D + s * n ∧ n % 3 = 0)) := by
  have hm : 0 < C.m := by show 0 < C.k + 3; omega
  obtain ⟨T, hT, hp⟩ := exists_types_pairs hm n D
  have h := two_cases H.small H.ok H.geo φ K al H.kT l s S a1 a2 L1 L2 H.cap (all_pairs H.ok H.geo fun d hd => ⟨H.cap d (by omega), H.pairs d hd⟩) H.diag H.first H.ok1 H.ok2 H.near1 H.near2 H.self1 H.self2 T
  rw [hT, H.lam] at h
  generalize BookCrossing.pairs (fun x y : Ty C.m => (Ty.co x y : Int)) T = p at *
  have hM : 0 < (C.M : Int) := by
    rcases Nat.eq_zero_or_pos C.M with h0 | h0
    · exfalso
      have : 0 ≤ off K al := by
        have := squares (C := C) [] K al
        simp only [dsum, lsum] at this; omega
      rw [h0] at h1; simp at h1; omega
    · omega
  have hq : ((l * (n * n) : Nat) : Int) = (l : Int) * ((n : Int) * n) := by simp only [Int.natCast_mul]
  have hs : ((s * n : Nat) : Int) = (s : Int) * n := Int.natCast_mul s n
  rcases h with ⟨u, u0, u1, h4⟩ | ⟨L, S1, S2, ⟨g0, g1, g2⟩, h4, h5⟩
  · have e1 : ((l * C.M : Nat) : Int) * ((n : Int) * n) = C.M * ((l * (n * n) : Nat) : Int) := by rw [hq, Int.natCast_mul]; grind
    rw [e1, ← hs] at h4
    have h6 := least_at φ.e S t h2.1 h2.2 u
    have e3 : (φ.e : Int) * (4 * (u * u)) = 4 * φ.e * (u * u) := by grind
    have e4 : (S : Int) * (n - u) = S * n - S * u := Int.mul_sub _ _ _
    have h8 : 0 ≤ (φ.e : Int) * (4 * (u * u)) + S * (n - u) := by
      have q1 : 0 ≤ (φ.e : Int) * (4 * (u * u)) := Int.mul_nonneg (Int.natCast_nonneg φ.e) (by have := mul_self_nonneg u; omega)
      have q2 : 0 ≤ (S : Int) * (n - u) := Int.mul_nonneg (Int.natCast_nonneg S) (by omega)
      omega
    have e6 : (C.M : Int) * (2 * p + ((s * n : Nat) : Int)) = C.M * ((l * (n * n) : Nat) : Int) + C.M * (2 * p + ((s * n : Nat) : Int) - ((l * (n * n) : Nat) : Int)) := by
      rw [← Int.mul_add]; congr 1; omega
    rw [e6] at h4
    constructor
    · have h9 : (C.M : Int) * -(2 * p + ((s * n : Nat) : Int) - ((l * (n * n) : Nat) : Int)) < C.M * (k + 1) := by rw [Int.mul_neg]; omega
      have := Int.lt_of_mul_lt_mul_left h9 (Int.le_of_lt hM)
      omega
    · intro hn; left
      have h9 : (S : Int) * n0 ≤ S * n := Int.mul_le_mul_of_nonneg_left (by omega) (Int.natCast_nonneg S)
      have h10 : 0 < (C.M : Int) * (2 * p + ((s * n : Nat) : Int) - ((l * (n * n) : Nat) : Int)) := by omega
      have h11 : (C.M : Int) * 0 < C.M * (2 * p + ((s * n : Nat) : Int) - ((l * (n * n) : Nat) : Int)) := by rw [Int.mul_zero]; exact h10
      have := Int.lt_of_mul_lt_mul_left h11 (Int.le_of_lt hM)
      omega
  · have e1 : ((L.E * l : Nat) : Int) * ((n : Int) * n) = L.E * ((l * (n * n) : Nat) : Int) := by rw [hq, Int.natCast_mul]; grind
    rw [e1, ← hs] at h4
    have q1 := Int.mul_nonneg (Int.natCast_nonneg L.g1) (mul_self_nonneg S1)
    have q2 := Int.mul_nonneg (Int.natCast_nonneg L.g2) (mul_self_nonneg S2)
    have h6 : (L.E : Int) * ((l * (n * n) : Nat) : Int) ≤ L.E * (2 * p + ((s * n : Nat) : Int)) := by omega
    have h7 := Int.le_of_mul_le_mul_left h6 (by omega)
    refine ⟨by omega, fun _ => ?_⟩
    by_cases h8 : ((l * (n * n) : Nat) : Int) = 2 * p + ((s * n : Nat) : Int)
    · right
      refine ⟨by omega, ?_⟩
      rw [h8] at h4
      have zero : ∀ (g : Nat) (x : Int), 0 < g → (g : Int) * (x * x) = 0 → x = 0 := by
        intro g x hg h
        rcases Int.mul_eq_zero.mp h with h | h
        · omega
        · rcases Int.mul_eq_zero.mp h with h | h <;> exact h
      rw [zero L.g1 S1 g1 (by omega), zero L.g2 S2 g2 (by omega)] at h5
      omega
    · left; omega
end CC
end BookCrossing.Cyclic
