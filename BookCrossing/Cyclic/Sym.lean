import BookCrossing.Cyclic.Root
/-!
Permutations of the pages and the reflection of the a-vertices, applied to types. Both keep the numbers of crossings, and the permutations keep the certificates and the clusters.
-/
namespace BookCrossing.Cyclic
open BookCrossing BookCrossing.Check
open BookCrossing.Num (sumN sumN_congr sumN_comm)

variable {m : Nat}
/-! ### Permutations of the pages -/
/-- words for the six permutations of the pages -/
def wrd : List (List Bool) := [[], [true], [false], [true, false], [false, true], [true, false, true]]
/-- the type after the permutation `w` of the pages -/
def pm (w : List Bool) (x : Ty m) : Ty m := ⟨x.g, fun i => ⟨act w (x.f i).val, act_lt w (x.f i).isLt⟩⟩
theorem rel_pm (w : List Bool) (x : Ty m) : rel (pm w x) = fun i => act w (rel x i) := by
  funext i
  have h : (x.g.val + i) % m < m := Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) x.g.isLt)
  show (pm w x).fn ((x.g.val + i) % m) = act w (x.fn ((x.g.val + i) % m))
  unfold Ty.fn
  rw [dite_eq_left h, dite_eq_left h]; rfl
theorem dist_pm (w : List Bool) (x y : Ty m) : dist (pm w x) (pm w y) = dist x y := rfl
theorem co_pm (hG : Geo m) (w : List Bool) (x y : Ty m) : Ty.co (pm w x) (pm w y) = Ty.co x y := by
  rw [co_crT hG x x y, co_crT hG (pm w x) (pm w x) (pm w y), rel_pm, rel_pm, crT_act w _ _ (rel_lt x) (rel_lt y)]; rfl
theorem pm_cons (a : Bool) (w : List Bool) (x : Ty m) : pm (a :: w) x = pm w (pm [a] x) := by cases a <;> rfl

/-! ### The reflection -/
/-- the type after the reflection of the a-vertices -/
def rf (x : Ty m) : Ty m := ⟨⟨(m - x.g.val) % m, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) x.g.isLt)⟩, fun i => x.f ⟨m - 1 - i.val, by have := i.isLt; omega⟩⟩
theorem rf_g (x : Ty m) : (rf x).g.val = if x.g.val = 0 then 0 else m - x.g.val := by
  have h := x.g.isLt
  show (m - x.g.val) % m = _
  split
  · next c => rw [c, Nat.sub_zero, Nat.mod_self]
  · next c => exact Nat.mod_eq_of_lt (by omega)
theorem rel_rf (x : Ty m) (i : Nat) (hi : i < m) : rel (rf x) i = rel x (m - 1 - i) := by
  have hg := x.g.isLt
  have a1 : ((rf x).g.val + i) % m < m := Nat.mod_lt _ (by omega)
  have a2 : (x.g.val + (m - 1 - i)) % m < m := Nat.mod_lt _ (by omega)
  show (rf x).fn (((rf x).g.val + i) % m) = x.fn ((x.g.val + (m - 1 - i)) % m)
  unfold Ty.fn
  rw [dite_eq_left a1, dite_eq_left a2]
  show (x.f ⟨m - 1 - ((rf x).g.val + i) % m, _⟩).val = _
  congr 2
  apply Fin.ext
  show m - 1 - ((rf x).g.val + i) % m = (x.g.val + (m - 1 - i)) % m
  have g1 := rf_g x
  rw [mod_two (a := (rf x).g.val + i) (by have := (rf x).g.isLt; omega), mod_two (a := x.g.val + (m - 1 - i)) (by omega), g1]
  (repeat' split) <;> omega
theorem dist_rf (x y : Ty m) : dist (rf x) (rf y) = (m - dist x y) % m := by
  have hx := x.g.isLt; have hy := y.g.isLt
  have l := dist_lt x y
  have h : (m - dist x y) % m = if dist x y = 0 then 0 else m - dist x y := by
    split
    · next c => rw [c, Nat.sub_zero, Nat.mod_self]
    · next c => exact Nat.mod_eq_of_lt (by omega)
  rw [h]
  unfold dist
  rw [rf_g, rf_g]
  (repeat' split) <;> omega
theorem sumN_shift (F : Nat → Nat) : ∀ n, sumN (n + 1) F = F 0 + sumN n fun i => F (i + 1)
  | 0 => by show 0 + F 0 = F 0 + 0; omega
  | n + 1 => by
    show sumN (n + 1) F + F (n + 1) = F 0 + (sumN n (fun i => F (i + 1)) + F (n + 1))
    rw [sumN_shift F n]; omega
theorem sumN_reverse : ∀ (n : Nat) (G : Nat → Nat), sumN n (fun i => G (n - 1 - i)) = sumN n G
  | 0, _ => rfl
  | n + 1, G => by
    rw [sumN_shift]
    have e : sumN n (fun i => G (n + 1 - 1 - (i + 1))) = sumN n fun i => G (n - 1 - i) := sumN_congr fun i hi => by congr 1; omega
    rw [e, sumN_reverse n G]
    show G (n + 1 - 1 - 0) + sumN n G = sumN n G + G n
    rw [show n + 1 - 1 - 0 = n by omega]; omega
/-- the reflection of the crossing predicate -/
def Refl (m : Nat) : Prop := ∀ d, d ≤ m → ∀ i, i < m → ∀ j, j < m → X m (m - d) (m - 1 - i) (m - 1 - j) = X m d i j
instance (m : Nat) : Decidable (Refl m) := by unfold Refl; infer_instance
theorem crel_refl (h : Refl m) {d : Nat} (hd : d ≤ m) (f f' : Nat → Nat) : crel m (m - d) (fun i => f (m - 1 - i)) (fun i => f' (m - 1 - i)) = crel m d f f' := by
  unfold crel
  rw [← sumN_reverse m fun i => sumN m fun j => bif (f i == f' j) && X m d i j then 1 else 0]
  apply sumN_congr; intro i hi
  rw [← sumN_reverse m fun j => bif (f (m - 1 - i) == f' j) && X m d (m - 1 - i) j then 1 else 0]
  apply sumN_congr; intro j hj
  have h1 := h d hd (m - 1 - i) (by omega) (m - 1 - j) (by omega)
  rw [show m - 1 - (m - 1 - i) = i by omega, show m - 1 - (m - 1 - j) = j by omega] at h1
  rw [h1]
theorem co_rf (hG : Geo m) (h : Refl m) (x y : Ty m) : Ty.co (rf x) (rf y) = Ty.co x y := by
  have l := dist_lt x y
  have e := dist_rf x y
  by_cases c : dist x y = 0
  · rw [c, Nat.sub_zero, Nat.mod_self] at e
    rw [co_rel0 hG x y c, co_rel0 hG _ _ e]
    have key : ∀ x y : Ty m, crel m 0 (rel (rf x)) (rel (rf y)) = crel m 0 (rel y) (rel x) := fun x y => by
      rw [crel_congr 0 (rel_rf x) (rel_rf y)]
      have := crel_refl h (Nat.le_refl m) (rel x) (rel y)
      rw [Nat.sub_self, crel_rev] at this; exact this
    rw [key, key, Nat.min_comm]
  · rw [Nat.mod_eq_of_lt (by omega)] at e
    rw [co_rel hG x y c, co_rel hG _ _ (by omega), e, crel_congr _ (rel_rf x) (rel_rf y)]
    exact crel_refl h (by omega) _ _

/-! ### Clusters -/
/-- the numbers of the permutations after an exchange of pages -/
def kq (b : Bool) (KA KB : List Nat) (k : Nat) : Nat := (bif b then KA else KB).getD k 6
/-- an exchange of two pages maps the parts of a cluster to the parts of a cluster -/
def cluT (L : List Opt) (m : Nat) (KA KB : List Nat) : Bool :=
  and ([true, false].all fun b => L.all fun e => match get L (code m fun i => act [b] (uncode e.c i)) with
    | some e' => and (Nat.beq e'.g e.g) (and (Nat.beq e'.p e.p) (Nat.beq e'.k (kq b KA KB e.k)))
    | none => false) ([true, false].all fun b => (List.range 6).all fun k => and (Nat.blt (kq b KA KB k) 6) (Nat.beq (kq b KA KB (kq b KA KB k)) k))
theorem act_act (b : Bool) {x : Nat} (h : x < 3) : act [b] (act [b] x) = x := by
  cases b
  · exact swB_swB h
  · exact swA_swA h
variable {L : List Opt} {KA KB : List Nat}
theorem cluT_perm (h : cluT L m KA KB = true) (b : Bool) {k : Nat} (hk : k < 6) : kq b KA KB k < 6 ∧ kq b KA KB (kq b KA KB k) = k := by
  unfold cluT at h
  rw [Bool.and_eq_true] at h
  have h1 := List.all_eq_true.mp (List.all_eq_true.mp h.2 b (by cases b <;> simp)) k (List.mem_range.mpr hk)
  rw [Bool.and_eq_true] at h1
  exact ⟨Nat.le_of_ble_eq_true h1.1, Nat.eq_of_beq_eq_true h1.2⟩
theorem cluT_get (h : cluT L m KA KB = true) (b : Bool) {f : Nat → Nat} (hf : ∀ i, i < m → f i < 3) :
    (∀ e, get L (code m f) = some e → ∃ e', get L (code m fun i => act [b] (f i)) = some e' ∧ e'.g = e.g ∧ e'.p = e.p ∧ e'.k = kq b KA KB e.k)
      ∧ (get L (code m f) = none → get L (code m fun i => act [b] (f i)) = none) := by
  have key : ∀ f : Nat → Nat, (∀ i, i < m → f i < 3) → ∀ e, get L (code m f) = some e → ∃ e', get L (code m fun i => act [b] (f i)) = some e' ∧ e'.g = e.g ∧ e'.p = e.p ∧ e'.k = kq b KA KB e.k := by
    intro f hf e he
    obtain ⟨h1, h2⟩ := get_some he
    unfold cluT at h
    rw [Bool.and_eq_true] at h
    have h3 := List.all_eq_true.mp (List.all_eq_true.mp h.1 b (by cases b <;> simp)) e h1
    have e1 : (code m fun i => act [b] (uncode e.c i)) = code m fun i => act [b] (f i) := code_congr fun i hi => by rw [h2, uncode_code hf i hi]
    rw [e1] at h3
    cases h4 : get L (code m fun i => act [b] (f i)) with
    | none => rw [h4] at h3; simp at h3
    | some e' =>
      rw [h4] at h3
      have h3 : (Nat.beq e'.g e.g && (Nat.beq e'.p e.p && Nat.beq e'.k (kq b KA KB e.k))) = true := h3
      rw [Bool.and_eq_true, Bool.and_eq_true] at h3
      exact ⟨e', rfl, Nat.eq_of_beq_eq_true h3.1, Nat.eq_of_beq_eq_true h3.2.1, Nat.eq_of_beq_eq_true h3.2.2⟩
  refine ⟨key f hf, fun h1 => ?_⟩
  cases h2 : get L (code m fun i => act [b] (f i)) with
  | none => rfl
  | some e =>
    obtain ⟨e', h3, _⟩ := key (fun i => act [b] (f i)) (fun i hi => act_lt _ (hf i hi)) e h2
    have e1 : (code m fun i => act [b] (act [b] (f i))) = code m f := code_congr fun i hi => act_act b (hf i hi)
    rw [e1, h1] at h3; exact absurd h3 (by simp)
/-- number and part of the cluster after an exchange of two pages -/
theorem clu_step (hL : ∀ e, e ∈ L → e.g < m ∧ e.k < 6) (h : cluT L m KA KB = true) (b : Bool) (x : Ty m) :
    (cno L x = 6 * m ∧ cno L (pm [b] x) = 6 * m) ∨ (cno L x < 6 * m ∧ cno L (pm [b] x) = cno L x / 6 * 6 + kq b KA KB (cno L x % 6) ∧ par L (pm [b] x) = par L x) := by
  obtain ⟨h1, h2⟩ := cluT_get h b (rel_lt x)
  have e0 : (code m fun i => act [b] (rel x i)) = code m (rel (pm [b] x)) := by rw [rel_pm]
  rw [e0] at h1 h2
  cases h3 : get L (code m (rel x)) with
  | none => left; exact ⟨cno_none h3, cno_none (h2 h3)⟩
  | some e =>
    right
    obtain ⟨e', h4, h5, h6, h7⟩ := h1 e h3
    obtain ⟨a1, a2⟩ := cno_some h3
    obtain ⟨b1, b2⟩ := cno_some h4
    obtain ⟨g1, k1⟩ := hL e (get_some h3).1
    have hx := x.g.isLt
    have t1 : (x.g.val + m - e.g) % m < m := Nat.mod_lt _ (by omega)
    have e1 : ((pm [b] x).g.val + m - e'.g) % m = (x.g.val + m - e.g) % m := by rw [h5]; rfl
    rw [a1, a2, b1, b2, e1, h6, h7]
    generalize (x.g.val + m - e.g) % m = q at *
    have q1 : (q * 6 + e.k) / 6 = q := by omega
    have q2 : (q * 6 + e.k) % 6 = e.k := by omega
    rw [q1, q2]
    exact ⟨by omega, rfl, rfl⟩
theorem wcl_step (hL : ∀ e, e ∈ L → e.g < m ∧ e.k < 6) (h : cluT L m KA KB = true) (b : Bool) (x y : Ty m) :
    wcl (6 * m) (cno L) (par L) (pm [b] x) (pm [b] y) = wcl (6 * m) (cno L) (par L) x y := by
  unfold wcl
  rcases clu_step hL h b x with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩
  · rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  · obtain ⟨p1, p2⟩ := cluT_perm h b (Nat.mod_lt (cno L x) (show 0 < 6 by decide))
    rcases clu_step hL h b y with ⟨k1, k2⟩ | ⟨k1, k2, k3⟩
    · rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    · obtain ⟨q1, q2⟩ := cluT_perm h b (Nat.mod_lt (cno L y) (show 0 < 6 by decide))
      rw [h3, k3]
      by_cases c : cno L x = cno L y
      · rw [ite_eq_left (show cno L (pm [b] x) = cno L (pm [b] y) ∧ _ from ⟨by rw [h2, k2, c], by omega⟩), ite_eq_left (show cno L x = cno L y ∧ _ from ⟨c, h1⟩)]
      · have c' : ¬ cno L (pm [b] x) = cno L (pm [b] y) := fun h5 => by
          rw [h2, k2] at h5
          have h6 : kq b KA KB (cno L x % 6) = kq b KA KB (cno L y % 6) := by omega
          rw [h6, q2] at p2
          omega
        rw [ite_eq_right (show ¬(cno L (pm [b] x) = cno L (pm [b] y) ∧ _) from fun h4 => c' h4.1), ite_eq_right (show ¬(cno L x = cno L y ∧ _) from fun h4 => c h4.1)]
/-- a list that misses a part of every cluster -/
def MissL (L : List Opt) (T : List (Ty m)) : Prop := ∀ c, c < 6 * m → ∃ p, p < 3 ∧ ∀ x, x ∈ T → cno L x = c → par L x ≠ p
theorem miss_step (hL : ∀ e, e ∈ L → e.g < m ∧ e.k < 6) (h : cluT L m KA KB = true) (b : Bool) {T : List (Ty m)} (hT : MissL L T) : MissL L (T.map (pm [b])) := by
  intro c hc
  obtain ⟨p1, p2⟩ := cluT_perm h b (Nat.mod_lt c (show 0 < 6 by decide))
  obtain ⟨p, hp, hq⟩ := hT (c / 6 * 6 + kq b KA KB (c % 6)) (by omega)
  refine ⟨p, hp, fun y hy e => ?_⟩
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
  rcases clu_step hL h b x with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩
  · omega
  · rw [h3]
    apply hq x hx
    obtain ⟨q1, q2⟩ := cluT_perm h b (Nat.mod_lt (cno L x) (show 0 < 6 by decide))
    rw [h2] at e
    have e1 : c / 6 = cno L x / 6 := by omega
    have e2 : c % 6 = kq b KA KB (cno L x % 6) := by omega
    rw [e1, e2, q2]; omega

/-! ### Certificates -/
namespace FC
variable {C : FC}
theorem P_pm (w : List Bool) (x y : Ty C.m) : P C (pm w x) (pm w y) = P C x y := by
  rw [P_eq, P_eq, rel_pm, rel_pm, dist_pm, P0_act]
theorem qq_pm (h : C.Facts) (w : List Bool) (x : Ty C.m) : qq C (pm w x) = qq C x := by
  unfold qq; rw [rel_pm, qv_act h.cap h.q1 h.q2 w _ (rel_lt x)]
theorem Om_pm (h : C.Facts) (hK : cluT C.opt C.m KA KB = true) : ∀ (w : List Bool) (x y : Ty C.m), Om C (pm w x) (pm w y) = Om C x y
  | [], _, _ => rfl
  | b :: w, x, y => by rw [pm_cons b w x, pm_cons b w y, Om_pm h hK w]; exact wcl_step h.opt hK b x y
theorem miss_pm (h : C.Facts) (hK : cluT C.opt C.m KA KB = true) : ∀ (w : List Bool) (T : List (Ty C.m)), MissL C.opt T → MissL C.opt (T.map (pm w))
  | [], T, hT => by
    have : pm [] = (id : Ty C.m → Ty C.m) := by funext x; rfl
    rw [this, List.map_id]; exact hT
  | b :: w, T, hT => by
    have := miss_pm h hK w _ (miss_step h.opt hK b hT)
    rw [List.map_map] at this
    have e : pm w ∘ pm [b] = (pm (b :: w) : Ty C.m → Ty C.m) := by funext x; exact (pm_cons b w x).symm
    rw [e] at this; exact this
theorem Sl_pm (h : C.Facts) (hK : cluT C.opt C.m KA KB = true) (s : Nat × Nat × Nat) (w : List Bool) (x y : Ty C.m) : Sl C s (pm w x) (pm w y) = Sl C s x y := by
  unfold Sl; rw [co_pm h.geo, P_pm, Om_pm h hK, qq_pm h, qq_pm h]
end FC
end BookCrossing.Cyclic
