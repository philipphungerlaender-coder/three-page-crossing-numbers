import BookCrossing.Cyclic.WLower
import BookCrossing.Cyclic.Exact
/-! Certificates with weights: pairs with slack 0. The slacks of a type with all types are the digits of one number. -/
namespace BookCrossing.Cyclic
open BookCrossing BookCrossing.Check
open BookCrossing.Num (W W_pos upd pack ones pack_add pack_smul pack_ones pack_const pack_congr pack_lt okN Local sumN sumN_congr)
theorem allI_join {p : Nat → Bool} {d c : Nat} (h0 : allI p d c = true) (h1 : allI p d (c + 3 ^ d) = true) (h2 : allI p d (c + 2 * 3 ^ d) = true) : allI p (d + 1) c = true := by
  show (allI p d c && (allI p d (c + 3 ^ d) && allI p d (c + 2 * 3 ^ d))) = true
  rw [h0, h1, h2]; rfl

namespace WC
variable (Q : WC)
/-- the number whose digits are the slacks (plus `2 ^ c`) of the page function `f` with all page functions at the distance `d` -/
noncomputable def row (d : Nat) (f : Nat → Nat) : Nat :=
  Nat.sub (Nat.add (Q.C.row d f) (Nat.mul (Nat.mul Q.a Q.M) (crW Q.C.b Q.C.m d (Q.rowR (Q.ens f)) f Q.C.m))) (Nat.mul (Nat.mul Q.l Q.M) (Q.rowR (Q.ens f)))
/-- slack for page functions at the distance `d`; at the distance `m` the two vertices are in the same gap in the reversed order -/
noncomputable def sl (d : Nat) (f f' : Nat → Nat) : Int := Q.M * (Q.wp f f' * (Q.a * (crel Q.C.m d f f' : Int) - Q.l)) - Q.C.P0 d f f'
/-- all types at the distance `d` have positive slack or are in the list; the distances in the list are larger by `s` -/
noncomputable def near (a s : Nat) (F : List Ent) (d : Nat) : Bool :=
  allC Q.C.b (fun c x => or (Nat.ble (Nat.add (Nat.pow 2 Q.C.c) 1) x) (F.any fun e => and (Nat.beq e.c c) (Nat.beq e.d (Nat.mod (Nat.add d s) Q.C.m)))) Q.C.m 0 (Q.row d (uncode a))
/-- the slack of a page function with itself is positive, or up to a permutation of the pages it is one of the page functions in the list `L` -/
noncomputable def diagT (L : List Nat) (c : Nat) : Bool := or (Nat.ble (Nat.add (Nat.pow 2 Q.C.c) 1) (dig Q.C.b Q.C.m (Q.row 0 (uncode c)) (uncode c))) (L.any fun a => isNorm Q.C.m a c)

variable {Q}
theorem dig_row (ho : Q.C.Ok) (hw : Q.OkW) {d : Nat} (hc : Q.Cap d) (f : Nat → Nat) (hf : ∀ i, i < Q.C.m → f i < 3)
    (hW : ∀ g : Nat → Nat, (∀ i, i < Q.C.m → g i < 3) → 1 ≤ Q.wp f g) (f' : Nat → Nat) (hf' : ∀ i, i < Q.C.m → f' i < 3) :
    ((dig Q.C.b Q.C.m (Q.row d f) f' : Nat) : Int) = ((2 ^ Q.C.c : Nat) : Int) + Q.sl d f f' := by
  have h4 : ((2 ^ Q.C.c : Nat) : Int) = 2 ^ Q.C.c := by simp
  have t2 : ∀ g : Nat → Nat, 2 ^ Q.C.c ≤ Q.tn f g := fun g => by
    rw [tn_min]
    have h1 := tn_int hw hc f fun i => min (g i) 2
    have h2 := hW (fun i => min (g i) 2) fun i _ => by show min (g i) 2 < 3; omega
    rw [← h4] at h1; omega
  obtain ⟨G, hg⟩ : ∃ G : (Nat → Nat) → Nat, G = fun g => Q.tn f g - 2 ^ Q.C.c + 1 := ⟨_, rfl⟩
  have hG : Q.rowR (Q.ens f) = pack Q.C.b Q.C.m G := by
    unfold rowR
    rw [rowT_eq hw hc f, hg]
    show pack Q.C.b Q.C.m (Q.tn f) - 2 ^ Q.C.c * ones Q.C.b Q.C.m + ones Q.C.b Q.C.m = _
    rw [← pack_const, pack_sub t2, ← pack_ones, ← pack_add]
  have gi : ∀ g, (G g : Int) = Q.wp f g := by
    intro g
    have h1 := tn_int hw hc f g
    have h2 := t2 g
    rw [← h4] at h1
    rw [hg]; show ((Q.tn f g - 2 ^ Q.C.c + 1 : Nat) : Int) = _; omega
  have gb : ∀ g, G g ≤ 2 * Q.wm + Q.kn := by
    intro g
    have h1 := gi g; have h2 := wp_le hw f g
    omega
  have hb := CC.two_b Q.C
  have gl : ∀ g, G g < 2 ^ Q.C.b := by
    intro g; have h1 := gb g; have h2 := hc.c2; omega
  have gL : Local Q.C.m G := by rw [hg]; intro f1 f2 e; show Q.tn f f1 - _ + 1 = Q.tn f f2 - _ + 1; rw [tn_local f f1 f2 e]
  -- the squares
  have dI : ∀ g, (Q.C.D d f g : Int) = 2 ^ Q.C.c - Q.C.P0 d f g := by
    intro g
    have := CC.D_int ho hc.c0 f g hf
    have hM : Q.C.M = 0 := rfl
    have hl : Q.C.lam = 0 := rfl
    rw [hM, hl] at this; simpa using this
  have up := P0_le ho d f
  have lo := P0_ge ho d f
  have b1 : ∀ g, Q.l * Q.M * G g ≤ Q.C.D d f g := by
    intro g
    have h1 := Nat.mul_le_mul_left (Q.l * Q.M) (gb g); have h2 := hc.c3; have h3 := dI g; have h5 := up g
    rw [← h4] at h3; omega
  have b2 : ∀ g, Q.a * Q.M * (G g * crel Q.C.m d f g) ≤ Q.a * Q.M * ((2 * Q.wm + Q.kn) * (Q.C.m * Q.C.m)) := fun g =>
    Nat.mul_le_mul_left _ (Nat.mul_le_mul (gb g) (crel_le _ _ _ _))
  have e : Q.row d f = pack Q.C.b Q.C.m fun g => Q.C.D d f g + Q.a * Q.M * (G g * crel Q.C.m d f g) - Q.l * Q.M * G g := by
    unfold row
    rw [CC.row_eq ho hc.c0 f, hG, crW_crel d f hf gl]
    show pack Q.C.b Q.C.m (Q.C.D d f) + Q.a * Q.M * pack Q.C.b Q.C.m (fun g => G g * crel Q.C.m d f g) - Q.l * Q.M * pack Q.C.b Q.C.m G = _
    rw [← pack_sub fun g => Nat.le_trans (b1 g) (Nat.le_add_right _ _), pack_add, pack_smul, pack_smul]
  have cl : ∀ f1 f2 : Nat → Nat, (∀ i, i < Q.C.m → f1 i = f2 i) → crel Q.C.m d f f1 = crel Q.C.m d f f2 := by
    intro f1 f2 e
    apply sumN_congr; intro i _
    apply sumN_congr; intro j hj
    rw [e j hj]
  rw [e, dig_pack Q.C.b Q.C.m (fun g => Q.C.D d f g + Q.a * Q.M * (G g * crel Q.C.m d f g) - Q.l * Q.M * G g)
    (fun f1 f2 e => by simp only [CC.D_local d f f1 f2 e, gL f1 f2 e, cl f1 f2 e])
    (fun g => by
      have h1 := b2 g; have h2 := hc.c4; have h3 := dI g; have h5 := lo g
      show _ < 2 ^ Q.C.b
      rw [hb]
      rw [← h4] at h3; omega) f' hf']
  have h1 := gi f'
  have h2 := dI f'
  have h3 := b1 f'
  have h6 : ((Q.C.D d f f' + Q.a * Q.M * (G f' * crel Q.C.m d f f') - Q.l * Q.M * G f' : Nat) : Int) = (Q.C.D d f f' : Int) + Q.a * Q.M * ((G f' : Int) * (crel Q.C.m d f f' : Int)) - Q.l * Q.M * (G f' : Int) := by
    rw [Int.ofNat_sub (Nat.le_trans h3 (Nat.le_add_right _ _))]
    simp only [Int.natCast_add, Int.natCast_mul]
  rw [h6, h2, h1, h4]
  unfold sl
  generalize Q.wp f f' = u
  generalize (crel Q.C.m d f f' : Int) = k
  have e2 : (Q.M : Int) * (u * (Q.a * k - Q.l)) = Q.a * Q.M * (u * k) - Q.l * Q.M * u := by grind
  rw [e2]; omega

/-- conditions that hold for the whole certificate -/
structure Full (Q : WC) : Prop where
  ok : Q.Ok
  iA : Q.inv 0 = true
  iB : Q.inv 1 = true
  geo : Geo Q.C.m
  cap : ∀ d, d ≤ Q.C.m → Q.cap d = true
  checks : ∀ d, 2 * d ≤ Q.C.m → Q.Checks d
namespace Full
variable (h : Q.Full)
include h
theorem wp1 (f g : Nat → Nat) (hf : ∀ i, i < Q.C.m → f i < 3) (hg : ∀ i, i < Q.C.m → g i < 3) : 1 ≤ Q.wp f g :=
  (ineq_all h.ok h.iA h.iB (h.cap 0 (Nat.zero_le _)) (h.checks 0 (Nat.zero_le _)) f g hf hg).1
theorem ineq (x y : Ty Q.C.m) : 1 ≤ Q.wT x y ∧ Q.C.P x y ≤ Q.M * (Q.wT x y * (Q.a * (Ty.co x y : Int) - Q.l)) :=
  all_pairs h.ok h.iA h.iB h.geo (fun d hd => ⟨h.cap d (by omega), h.checks d hd⟩) x y
theorem dig_sl {d : Nat} (hd : d ≤ Q.C.m) (f f' : Nat → Nat) (hf : ∀ i, i < Q.C.m → f i < 3) (hf' : ∀ i, i < Q.C.m → f' i < 3) :
    ((dig Q.C.b Q.C.m (Q.row d f) f' : Nat) : Int) = ((2 ^ Q.C.c : Nat) : Int) + Q.sl d f f' :=
  dig_row h.ok.ho h.ok.hw (cap_sound (h.cap d hd)) f hf (fun g hg => h.wp1 f g hf hg) f' hf'

/-! ### Slack of types -/
theorem wp_act : ∀ (w : List Bool) {f f' : Nat → Nat}, (∀ i, i < Q.C.m → f i < 3) → (∀ i, i < Q.C.m → f' i < 3) →
    Q.wp (fun i => act w (f i)) (fun i => act w (f' i)) = Q.wp f f'
  | [], _, _, _, _ => rfl
  | true :: w, f, f', hf, hf' => by
    refine (wp_act w (f := fun i => swA (f i)) (f' := fun i => swA (f' i)) (fun i hi => swA_lt (hf i hi)) fun i hi => swA_lt (hf' i hi)).trans ?_
    have := inv_sound h.ok.hw (by decide) h.iA hf hf'
    rw [swp_zero] at this; exact this
  | false :: w, f, f', hf, hf' => by
    refine (wp_act w (f := fun i => swB (f i)) (f' := fun i => swB (f' i)) (fun i hi => swB_lt (hf i hi)) fun i hi => swB_lt (hf' i hi)).trans ?_
    have := inv_sound h.ok.hw (by decide) h.iB hf hf'
    rw [swp_one] at this; exact this
theorem sl_act (d : Nat) (w : List Bool) {f f' : Nat → Nat} (hf : ∀ i, i < Q.C.m → f i < 3) (hf' : ∀ i, i < Q.C.m → f' i < 3) :
    Q.sl d (fun i => act w (f i)) (fun i => act w (f' i)) = Q.sl d f f' := by unfold sl; rw [crel_act w d hf hf', CC.P0_act d w hf hf', h.wp_act w hf hf']
omit h in
theorem wp_congr {f g f' g' : Nat → Nat} (h1 : ∀ i, i < Q.C.m → f i = g i) (h2 : ∀ i, i < Q.C.m → f' i = g' i) : Q.wp f f' = Q.wp g g' := by
  have e : ∀ (x : Nat) {f g : Nat → Nat}, (∀ i, i < Q.C.m → f i = g i) → Q.en x f = Q.en x g := fun x _ _ h => en_congr x h
  unfold wp w gv
  rw [e _ h1, e _ h2]
  congr 1
  apply lsum_ext; intro t; rw [e _ h1, e _ h2]
omit h in
theorem sl_congr (d : Nat) {f g f' g' : Nat → Nat} (h1 : ∀ i, i < Q.C.m → f i = g i) (h2 : ∀ i, i < Q.C.m → f' i = g' i) : Q.sl d f f' = Q.sl d g g' := by
  unfold sl; rw [crel_congr d h1 h2, CC.P0_congr d h1 h2, wp_congr h1 h2]
omit h in
/-- slack of two types -/
noncomputable def slT (Q : WC) (x y : Ty Q.C.m) : Int := Q.M * (Q.wT x y * (Q.a * (Ty.co x y : Int) - Q.l)) - Q.C.P x y
theorem slT_eq (x y : Ty Q.C.m) : ∃ d, d ≤ Q.C.m ∧ d % Q.C.m = dist x y ∧ slT Q x y = Q.sl d (rel x) (rel y) := by
  have l := dist_lt x y
  have hG := h.geo
  unfold slT sl wT
  by_cases h0 : dist x y = 0
  · rcases Nat.le_total (crel Q.C.m 0 (rel x) (rel y)) (crel Q.C.m 0 (rel y) (rel x)) with h3 | h3
    · refine ⟨0, Nat.zero_le _, by rw [Nat.zero_mod, h0], ?_⟩
      rw [co_rel0 hG x y h0, CC.P_eq, h0, Nat.min_eq_left h3]
    · refine ⟨Q.C.m, Nat.le_refl _, by rw [Nat.mod_self, h0], ?_⟩
      rw [co_rel0 hG x y h0, CC.P_eq, h0, Nat.min_eq_right h3, crel_rev, CC.P0_full]
  · exact ⟨dist x y, Nat.le_of_lt l, Nat.mod_eq_of_lt l, by rw [co_rel hG x y h0, CC.P_eq]⟩

theorem near_sound {a s d : Nat} {F : List Ent} (hd : d ≤ Q.C.m) (hn : Q.near a s F d = true) (f' : Nat → Nat) (hf' : ∀ i, i < Q.C.m → f' i < 3) :
    1 ≤ Q.sl d (uncode a) f' ∨ ∃ e, e ∈ F ∧ e.d = (d + s) % Q.C.m ∧ e.c = code Q.C.m f' := by
  have h1 := allC_sound Q.C.b _ Q.C.m 0 _ hn f' hf'
  have h2 := h.dig_sl hd (uncode a) f' (fun i _ => uncode_lt a i) hf'
  rw [Nat.zero_add] at h1
  have h1' : (Nat.ble (2 ^ Q.C.c + 1) (dig Q.C.b Q.C.m (Q.row d (uncode a)) f') || F.any fun e => Nat.beq e.c (code Q.C.m f') && Nat.beq e.d ((d + s) % Q.C.m)) = true := h1
  rw [Bool.or_eq_true] at h1'
  rcases h1' with h3 | h3
  · left; have := Nat.le_of_ble_eq_true h3; omega
  · right
    rw [List.any_eq_true] at h3
    obtain ⟨e, he, h4⟩ := h3
    rw [Bool.and_eq_true] at h4
    exact ⟨e, he, Nat.eq_of_beq_eq_true h4.2, Nat.eq_of_beq_eq_true h4.1⟩
/-- a type `y` has positive slack with `x`, or it is in the list -/
theorem near_types {a s : Nat} {F : List Ent} (hn : ∀ d, d ≤ Q.C.m → Q.near a s F d = true)
    (x : Ty Q.C.m) (w : List Bool) (hw : ∀ i, i < Q.C.m → act w (rel x i) = uncode a i) (y : Ty Q.C.m) :
    1 ≤ slT Q x y ∨ ∃ e, e ∈ F ∧ e.d = (dist x y + s) % Q.C.m ∧ e.c = code Q.C.m fun i => act w (rel y i) := by
  obtain ⟨d, h1, h2, h3⟩ := h.slT_eq x y
  rw [h3, ← h.sl_act d w (rel_lt x) (rel_lt y), sl_congr d hw fun _ _ => rfl, ← h2, Nat.mod_add_mod]
  exact h.near_sound h1 (hn d h1) _ fun i hi => act_lt w (rel_lt y i hi)

theorem diag_sound {L : List Nat} {c : Nat} (ht : Q.diagT L c = true) (f : Nat → Nat) (hf : ∀ i, i < Q.C.m → f i < 3) (hc : c = code Q.C.m f) :
    (∃ a, a ∈ L ∧ Norm Q.C.m a f) ∨ 1 ≤ Q.sl 0 f f := by
  unfold diagT at ht
  rw [Bool.or_eq_true] at ht
  rcases ht with h1 | h1
  · right
    have e : ∀ i, i < Q.C.m → uncode c i = f i := fun i hi => by rw [hc]; exact uncode_code hf i hi
    have h2 := h.dig_sl (Nat.zero_le _) (uncode c) (uncode c) (fun i _ => uncode_lt c i) (fun i _ => uncode_lt c i)
    rw [sl_congr 0 e e] at h2
    have h3 : 2 ^ Q.C.c + 1 ≤ dig Q.C.b Q.C.m (Q.row 0 (uncode c)) (uncode c) := Nat.le_of_ble_eq_true h1
    omega
  · left
    rw [List.any_eq_true] at h1
    obtain ⟨a, ha, h2⟩ := h1
    rw [hc] at h2
    exact ⟨a, ha, isNorm_sound hf h2⟩
theorem slT_self (x : Ty Q.C.m) : slT Q x x = Q.sl 0 (rel x) (rel x) := by
  have h4 : dist x x = 0 := by unfold dist; rw [ite_eq_left (Nat.le_refl _), Nat.sub_self]
  unfold slT sl wT
  rw [co_rel0 h.geo x x h4, CC.P_eq, h4, Nat.min_self]
end Full
end WC
end BookCrossing.Cyclic
