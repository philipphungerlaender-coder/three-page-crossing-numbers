import BookCrossing.Weighted.WSound
/-! Soundness of the rows with weights. -/
namespace BookCrossing.Weighted
open BookCrossing.Cyclic
open BookCrossing BookCrossing.Check
open BookCrossing.Num (W W_pos upd pack ones pack_add pack_smul pack_ones pack_const pack_congr pack_lt okN okN_one Local K sumN sumN_congr sumN_add sumN_zero sumN_comm sumN_le sumN_const sumN_mul pack_sumN)

theorem sumG_smul {ι : Type} (c : Nat) (F : ι → Nat) : ∀ L, sumG (fun t => c * F t) L = c * sumG F L
  | [] => rfl
  | t :: L => by simp only [sumG]; rw [sumG_smul c F L, Nat.mul_add]

theorem crW_crel {b m : Nat} (d : Nat) (f : Nat → Nat) (hf : ∀ i, i < m → f i < 3) {G : (Nat → Nat) → Nat} (hG : ∀ f, G f < 2 ^ b) :
    crW b m d (pack b m G) f m = pack b m fun f' => G f' * crel m d f f' := crW_eq d f hf hG m (Nat.le_refl _)

namespace WC
variable (Q : WC)
/-- entry of a table -/
noncomputable def en (x : Nat) (f : Nat → Nat) : Nat := fld3 Q.C.b Q.C.m x f
/-- the weight of a page function -/
noncomputable def w (f : Nat → Nat) : Int := (Q.en Q.wt f : Int)
/-- the functions of second order -/
noncomputable def gv (t : Nat × Nat) (f : Nat → Nat) : Int := (Q.en t.2 f : Int) - t.1
/-- the weight of a pair -/
noncomputable def wp (f f' : Nat → Nat) : Int := Q.w f + Q.w f' - lsum (fun t => Q.gv t f * Q.gv t f') Q.gs

/-- the tables are small enough -/
structure OkW : Prop where
  wt : Q.wt < W Q.C.b Q.C.m
  wm : ∀ f, Q.en Q.wt f ≤ Q.wm
  gs : ∀ t, t ∈ Q.gs → t.2 < W Q.C.b Q.C.m
  go : ∀ t, t ∈ Q.gs → ∀ f, Q.en t.2 f < 2 * t.1
theorem okW_sound (h : Q.okW = true) : Q.OkW := by
  have h' : (okT3 Q.C.b Q.C.m Q.wm Q.wt && Q.gs.all fun t => (Nat.blt 0 t.1 && okT3 Q.C.b Q.C.m (Nat.sub (Nat.mul 2 t.1) 1) t.2)) = true := h
  rw [Bool.and_eq_true, List.all_eq_true] at h'
  have h1 := okT3_sound h'.1
  have h2 : ∀ t, t ∈ Q.gs → 0 < t.1 ∧ t.2 < W Q.C.b Q.C.m ∧ ∀ f, fld3 Q.C.b Q.C.m t.2 f ≤ 2 * t.1 - 1 := fun t ht => by
    have := h'.2 t ht; rw [Bool.and_eq_true] at this
    exact ⟨Nat.le_of_ble_eq_true this.1, okT3_sound this.2⟩
  exact ⟨h1.1, h1.2, fun t ht => (h2 t ht).2.1, fun t ht f => by have := h2 t ht; have := this.2.2 f; unfold en; omega⟩

variable {Q}
theorem en_congr (x : Nat) {f g : Nat → Nat} (h : ∀ i, i < Q.C.m → f i = g i) : Q.en x f = Q.en x g := fld3_congr _ _ _ _ _ h
theorem en_min (x : Nat) (f : Nat → Nat) : Q.en x f = Q.en x fun i => min (f i) 2 := fld3_min _ _ _ _

/-! ### Numbers in a row -/
section
variable (Q)
noncomputable def kn : Nat := sumG (fun t => t.1 * t.1) Q.gs
noncomputable def vn (f' : Nat → Nat) : Nat := Q.en Q.wt f' + sumG (fun t => t.1 * Q.en t.2 f') Q.gs
noncomputable def an (f : Nat → Nat) : Nat := Q.en Q.wt f + sumG (fun t => Q.en t.2 f * t.1) Q.gs
noncomputable def sn (f f' : Nat → Nat) : Nat := sumG (fun t => Q.en t.2 f * Q.en t.2 f') Q.gs
noncomputable def tn (f f' : Nat → Nat) : Nat := (Q.vn f' + (2 ^ Q.C.c + Q.an f)) - (Q.sn f f' + (Q.kn + 1))
/-- the entries of all tables -/
noncomputable def ens (f : Nat → Nat) : List Nat := (Q.wt :: Q.gs.map Prod.snd).map fun t => fld3 Q.C.b Q.C.m t f
end
theorem ens_eq (f : Nat → Nat) : Q.ens f = Q.en Q.wt f :: Q.gs.map fun t => Q.en t.2 f := by
  unfold ens; rw [List.map_cons, List.map_map]; rfl

/-- the numerical conditions -/
structure Cap (Q : WC) (d : Nat) : Prop where
  c0 : Q.C.cap d = true
  c1 : 5 * Q.kn + 1 ≤ 2 ^ Q.C.c
  c2 : 2 * Q.wm + 4 * Q.kn < 2 ^ Q.C.c
  c3 : Q.l * Q.M * (2 * Q.wm + Q.kn) + (9 * ws (Q.C.iT 0 d) + 12 * ws (Q.C.iS 0 d)) ≤ 2 ^ Q.C.c
  c4 : Q.a * Q.M * ((2 * Q.wm + Q.kn) * (Q.C.m * Q.C.m)) + (9 * ws (Q.C.iT 0 d) + 12 * ws (Q.C.iS 0 d)) < 2 ^ Q.C.c
theorem ks_eq : Q.ks = Q.kn := sumL_eq _ _
theorem cap_sound {d : Nat} (h : Q.cap d = true) : Q.Cap d := by
  have h' : (Q.C.cap d && (Nat.ble (Nat.add (Nat.mul 5 Q.ks) 1) (Nat.pow 2 Q.C.c) && (Nat.blt (Nat.add (Nat.mul 2 Q.wm) (Nat.mul 4 Q.ks)) (Nat.pow 2 Q.C.c)
    && (Nat.ble (Nat.add (Nat.mul (Nat.mul Q.l Q.M) (Nat.add (Nat.mul 2 Q.wm) Q.ks)) (Nat.add (Nat.mul 9 (ws (Q.C.iT 0 d))) (Nat.mul 12 (ws (Q.C.iS 0 d))))) (Nat.pow 2 Q.C.c)
      && Nat.blt (Nat.add (Nat.mul (Nat.mul Q.a Q.M) (Nat.mul (Nat.add (Nat.mul 2 Q.wm) Q.ks) (Nat.mul Q.C.m Q.C.m))) (Nat.add (Nat.mul 9 (ws (Q.C.iT 0 d))) (Nat.mul 12 (ws (Q.C.iS 0 d))))) (Nat.pow 2 Q.C.c))))) = true := h
  rw [ks_eq, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at h'
  exact ⟨h'.1, Nat.le_of_ble_eq_true h'.2.1, Nat.le_of_ble_eq_true h'.2.2.1, Nat.le_of_ble_eq_true h'.2.2.2.1, Nat.le_of_ble_eq_true h'.2.2.2.2⟩

theorem sn_le (ho : Q.OkW) (f f' : Nat → Nat) : Q.sn f f' ≤ 4 * Q.kn := by
  unfold kn; rw [← sumG_smul]
  refine sumG_le fun t ht => ?_
  have h1 := Nat.mul_le_mul (Nat.le_of_lt (ho.go t ht f)) (Nat.le_of_lt (ho.go t ht f'))
  have e : 2 * t.1 * (2 * t.1) = 4 * (t.1 * t.1) := by grind
  omega
theorem vn_le (ho : Q.OkW) (f' : Nat → Nat) : Q.vn f' ≤ Q.wm + 2 * Q.kn := by
  unfold kn vn; rw [← sumG_smul]
  refine Nat.add_le_add (ho.wm f') (sumG_le fun t ht => ?_)
  have h1 := Nat.mul_le_mul_left t.1 (Nat.le_of_lt (ho.go t ht f'))
  have e : t.1 * (2 * t.1) = 2 * (t.1 * t.1) := by grind
  omega
theorem an_le (ho : Q.OkW) (f : Nat → Nat) : Q.an f ≤ Q.wm + 2 * Q.kn := by
  unfold kn an; rw [← sumG_smul]
  refine Nat.add_le_add (ho.wm f) (sumG_le fun t ht => ?_)
  have h1 := Nat.mul_le_mul_right t.1 (Nat.le_of_lt (ho.go t ht f))
  have e : 2 * t.1 * t.1 = 2 * (t.1 * t.1) := by grind
  omega

theorem key_W (f f' : Nat → Nat) : ∀ L : List (Nat × Nat),
    lsum (fun t => Q.gv t f * Q.gv t f') L = ((sumG (fun t => Q.en t.2 f * Q.en t.2 f') L : Nat) : Int) + ((sumG (fun t => t.1 * t.1) L : Nat) : Int)
      - ((sumG (fun t => t.1 * Q.en t.2 f') L : Nat) : Int) - ((sumG (fun t => Q.en t.2 f * t.1) L : Nat) : Int)
  | [] => rfl
  | t :: L => by
    have ih := key_W f f' L
    simp only [lsum, sumG, Int.natCast_add, Int.natCast_mul, gv] at ih ⊢
    rw [ih]; grind
/-- the digits are `2 ^ c - 1 +` weight -/
theorem tn_int (ho : Q.OkW) {d : Nat} (hc : Q.Cap d) (f f' : Nat → Nat) : (Q.tn f f' : Int) = 2 ^ Q.C.c + Q.wp f f' - 1 := by
  have h1 := sn_le ho f f'
  have h2 := hc.c1
  have k := key_W (Q := Q) f f' Q.gs
  have h4 : ((2 ^ Q.C.c : Nat) : Int) = 2 ^ Q.C.c := by simp
  have e : ((Q.vn f' + (2 ^ Q.C.c + Q.an f) - (Q.sn f f' + (Q.kn + 1)) : Nat) : Int) = (Q.vn f' : Int) + ((2 ^ Q.C.c : Nat) + Q.an f) - (Q.sn f f' + (Q.kn + 1)) := by omega
  unfold tn wp
  rw [e, k, ← h4]
  simp only [vn, an, sn, kn, w, Int.natCast_add]
  omega
theorem tn_lt (ho : Q.OkW) {d : Nat} (hc : Q.Cap d) (f f' : Nat → Nat) : Q.tn f f' < 2 ^ Q.C.b := by
  have h1 := vn_le ho f'
  have h2 := an_le ho f
  have h3 := hc.c2
  rw [CC.two_b]; unfold tn; omega
theorem tn_local (f : Nat → Nat) : Local Q.C.m (Q.tn f) := by
  intro f1 f2 e
  have h : ∀ x, Q.en x f1 = Q.en x f2 := fun x => en_congr x e
  simp only [tn, vn, sn, h]
theorem tn_min (f f' : Nat → Nat) : Q.tn f f' = Q.tn f fun i => min (f' i) 2 := by
  have h : ∀ x, Q.en x f' = Q.en x fun i => min (f' i) 2 := fun x => en_min x f'
  simp only [tn, vn, sn]
  rw [← h Q.wt]
  simp only [← h]
/-- the weights are not too large -/
theorem wp_le (ho : Q.OkW) (f f' : Nat → Nat) : Q.wp f f' ≤ 2 * Q.wm + Q.kn := by
  have h1 := ho.wm f; have h2 := ho.wm f'
  have key : ∀ L : List (Nat × Nat), (∀ t, t ∈ L → t ∈ Q.gs) → -((sumG (fun t => t.1 * t.1) L : Nat) : Int) ≤ lsum (fun t => Q.gv t f * Q.gv t f') L := by
    intro L
    induction L with
    | nil => intro _; exact Int.le_refl _
    | cons t L ih =>
      intro h
      have ih := ih fun a ha => h a (by simp [ha])
      have g := ho.go t (h t (by simp))
      have g1 := g f; have g2 := g f'
      have p := prod_ge (x := Q.gv t f) (y := Q.gv t f') (b := t.1) (by simp only [gv]; omega) (by simp only [gv]; omega) (by simp only [gv]; omega) (by simp only [gv]; omega)
      simp only [lsum, sumG, Int.natCast_add, Int.natCast_mul]; omega
  have h3 := key Q.gs fun _ h => h
  unfold wp w kn; omega

theorem rowT_eq (ho : Q.OkW) {d : Nat} (hc : Q.Cap d) (f : Nat → Nat) : Q.rowT (Q.ens f) = pack Q.C.b Q.C.m (Q.tn f) := by
  have hp : ∀ x, x < W Q.C.b Q.C.m → pack Q.C.b Q.C.m (Q.en x) = x := fun x hx => pack_fld3 _ _ x hx
  have e1 : Q.vs = pack Q.C.b Q.C.m Q.vn := by
    show Q.wt + sumL _ _ = pack Q.C.b Q.C.m fun f' => Q.en Q.wt f' + sumG (fun t => t.1 * Q.en t.2 f') Q.gs
    rw [pack_add, pack_sumG, sumL_eq, hp _ ho.wt]
    congr 1
    apply sumG_congr'; intro t ht
    rw [pack_smul, hp _ (ho.gs t ht)]; rfl
  have e2 : dotL (1 :: Q.gs.map Prod.fst) (Q.ens f) = Q.an f := by
    rw [ens_eq, dotL_cons, dotL_map, Nat.mul_one]; rfl
  have e3 : dotL (0 :: Q.gs.map Prod.snd) (Q.ens f) = pack Q.C.b Q.C.m (Q.sn f) := by
    rw [ens_eq, dotL_cons, dotL_map, Nat.mul_zero, Nat.zero_add]
    show _ = pack Q.C.b Q.C.m fun f' => sumG (fun t => Q.en t.2 f * Q.en t.2 f') Q.gs
    rw [pack_sumG]
    apply sumG_congr'; intro t ht
    rw [pack_smul, hp _ (ho.gs t ht)]
  unfold rowT
  rw [e1, e2, e3, ks_eq]
  show pack Q.C.b Q.C.m Q.vn + (2 ^ Q.C.c + Q.an f) * ones Q.C.b Q.C.m - (pack Q.C.b Q.C.m (Q.sn f) + (Q.kn + 1) * ones Q.C.b Q.C.m) = _
  rw [← pack_const, ← pack_const, ← pack_add, ← pack_add, pack_sub]; rfl
  intro f'
  have h1 := sn_le ho f f'
  have h2 := hc.c1
  omega

theorem P0_le (ho : Q.C.Ok) (d : Nat) (f g : Nat → Nat) : Q.C.P0 d f g ≤ 9 * (ws (Q.C.iT 0 d) : Int) + 12 * (ws (Q.C.iS 0 d) : Int) := by
  have h1 := formT_le f g _ (ho d).1
  have h2 := formS_le f g _ (ho d).2
  unfold CC.P0; omega
theorem P0_ge (ho : Q.C.Ok) (d : Nat) (f g : Nat → Nat) : -(9 * (ws (Q.C.iT 0 d) : Int) + 12 * (ws (Q.C.iS 0 d) : Int)) ≤ Q.C.P0 d f g := by
  have h1 := formT_ge f g _ (ho d).1
  have h2 := formS_ge f g _ (ho d).2
  unfold CC.P0; omega

/-- soundness of a row -/
theorem row_sound (hM : Q.C.M = 0) (hl : Q.C.lam = 0) (ho : Q.C.Ok) (hw : Q.OkW) {d : Nat} (hc : Q.Cap d) (f : Nat → Nat) (hf : ∀ i, i < Q.C.m → f i < 3)
    (hr : Q.rowOk d f (Q.ens f) (pack Q.C.b Q.C.m (Q.C.D d f)) = true) (f' : Nat → Nat) (hf' : ∀ i, i < Q.C.m → f' i < 3) :
    1 ≤ Q.wp f f' ∧ Q.C.P0 d f f' ≤ Q.M * (Q.wp f f' * (Q.a * (crel Q.C.m d f f' : Int) - Q.l)) := by
  have hr' : (okN Q.C.top (Q.rowT (Q.ens f)) && okN Q.C.top (Nat.sub (Nat.add (pack Q.C.b Q.C.m (Q.C.D d f)) (Nat.mul (Nat.mul Q.a Q.M) (crW Q.C.b Q.C.m d (Q.rowR (Q.ens f)) f Q.C.m)))
    (Nat.mul (Nat.mul Q.l Q.M) (Q.rowR (Q.ens f))))) = true := hr
  rw [Bool.and_eq_true] at hr'
  obtain ⟨r1, r2⟩ := hr'
  rw [rowT_eq hw hc f] at r1
  have t1 : ∀ g : Nat → Nat, (∀ i, i < Q.C.m → g i < 3) → 2 ^ Q.C.c ≤ Q.tn f g := okN_one (c := Q.C.c) (tn_local f) (tn_lt hw hc f) r1
  have t2 : ∀ g : Nat → Nat, 2 ^ Q.C.c ≤ Q.tn f g := fun g => by
    rw [tn_min]; exact t1 _ fun i _ => by show min (g i) 2 < 3; omega
  -- the weights as digits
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
    have h4 : ((2 ^ Q.C.c : Nat) : Int) = 2 ^ Q.C.c := by simp
    rw [← h4] at h1
    rw [hg]; show ((Q.tn f g - 2 ^ Q.C.c + 1 : Nat) : Int) = _; omega
  have gb : ∀ g, G g ≤ 2 * Q.wm + Q.kn := by
    intro g
    have h1 := gi g; have h2 := wp_le hw f g
    omega
  have pc : 0 < 2 ^ Q.C.c := Nat.pow_pos (by decide)
  have hb := CC.two_b Q.C
  have gl : ∀ g, G g < 2 ^ Q.C.b := by
    intro g; have h1 := gb g; have h2 := hc.c2; omega
  have gL : Local Q.C.m G := by rw [hg]; intro f1 f2 e; show Q.tn f f1 - _ + 1 = Q.tn f f2 - _ + 1; rw [tn_local f f1 f2 e]
  have g1 : 1 ≤ G f' := by rw [hg]; show 1 ≤ Q.tn f f' - _ + 1; omega
  rw [hG, crW_crel d f hf gl] at r2
  -- the squares
  have dI : ∀ g, (Q.C.D d f g : Int) = 2 ^ Q.C.c - Q.C.P0 d f g := by
    intro g
    have := CC.D_int ho hc.c0 f g hf
    rw [hM, hl] at this; simpa using this
  have h4 : ((2 ^ Q.C.c : Nat) : Int) = 2 ^ Q.C.c := by simp
  have up := P0_le ho d f
  have lo := P0_ge ho d f
  have b1 : ∀ g, Q.l * Q.M * G g ≤ Q.C.D d f g := by
    intro g
    have h1 := Nat.mul_le_mul_left (Q.l * Q.M) (gb g); have h2 := hc.c3; have h3 := dI g; have h5 := up g
    rw [← h4] at h3; omega
  have b2 : ∀ g, Q.a * Q.M * (G g * crel Q.C.m d f g) ≤ Q.a * Q.M * ((2 * Q.wm + Q.kn) * (Q.C.m * Q.C.m)) := fun g =>
    Nat.mul_le_mul_left _ (Nat.mul_le_mul (gb g) (crel_le _ _ _ _))
  have e : Nat.sub (Nat.add (pack Q.C.b Q.C.m (Q.C.D d f)) (Nat.mul (Nat.mul Q.a Q.M) (pack Q.C.b Q.C.m fun g => G g * crel Q.C.m d f g))) (Nat.mul (Nat.mul Q.l Q.M) (pack Q.C.b Q.C.m G))
      = pack Q.C.b Q.C.m fun g => Q.C.D d f g + Q.a * Q.M * (G g * crel Q.C.m d f g) - Q.l * Q.M * G g := by
    rw [← pack_sub fun g => Nat.le_trans (b1 g) (Nat.le_add_right _ _), pack_add, pack_smul, pack_smul]; rfl
  rw [e] at r2
  have cl : ∀ f1 f2 : Nat → Nat, (∀ i, i < Q.C.m → f1 i = f2 i) → crel Q.C.m d f f1 = crel Q.C.m d f f2 := by
    intro f1 f2 e
    apply sumN_congr; intro i _
    apply sumN_congr; intro j hj
    rw [e j hj]
  have h := okN_one (c := Q.C.c) (d := Q.C.m) (F := fun g => Q.C.D d f g + Q.a * Q.M * (G g * crel Q.C.m d f g) - Q.l * Q.M * G g)
    (fun f1 f2 e => by simp only [CC.D_local d f f1 f2 e, gL f1 f2 e, cl f1 f2 e])
    (fun g => by
      have h1 := b2 g; have h2 := hc.c4; have h3 := dI g; have h5 := lo g
      show _ < 2 ^ Q.C.b
      rw [hb]
      rw [← h4] at h3; omega) r2 f' hf'
  have h1 := gi f'
  refine ⟨by omega, ?_⟩
  have h2 := dI f'
  have h3 := b1 f'
  have h5 : 2 ^ Q.C.c + Q.l * Q.M * G f' ≤ Q.C.D d f f' + Q.a * Q.M * (G f' * crel Q.C.m d f f') := by omega
  have h6 : ((2 ^ Q.C.c + Q.l * Q.M * G f' : Nat) : Int) ≤ ((Q.C.D d f f' + Q.a * Q.M * (G f' * crel Q.C.m d f f') : Nat) : Int) := by exact_mod_cast h5
  simp only [Int.natCast_add, Int.natCast_mul] at h6
  rw [h2, h1] at h6
  rw [h4] at h6
  generalize Q.wp f f' = u at *
  generalize (crel Q.C.m d f f' : Int) = k at *
  have e2 : (Q.M : Int) * (u * (Q.a * k - Q.l)) = Q.a * Q.M * (u * k) - Q.l * Q.M * u := by grind
  rw [e2]; omega
end WC
end BookCrossing.Weighted
