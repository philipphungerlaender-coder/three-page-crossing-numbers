import BookCrossing.Cyclic.Cluster
import BookCrossing.Cyclic.Exact
/-!
Two extensions of the certificates with clusters: two cluster terms, for clusters and for smaller clusters inside of them, and a lower bound in which the diagonal terms are taken into account exactly.
-/
namespace BookCrossing.Cyclic
open BookCrossing BookCrossing.Check

namespace CC
variable (C : CC)
/-- check of the row of a type in a cluster: the slack is at least the sum of the two cluster terms with the weights `mu` and `nu` -/
noncomputable def rowW2 (mu nu : Nat) (L L' : List Opt) (d a : Nat) : Bool :=
  allC C.b (fun c x => or (Nat.ble (Nat.add (Nat.pow 2 C.c) (Nat.add mu nu)) x)
    (Nat.ble (Nat.add (Nat.pow 2 C.c) (Nat.add (Nat.mul mu (sgn L C.m d a c)) (Nat.mul nu (sgn L' C.m d a c)))) (Nat.add x (Nat.add mu nu)))) C.m 0 (C.row d (uncode a))
variable {C}
theorem rowW2_sound (ho : C.Ok) {mu nu d a : Nat} {L L' : List Opt} (hc : C.cap d = true) (h : C.rowW2 mu nu L L' d a = true) (f' : Nat → Nat) (hf' : ∀ i, i < C.m → f' i < 3) :
    2 ^ C.c + (mu * sgn L C.m d a (code C.m f') + nu * sgn L' C.m d a (code C.m f')) ≤ C.D d (uncode a) f' + (mu + nu) := by
  have h1 := allC_sound C.b _ C.m 0 _ h f' hf'
  rw [Nat.zero_add, dig_row ho hc _ f' (fun i _ => uncode_lt a i) hf'] at h1
  have h2 : (Nat.ble (2 ^ C.c + (mu + nu)) (C.D d (uncode a) f') || Nat.ble (2 ^ C.c + (mu * sgn L C.m d a (code C.m f') + nu * sgn L' C.m d a (code C.m f'))) (C.D d (uncode a) f' + (mu + nu))) = true := h1
  rw [Bool.or_eq_true] at h2
  rcases h2 with h2 | h2
  · have h3 := Nat.le_of_ble_eq_true h2
    have h4 := Nat.mul_le_mul_left mu (sgn_le L C.m d a (code C.m f'))
    have h5 := Nat.mul_le_mul_left nu (sgn_le L' C.m d a (code C.m f'))
    omega
  · exact Nat.le_of_ble_eq_true h2

theorem get_none {L : List Opt} {c : Nat} (h : c ∉ L.map Opt.c) : get L c = none := by
  cases h1 : get L c with
  | none => rfl
  | some e => exact absurd (List.mem_map.mpr ⟨e, (get_some h1).1, (get_some h1).2⟩) h
theorem sgn_none {L : List Opt} {m d a b : Nat} (h : a ∉ L.map Opt.c) : sgn L m d a b = 1 := by unfold sgn; rw [get_none h]

/-- the inequality with the cluster terms for page functions -/
theorem ineqW2 (ho : C.Ok) {mu nu d : Nat} {L L' : List Opt} (hc : C.cap d = true) (hL : C.closed (L.map Opt.c) = true) (hs : ∀ e, e ∈ L' → e.c ∈ L.map Opt.c)
    (hk : C.ChecksX (L.map Opt.c) d) (hr : ∀ e, e ∈ L → C.rowW2 mu nu L L' d e.c = true) (f f' : Nat → Nat) (hf : ∀ i, i < C.m → f i < 3) (hf' : ∀ i, i < C.m → f' i < 3) :
    (C.lam : Int) + (C.P0 d f f' + (mu * ((sgn L C.m d (code C.m f) (code C.m f') : Int) - 1) + nu * ((sgn L' C.m d (code C.m f) (code C.m f') : Int) - 1))) ≤ C.M * (crel C.m d f f' : Int) := by
  by_cases hm : code C.m f ∈ L.map Opt.c
  · obtain ⟨e, h1⟩ := get_of_mem hm
    obtain ⟨h2, h3⟩ := get_some h1
    have h4 := rowW2_sound ho hc (hr e h2) f' hf'
    rw [h3] at h4
    have hu : ∀ i, i < C.m → uncode (code C.m f) i = f i := uncode_code hf
    have h5 := D_int ho hc (uncode (code C.m f)) f' fun i _ => uncode_lt _ i
    rw [crel_congr d hu fun _ _ => rfl, P0_congr d hu fun _ _ => rfl] at h5
    have h6 : ((2 ^ C.c : Nat) : Int) = 2 ^ C.c := by simp
    rw [← h6] at h5
    have h7 := Int.ofNat_le.mpr h4
    simp only [Int.natCast_add, Int.natCast_mul] at h7
    simp only [Int.mul_sub, Int.mul_one]; omega
  · have h1 := (ineqX_all ho hc hL hk f hf).resolve_left hm f' hf'
    have hm' : code C.m f ∉ L'.map Opt.c := fun h => by
      obtain ⟨e, h2, h3⟩ := List.mem_map.mp h
      exact hm (h3 ▸ hs e h2)
    rw [sgn_none hm, sgn_none hm']
    unfold Ineq at h1
    show (C.lam : Int) + (C.P0 d f f' + (mu * 0 + nu * 0)) ≤ _
    omega

/-- the sum of the two cluster terms -/
def W2 (m mu nu : Nat) (L L' : List Opt) (x y : Ty m) : Int := mu * wcl (6 * m) (cno L) (par L) x y + nu * wcl (6 * m) (cno L') (par L') x y
theorem W2_eq {m mu nu : Nat} {L L' : List Opt} (hg : ∀ e, e ∈ L → e.g < m ∧ e.k < 6) (hg' : ∀ e, e ∈ L' → e.g < m ∧ e.k < 6) (x y : Ty m) :
    W2 m mu nu L L' x y = mu * ((sgn L m (dist x y) (code m (rel x)) (code m (rel y)) : Int) - 1) + nu * ((sgn L' m (dist x y) (code m (rel x)) (code m (rel y)) : Int) - 1) := by
  unfold W2; rw [wcl_sgn hg, wcl_sgn hg']

/-- the inequality with the cluster terms for all pairs of types -/
theorem all_pairsW2 (ho : C.Ok) (hG : Geo C.m) (mu nu : Nat) (L L' : List Opt) (hL : C.closed (L.map Opt.c) = true) (hs : ∀ e, e ∈ L' → e.c ∈ L.map Opt.c)
    (hg : ∀ e, e ∈ L → e.g < C.m ∧ e.k < 6) (hg' : ∀ e, e ∈ L' → e.g < C.m ∧ e.k < 6)
    (H : ∀ d, 2 * d ≤ C.m → C.cap d = true ∧ C.ChecksX (L.map Opt.c) d ∧ ∀ e, e ∈ L → C.rowW2 mu nu L L' d e.c = true) (x y : Ty C.m) :
    (C.lam : Int) + (C.P x y + W2 C.m mu nu L L' x y) ≤ C.M * (Ty.co x y : Int) := by
  refine ext_dist hG C.lam C.M (fun x y => C.P x y + W2 C.m mu nu L L' x y) (fun x y => ?_) (fun x y h => ?_) x y
  · show C.P x y + W2 C.m mu nu L L' x y = C.P y x + W2 C.m mu nu L L' y x
    unfold W2; rw [P_symm, wcl_symm, wcl_symm (6 * C.m) (cno L')]
  · obtain ⟨hc, hk, hr⟩ := H _ h
    show (C.lam : Int) + (C.P x y + _) ≤ _
    rw [P_eq, W2_eq hg hg']
    exact ineqW2 ho hc hL hs hk hr (rel x) (rel y) (rel_lt x) (rel_lt y)

/-! ### The diagonal -/
/-- The lower bound for a list of types for which the sum of the term `W` is not negative. The diagonal terms are bounded by `D + M q x`. -/
theorem border2 (W : Ty C.m → Ty C.m → Int) (H : ∀ x y : Ty C.m, (C.lam : Int) + (C.P x y + W x y) ≤ C.M * (Ty.co x y : Int)) (al : List Int) (D : Nat) (q : Ty C.m → Int)
    (Hd : ∀ x : Ty C.m, C.P x x + W x x + 2 * C.lin (rel x) C.kT al ≤ D + C.M * q x) (T : List (Ty C.m)) (hW : 0 ≤ dsum W T) :
    (C.lam : Int) * (T.length * T.length) ≤ 2 * (C.M * pairs (fun x y => (Ty.co x y : Int)) T) + (C.lam + D) * T.length + C.M * lsum q T + off C.kT al := by
  let g : Ty C.m → Ty C.m → Int := fun x y => C.M * (Ty.co x y : Int) - (C.lam + (C.P x y + W x y))
  have g0 : ∀ x y, 0 ≤ g x y := fun x y => by have := H x y; show 0 ≤ C.M * (Ty.co x y : Int) - (C.lam + (C.P x y + W x y)); omega
  have h1 : lsum (fun x => g x x) T ≤ dsum g T := lsum_mono fun x hx => le_lsum (F := g x) (fun y _ => g0 x y) hx
  have h2 : dsum g T = C.M * dsum (fun x y => (Ty.co x y : Int)) T - (C.lam * (T.length * T.length) + (dsum C.P T + dsum W T)) := by
    have e : dsum (fun x y => g x y + (C.lam + (C.P x y + W x y))) T = dsum (fun x y : Ty C.m => (C.M : Int) * (Ty.co x y : Int)) T := by
      have : (fun x y => g x y + (C.lam + (C.P x y + W x y))) = fun x y : Ty C.m => (C.M : Int) * (Ty.co x y : Int) := by funext x y; show _ - _ + _ = _; omega
      rw [this]
    rw [dsum_add, dsum_add (fun _ _ => (C.lam : Int)) fun x y => C.P x y + W x y, dsum_add C.P W, dsum_const, dsum_smul] at e; omega
  have h3 : lsum (fun x => g x x) T = C.M * lsum (fun x => (Ty.co x x : Int)) T - (C.lam * T.length + lsum (fun x => C.P x x + W x x) T) := by
    have e : lsum (fun x => g x x + (C.lam + (C.P x x + W x x))) T = lsum (fun x : Ty C.m => (C.M : Int) * (Ty.co x x : Int)) T := lsum_ext (fun x => by show _ - _ + _ = _; omega) T
    rw [lsum_add, lsum_add (fun _ => (C.lam : Int)) fun x => C.P x x + W x x, lsum_const, lsum_smul] at e; omega
  have h4 := lsum_mono (L := T) fun x _ => Hd x
  rw [lsum_add (fun x => C.P x x + W x x), lsum_smul, lsum_add (fun _ => (D : Int)), lsum_const, lsum_smul] at h4
  have h5 := squares T C.kT al
  have h6 := dsum_P_ge (C := C) T
  rw [dsum_eq_pairs (fun x y : Ty C.m => (Ty.co x y : Int)) fun x y => by rw [Ty.co_symm]] at h2
  rw [h2, h3] at h1
  have e1 : (C.M : Int) * (2 * pairs (fun x y => (Ty.co x y : Int)) T + lsum (fun x => (Ty.co x x : Int)) T) = 2 * (C.M * pairs (fun x y => (Ty.co x y : Int)) T) + C.M * lsum (fun x => (Ty.co x x : Int)) T := by grind
  have e2 : ((C.lam : Int) + D) * T.length = C.lam * T.length + D * T.length := Int.add_mul _ _ _
  rw [e1] at h1; rw [e2]
  omega

variable (C)
/-- the terms of the two diagonal inequalities that belong to one page, except for the digit of the row -/
noncomputable def dLeaf2 (al al' : List Int) (s : Nat → Bool) : Int × Int := ((C.M : Int) * (cXF C.m s : Int) + 2 * C.lin1 s C.kT al, (C.M : Int) * (cXF C.m s : Int) + 2 * C.lin1 s C.kT al')
noncomputable def dTree2 (al al' : List Int) (q q1 q2 : Nat) : T (Nat × (Int × Int)) C.m :=
  Cert.leaf.zipR (fun x t => (x, t)) C.m (C.leaf 0 q q1 q2) (tabF C.m (C.dLeaf2 al al'))
/-- the two diagonal inequalities for the page function with the index `c`, with the bounds `D` and `D' + M (q c)` -/
noncomputable def dTest2 (mu nu : Nat) (L L' : List Opt) (D D' : Nat) (q : Nat → Nat) (c : Nat) (u v w : Nat × (Int × Int)) : Bool :=
  let e := Nat.add (Nat.add (ent C.b (Nat.add u.1 (Nat.add v.1 (Nat.add w.1 (C.stat 0)))) c) (Nat.add C.lam (Nat.add mu nu))) 0
  let s := Nat.add (Nat.pow 2 C.c) (Nat.add (Nat.mul mu (sgn L C.m 0 c c)) (Nat.mul nu (sgn L' C.m 0 c c)))
  and (decide ((s : Int) + (u.2.1 + (v.2.1 + w.2.1)) ≤ (Nat.add e D : Nat))) (decide ((s : Int) + (u.2.2 + (v.2.2 + w.2.2)) ≤ (Nat.add e (Nat.add D' (Nat.mul C.M (q c))) : Nat)))
/-- the last three a-vertices are on the pages `x`, `y`, `z` -/
noncomputable def dCheck2 (mu nu : Nat) (L L' : List Opt) (al al' : List Int) (D D' : Nat) (q : Nat → Nat) (x y z : Nat) : Bool :=
  all3C (C.dTest2 mu nu L L' D D' q) C.k (C.top3 x y z) (sub3 0 x y z (C.dTree2 al al' 0 1 2)) (sub3 1 x y z (C.dTree2 al al' 1 0 2)) (sub3 2 x y z (C.dTree2 al al' 2 0 1))
variable {C}
theorem look_dTree2 (hm : C.m * C.m < 128) (al al' : List Int) (q q1 q2 : Nat) (s : Nat → Bool) :
    look C.m (C.dTree2 al al' q q1 q2) s = (look C.m (C.leaf 0 q q1 q2) s, ((C.M : Int) * (cX C.m 0 s s : Int) + 2 * C.lin1 s C.kT al, (C.M : Int) * (cX C.m 0 s s : Int) + 2 * C.lin1 s C.kT al')) := by
  unfold dTree2
  rw [Cert.look_zipR, look_tabF C.m (C.dLeaf2 al al') (fun s s' hs => ?_) s]
  · unfold dLeaf2; rw [cXF_eq hm]
  · unfold dLeaf2
    rw [cXF_eq hm, cXF_eq hm, CC.lin1_congr hs, CC.lin1_congr hs, cX_congr C.m 0 s hs]
    have e : cX C.m 0 s s' = cX C.m 0 s' s' := by
      unfold cX; apply BookCrossing.Num.sumN_congr; intro i hi; rw [hs i hi]
    rw [e]
/-- the two inequalities for a page function -/
def Diag2 (C : CC) (mu nu : Nat) (L L' : List Opt) (al al' : List Int) (D D' : Nat) (q : Nat → Nat) (f : Nat → Nat) : Prop :=
  C.P0 0 f f + (mu * ((sgn L C.m 0 (code C.m f) (code C.m f) : Int) - 1) + nu * ((sgn L' C.m 0 (code C.m f) (code C.m f) : Int) - 1)) + 2 * C.lin f C.kT al ≤ D ∧
  C.P0 0 f f + (mu * ((sgn L C.m 0 (code C.m f) (code C.m f) : Int) - 1) + nu * ((sgn L' C.m 0 (code C.m f) (code C.m f) : Int) - 1)) + 2 * C.lin f C.kT al' ≤ D' + C.M * (q (code C.m f) : Int)
theorem dCheck2_sound (hm : C.m * C.m < 128) (ho : C.Ok) (hc : C.cap 0 = true) {mu nu : Nat} {L L' : List Opt}
    {al al' : List Int} {D D' x y z : Nat} {q : Nat → Nat} (h : C.dCheck2 mu nu L L' al al' D D' q x y z = true) (f : Nat → Nat) (hf : ∀ i, i < C.k + 3 → f i < 3)
    (hx : f (C.k + 2) = x) (hy : f (C.k + 1) = y) (hz : f C.k = z) : C.Diag2 mu nu L L' al al' D D' q f := by
  have h1 := all3C_sound _ C.k _ _ _ _ h f fun i hi => hf i (by omega)
  have e0 : look C.k (sub3 0 x y z (C.dTree2 al al' 0 1 2)) (part f 0) = look C.m (C.dTree2 al al' 0 1 2) (part f 0) := look_sub3 (α := Nat × (Int × Int)) (k := C.k) (C.dTree2 al al' 0 1 2) f hx hy hz
  have e1 : look C.k (sub3 1 x y z (C.dTree2 al al' 1 0 2)) (part f 1) = look C.m (C.dTree2 al al' 1 0 2) (part f 1) := look_sub3 (α := Nat × (Int × Int)) (k := C.k) (C.dTree2 al al' 1 0 2) f hx hy hz
  have e2 : look C.k (sub3 2 x y z (C.dTree2 al al' 2 0 1)) (part f 2) = look C.m (C.dTree2 al al' 2 0 1) (part f 2) := look_sub3 (α := Nat × (Int × Int)) (k := C.k) (C.dTree2 al al' 2 0 1) f hx hy hz
  have e3 : C.top3 x y z + code C.k f = code C.m f := by rw [code_top3 f, hx, hy, hz]
  rw [e0, e1, e2, e3, look_dTree2 hm, look_dTree2 hm, look_dTree2 hm] at h1
  have hf : ∀ i, i < C.m → f i < 3 := hf
  have h4 : ent C.b (C.row 0 f) (code C.m f) = C.D 0 f f := by rw [ent_code C.b C.m _ f hf, dig_row ho hc f f hf hf]
  have h2 : (decide (((2 ^ C.c + (mu * sgn L C.m 0 (code C.m f) (code C.m f) + nu * sgn L' C.m 0 (code C.m f) (code C.m f)) : Nat) : Int) + ((C.M : Int) * (cX C.m 0 (part f 0) (part f 0) : Int) + 2 * C.lin1 (part f 0) C.kT al
      + ((C.M : Int) * (cX C.m 0 (part f 1) (part f 1) : Int) + 2 * C.lin1 (part f 1) C.kT al + ((C.M : Int) * (cX C.m 0 (part f 2) (part f 2) : Int) + 2 * C.lin1 (part f 2) C.kT al)))
      ≤ ((ent C.b (C.row 0 f) (code C.m f) + (C.lam + (mu + nu)) + 0 + D : Nat) : Int))
    && decide (((2 ^ C.c + (mu * sgn L C.m 0 (code C.m f) (code C.m f) + nu * sgn L' C.m 0 (code C.m f) (code C.m f)) : Nat) : Int) + ((C.M : Int) * (cX C.m 0 (part f 0) (part f 0) : Int) + 2 * C.lin1 (part f 0) C.kT al'
      + ((C.M : Int) * (cX C.m 0 (part f 1) (part f 1) : Int) + 2 * C.lin1 (part f 1) C.kT al' + ((C.M : Int) * (cX C.m 0 (part f 2) (part f 2) : Int) + 2 * C.lin1 (part f 2) C.kT al')))
      ≤ ((ent C.b (C.row 0 f) (code C.m f) + (C.lam + (mu + nu)) + 0 + (D' + C.M * q (code C.m f)) : Nat) : Int))) = true := h1
  rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq, h4] at h2
  have h3 := D_int ho hc f f hf
  have h5 : ((2 ^ C.c : Nat) : Int) = 2 ^ C.c := by simp
  have h6 := crel_eq C.m 0 f f hf
  rw [← h5, ← h6] at h3
  unfold Diag2
  rw [lin_split (C := C) f C.kT al, lin_split (C := C) f C.kT al']
  simp only [Int.natCast_add, Int.natCast_mul, Int.mul_add, Int.mul_sub, Int.mul_one] at h2 h3 ⊢
  omega

theorem sgn_diag {L : List Opt} {m : Nat} (hg : ∀ e, e ∈ L → e.g < m ∧ e.k < 6) (c : Nat) : sgn L m 0 c c = if c ∈ L.map Opt.c then 2 else 1 := by
  by_cases h : c ∈ L.map Opt.c
  · obtain ⟨e, h1⟩ := get_of_mem h
    have h2 := (hg e (get_some h1).1).1
    rw [ite_eq_left h]
    unfold sgn; rw [h1]
    show sg2 m 0 e e = 2
    have h3 : Nat.mod (Nat.add e.g 0) m = e.g := Nat.mod_eq_of_lt h2
    unfold sg2; rw [h3, Nat.beq_refl, Nat.beq_refl, Nat.beq_refl]; rfl
  · rw [ite_eq_right h, sgn_none h]
/-- both inequalities do not change under permutations of the pages -/
theorem diag2_perm {mu nu : Nat} {L L' : List Opt} (hg : ∀ e, e ∈ L → e.g < C.m ∧ e.k < 6) (hg' : ∀ e, e ∈ L' → e.g < C.m ∧ e.k < 6) {al al' : List Int} {D D' : Nat} {q : Nat → Nat} {f f' : Nat → Nat}
    (h1 : C.P0 0 f' f' = C.P0 0 f f) (h2 : ∀ al, C.lin f' C.kT al = C.lin f C.kT al) (h3 : code C.m f' ∈ L.map Opt.c ↔ code C.m f ∈ L.map Opt.c) (h4 : code C.m f' ∈ L'.map Opt.c ↔ code C.m f ∈ L'.map Opt.c)
    (h5 : q (code C.m f') = q (code C.m f)) (h : C.Diag2 mu nu L L' al al' D D' q f') : C.Diag2 mu nu L L' al al' D D' q f := by
  unfold Diag2 at h ⊢
  have s : ∀ L : List Opt, (∀ e, e ∈ L → e.g < C.m ∧ e.k < 6) → (code C.m f' ∈ L.map Opt.c ↔ code C.m f ∈ L.map Opt.c) → sgn L C.m 0 (code C.m f') (code C.m f') = sgn L C.m 0 (code C.m f) (code C.m f) := by
    intro L hg h3
    rw [sgn_diag hg, sgn_diag hg]
    by_cases h : code C.m f ∈ L.map Opt.c
    · rw [ite_eq_left h, ite_eq_left (h3.mpr h)]
    · rw [ite_eq_right h, ite_eq_right fun h' => h (h3.mp h')]
  rw [h1, h2, h2, h5, s L hg h3, s L' hg' h4] at h; exact h
theorem closed_iff {L : List Nat} (h : C.closed L = true) {f : Nat → Nat} (hf : ∀ i, i < C.m → f i < 3) :
    (code C.m (fun i => swA (f i)) ∈ L ↔ code C.m f ∈ L) ∧ (code C.m (fun i => swB (f i)) ∈ L ↔ code C.m f ∈ L) := by
  constructor
  · refine ⟨(closed_sound h hf).1, fun hm => (closed_sound h (f := fun i => swA (f i)) fun i hi => swA_lt (hf i hi)).1 ?_⟩
    have e : code C.m (fun i => swA (swA (f i))) = code C.m f := code_congr fun i hi => swA_swA (hf i hi)
    rw [e]; exact hm
  · refine ⟨(closed_sound h hf).2, fun hm => (closed_sound h (f := fun i => swB (f i)) fun i hi => swB_lt (hf i hi)).2 ?_⟩
    have e : code C.m (fun i => swB (swB (f i))) = code C.m f := code_congr fun i hi => swB_swB (hf i hi)
    rw [e]; exact hm
/-- a function on the indices of the page functions does not change under permutations of the pages -/
noncomputable def inv2 (m : Nat) (q : Nat → Nat) : Bool := allI (fun c => and (Nat.beq (q (code m fun i => swA (uncode c i))) (q c)) (Nat.beq (q (code m fun i => swB (uncode c i))) (q c))) m 0
theorem inv2_sound {m : Nat} {q : Nat → Nat} (h : inv2 m q = true) (f : Nat → Nat) (hf : ∀ i, i < m → f i < 3) : q (code m fun i => swA (f i)) = q (code m f) ∧ q (code m fun i => swB (f i)) = q (code m f) := by
  have h1 := allI_sound _ m 0 h f hf
  rw [Nat.zero_add] at h1
  have h2 : (Nat.beq (q (code m fun i => swA (uncode (code m f) i))) (q (code m f)) && Nat.beq (q (code m fun i => swB (uncode (code m f) i))) (q (code m f))) = true := h1
  rw [Bool.and_eq_true] at h2
  have e1 : (code m fun i => swA (uncode (code m f) i)) = code m fun i => swA (f i) := code_congr fun i hi => by rw [uncode_code hf i hi]
  have e2 : (code m fun i => swB (uncode (code m f) i)) = code m fun i => swB (f i) := code_congr fun i hi => by rw [uncode_code hf i hi]
  rw [e1, e2] at h2
  exact ⟨Nat.eq_of_beq_eq_true h2.1, Nat.eq_of_beq_eq_true h2.2⟩
/-- the two inequalities for the diagonal, for all types -/
theorem diag2_all (hm : C.m * C.m < 128) (ho : C.Ok) (hc : C.cap 0 = true) {mu nu : Nat} {L L' : List Opt} (hg : ∀ e, e ∈ L → e.g < C.m ∧ e.k < 6) (hg' : ∀ e, e ∈ L' → e.g < C.m ∧ e.k < 6)
    (hL : C.closed (L.map Opt.c) = true) (hL' : C.closed (L'.map Opt.c) = true) {al al' : List Int} {D D' : Nat} {q : Nat → Nat} (hq : inv2 C.m q = true)
    (h0 : C.dCheck2 mu nu L L' al al' D D' q 0 0 0 = true) (h1 : C.dCheck2 mu nu L L' al al' D D' q 0 0 1 = true) (h2 : C.dCheck2 mu nu L L' al al' D D' q 0 1 0 = true)
    (h3 : C.dCheck2 mu nu L L' al al' D D' q 0 1 1 = true) (h4 : C.dCheck2 mu nu L L' al al' D D' q 0 1 2 = true) (x : Ty C.m) :
    C.P x x + W2 C.m mu nu L L' x x + 2 * C.lin (rel x) C.kT al ≤ D ∧ C.P x x + W2 C.m mu nu L L' x x + 2 * C.lin (rel x) C.kT al' ≤ D' + C.M * (q (code C.m (rel x)) : Int) := by
  have d0 : dist x x = 0 := by unfold dist; rw [ite_eq_left (Nat.le_refl _), Nat.sub_self]
  rw [P_eq, W2_eq hg hg', d0]
  refine five_patterns C.k (C.Diag2 mu nu L L' al al' D D' q) (fun f hf h => ?_) (fun f hf h => ?_) (fun x y z hm' f hf hx hy hz => ?_) (rel x) (rel_lt x)
  · exact diag2_perm hg hg' (P0_act (C := C) 0 [true] hf hf) (fun al => lin_swA (C := C) hf C.kT al) (closed_iff hL hf).1 (closed_iff hL' hf).1 (inv2_sound hq f hf).1 h
  · exact diag2_perm hg hg' (P0_act (C := C) 0 [false] hf hf) (fun al => lin_swB (C := C) hf C.kT al) (closed_iff hL hf).2 (closed_iff hL' hf).2 (inv2_sound hq f hf).2 h
  · simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm'
    rcases hm' with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact dCheck2_sound hm ho hc h0 f hf hx hy hz
    · exact dCheck2_sound hm ho hc h1 f hf hx hy hz
    · exact dCheck2_sound hm ho hc h2 f hf hx hy hz
    · exact dCheck2_sound hm ho hc h3 f hf hx hy hz
    · exact dCheck2_sound hm ho hc h4 f hf hx hy hz
end CC
end BookCrossing.Cyclic
