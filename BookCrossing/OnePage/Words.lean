import BookCrossing.OnePage.Terms
/-! The inequality for one page and the ten cyclic orders of four and four vertices. The edge between the vertices `i` and `j` has the number `4 i + j`, a graph is given by sixteen truth values.
All `2 ^ 16` graphs are checked at once: every term of the inequality is packed into one number. -/
namespace BookCrossing.OnePage
open BookCrossing

def cod (i j : Nat) : Nat := Nat.add (Nat.mul 4 i) j
/-- a term: kind of the table, the gaps of two pairs of vertices, and the numbers of the edges that are the arguments of the table -/
structure Tm where
  fam : Nat
  g : Nat
  h : Nat
  sg : List Nat
/-- the same with exchanges instead of the numbers of the edges: first exchanges of the first fourteen arguments, then at most one with the argument 14, and at last the exchange of the arguments `p` and 15 -/
structure Ts where
  fam : Nat
  g : Nat
  h : Nat
  sw : List (Nat × Nat)
  s1 : List (Nat × Nat)
  p : Nat
/-- the last exchange -/
def last (p : Nat) : List (Nat × Nat) := bif Nat.beq p 15 then [] else [(p, 15)]
def Ts.all (s : Ts) : List (Nat × Nat) := last s.p ++ (s.s1 ++ s.sw)

def famF (C : Cert) (fam g h : Nat) (f : Nat → Bool) : Int :=
  match fam with
  | 0 => tabF 5 5 4 (C.t false) g h f
  | _ => tabF 5 5 4 (C.t true) g h f
/-- `F n`; the kernel evaluates `n` first, and then finds the results for equal numbers `n` in its cache -/
def lit20 (n : Nat) (F : Nat → Nat) : Nat :=
  match n with
  | 0 => F 0 | 1 => F 1 | 2 => F 2 | 3 => F 3 | 4 => F 4 | 5 => F 5 | 6 => F 6 | 7 => F 7 | 8 => F 8 | 9 => F 9
  | 10 => F 10 | 11 => F 11 | 12 => F 12 | 13 => F 13 | 14 => F 14 | 15 => F 15 | 16 => F 16 | 17 => F 17 | 18 => F 18 | 19 => F 19
  | n => F n
theorem lit20_eq (n : Nat) (F : Nat → Nat) : lit20 n F = F n := by unfold lit20; split <;> rfl
def famN (C : Cert) (fam g h : Nat) : Nat := lit20 g fun g => lit20 h fun h =>
  match fam with
  | 0 => tabT 5 5 g h 4 (C.t false)
  | _ => tabT 5 5 g h 4 (C.t true)
def shortC (C : Cert) : Bool := short 4 (C.t false) && short 4 (C.t true)
theorem fam_bound (C : Cert) (hC : shortC C = true) (fam g h : Nat) (f : Nat → Bool) : 0 ≤ (CC : Int) + famF C fam g h f ∧ (CC : Int) + famF C fam g h f < 549755813888 := by
  unfold shortC at hC
  rw [Bool.and_eq_true] at hC
  match fam with
  | 0 => exact tabF_bound 5 5 4 _ hC.1 g h f
  | _ + 1 => exact tabF_bound 5 5 4 _ hC.2 g h f
theorem fam_pack (C : Cert) (hC : shortC C = true) (fam g : Nat) {h : Nat} (hh : h < 32) :
    pack 48 14 (fun f => ((CC : Int) + famF C fam g h f).toNat) = famN C fam g h := by
  unfold shortC at hC
  rw [Bool.and_eq_true] at hC
  unfold famN
  rw [lit20_eq, lit20_eq]
  match fam with
  | 0 => exact tabT_eq rot_ok g hh 4 (C.t false) hC.1
  | n + 1 => exact tabT_eq rot_ok g hh 4 (C.t true) hC.2

/-! ## The terms for given positions -/
/-- a term with the smaller gap first, and with the smaller edge first if both gaps are the same; `s` and `s'` are the edges without influence -/
def nrm (fam g h : Nat) (u v r s s' : List Nat) : Tm :=
  bif Nat.blt g h || (Nat.beq g h && Nat.blt (ent u 0) (ent v 0)) then ⟨fam, g, h, u ++ (v ++ (r ++ s))⟩ else ⟨fam, h, g, v ++ (u ++ (r ++ s'))⟩
section
variable (xa xb : Nat → Nat)
def l1 (w : Bool) (i0 i1 i2 i3 j0 j1 j2 j3 : Nat) : List Tm :=
  bif srt (xa i0) (bif w then xb j0 else xa i1) (bif w then xa i1 else xb j0) (xb j1) then
    [nrm (bif w then 1 else 0) (gap44 (xa i0) (bif w then xb j0 else xa i1) (bif w then xa i1 else xb j0) (xb j1) (xa i2) (xb j2)) (gap44 (xa i0) (bif w then xb j0 else xa i1) (bif w then xa i1 else xb j0) (xb j1) (xa i3) (xb j3))
      [cod i2 j0, cod i2 j1, cod i0 j2, cod i1 j2, cod i2 j2] [cod i3 j0, cod i3 j1, cod i0 j3, cod i1 j3, cod i3 j3] [cod i0 j0, cod i0 j1, cod i1 j0, cod i1 j1] [cod i2 j3, cod i3 j2] [cod i3 j2, cod i2 j3]]
  else []
def lt (i0 i1 i2 i3 j0 j1 j2 j3 : Nat) : List Tm := l1 xa xb false i0 i1 i2 i3 j0 j1 j2 j3 ++ l1 xa xb true i0 i1 i2 i3 j0 j1 j2 j3
/-- pairs of edges that cross -/
def lx (i0 i1 _i2 _i3 j0 j1 _j2 _j3 : Nat) : List (Nat × Nat) := bif crs (xa i0) (xb j0) (xa i1) (xb j1) then [(cod i0 j0, cod i1 j1)] else []
end
def ord4 : List (Nat × Nat × Nat × Nat) :=
  [(0, 1, 2, 3), (0, 1, 3, 2), (0, 2, 1, 3), (0, 2, 3, 1), (0, 3, 1, 2), (0, 3, 2, 1), (1, 0, 2, 3), (1, 0, 3, 2), (1, 2, 0, 3), (1, 2, 3, 0), (1, 3, 0, 2), (1, 3, 2, 0),
   (2, 0, 1, 3), (2, 0, 3, 1), (2, 1, 0, 3), (2, 1, 3, 0), (2, 3, 0, 1), (2, 3, 1, 0), (3, 0, 1, 2), (3, 0, 2, 1), (3, 1, 0, 2), (3, 1, 2, 0), (3, 2, 0, 1), (3, 2, 1, 0)]
/-- all orders of the names -/
def allO {α : Type} (l : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → List α) : List α :=
  ord4.flatMap fun a => ord4.flatMap fun b => l a.1 a.2.1 a.2.2.1 a.2.2.2 b.1 b.2.1 b.2.2.1 b.2.2.2
theorem lsum_flatMap {α β : Type} (F : β → Int) (g : α → List β) : ∀ L : List α, lsum F (L.flatMap g) = lsum (fun a => lsum F (g a)) L
  | [] => rfl
  | a :: L => by rw [List.flatMap_cons, lsum_append, lsum_flatMap F g L]; rfl
theorem ord4_sum (F : Nat → Nat → Nat → Nat → Int) : lsum (fun a : Nat × Nat × Nat × Nat => F a.1 a.2.1 a.2.2.1 a.2.2.2) ord4 = sym4 F 0 1 2 3 := by
  simp only [ord4, lsum, sym4, sym3]; omega
theorem allO_sum {α : Type} (V : α → Int) (l : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → List α) :
    lsum V (allO l) = sym (fun i0 i1 i2 i3 j0 j1 j2 j3 => lsum V (l i0 i1 i2 i3 j0 j1 j2 j3)) 0 1 2 3 0 1 2 3 := by
  unfold allO sym
  rw [lsum_flatMap, ← ord4_sum]
  exact lsum_ext (fun a => by rw [lsum_flatMap]; exact ord4_sum fun b0 b1 b2 b3 => lsum V (l a.1 a.2.1 a.2.2.1 a.2.2.2 b0 b1 b2 b3)) _

/-! ## Values of the terms -/
theorem bl_left : ∀ (u l : List Bool) (n : Nat), n < u.length → bl (u ++ l) n = bl u n
  | [], _, _, h => absurd h (Nat.not_lt_zero _)
  | _ :: _, _, 0, _ => rfl
  | _ :: u, l, n + 1, h => bl_left u l n (Nat.lt_of_succ_lt_succ h)
theorem bl_right : ∀ (u l : List Bool) (n : Nat), bl (u ++ l) (n + u.length) = bl l n
  | [], _, _ => rfl
  | _ :: u, l, n => bl_right u l n
theorem tab_bl (m q d : Nat) (t : T (List Nat) d) (g h : Nat) (u v r s : List Bool) (hu : u.length = m) (hv : v.length = m) (hr : r.length = d) :
    tabF m q d t g h (bl (u ++ (v ++ (r ++ s)))) = gram m q (look d t (bl r)) g h (bl u) (bl v) := by
  subst hu; subst hr
  have e1 : ∀ n, bl (u ++ (v ++ (r ++ s))) (n + u.length) = bl (v ++ (r ++ s)) n := fun n => bl_right u _ n
  unfold tabF
  rw [gram_congr u.length q _ g h (f1 := bl u) (f1' := bl v) (fun n hn => bl_left u _ n hn) (fun n hn => by rw [e1]; exact bl_left v _ n (by omega))]
  congr 1
  apply look_congr
  intro n hn
  rw [show n + (u.length + u.length) = (n + v.length) + u.length by omega, e1, bl_right v]
  exact bl_left r s n hn
def valT (C : Cert) (f : Nat → Bool) (t : Tm) : Int := famF C t.fam t.g t.h (bl (t.sg.map f))
theorem nrm_val (C : Cert) (f : Nat → Bool) (fam m q d : Nat) (t : T (List Nat) d) (hf : ∀ g h f, famF C fam g h f = tabF m q d t g h f) (g h : Nat) (u v r s s' : List Nat)
    (hu : u.length = m) (hv : v.length = m) (hr : r.length = d) :
    valT C f (nrm fam g h u v r s s') = gram m q (look d t (bl (r.map f))) g h (bl (u.map f)) (bl (v.map f)) := by
  unfold nrm
  cases Nat.blt g h || (Nat.beq g h && Nat.blt (ent u 0) (ent v 0))
  · show famF C fam h g (bl ((v ++ (u ++ (r ++ s'))).map f)) = _
    rw [hf, List.map_append, List.map_append, List.map_append, tab_bl m q d t h g _ _ _ _ (by simp [hv]) (by simp [hu]) (by simp [hr]), gram_comm]
  · show famF C fam g h (bl ((u ++ (v ++ (r ++ s))).map f)) = _
    rw [hf, List.map_append, List.map_append, List.map_append, tab_bl m q d t g h _ _ _ _ (by simp [hu]) (by simp [hv]) (by simp [hr])]
theorem lsum_one {α : Type} (V : α → Int) (a : α) : lsum V [a] = V a := by simp [lsum]
section
variable (C : Cert) (xa xb : Nat → Nat) (f : Nat → Bool)
theorem l1_val (w : Bool) (i0 i1 i2 i3 j0 j1 j2 j3 : Nat) : lsum (valT C f) (l1 xa xb w i0 i1 i2 i3 j0 j1 j2 j3) = T1 C xa xb (fun i j => f (cod i j)) w i0 i1 i2 i3 j0 j1 j2 j3 := by
  unfold l1 T1
  generalize (bif w then xb j0 else xa i1) = r1
  generalize (bif w then xa i1 else xb j0) = r2
  cases srt (xa i0) r1 r2 (xb j1)
  · rfl
  · simp only [Bool.cond_true, lsum_one]
    cases w
    · exact nrm_val C f 0 5 5 4 (C.t false) (fun _ _ _ => rfl) _ _ [cod i2 j0, cod i2 j1, cod i0 j2, cod i1 j2, cod i2 j2] [cod i3 j0, cod i3 j1, cod i0 j3, cod i1 j3, cod i3 j3] [cod i0 j0, cod i0 j1, cod i1 j0, cod i1 j1] _ _ rfl rfl rfl
    · exact nrm_val C f 1 5 5 4 (C.t true) (fun _ _ _ => rfl) _ _ [cod i2 j0, cod i2 j1, cod i0 j2, cod i1 j2, cod i2 j2] [cod i3 j0, cod i3 j1, cod i0 j3, cod i1 j3, cod i3 j3] [cod i0 j0, cod i0 j1, cod i1 j0, cod i1 j1] _ _ rfl rfl rfl
theorem lt_val (i0 i1 i2 i3 j0 j1 j2 j3 : Nat) : lsum (valT C f) (lt xa xb i0 i1 i2 i3 j0 j1 j2 j3) = SQ C xa xb (fun i j => f (cod i j)) i0 i1 i2 i3 j0 j1 j2 j3 := by
  unfold lt SQ
  rw [lsum_append, l1_val, l1_val]
def valX (p : Nat × Nat) : Int := bif f p.1 && f p.2 then 1 else 0
theorem lx_val (i0 i1 i2 i3 j0 j1 j2 j3 : Nat) : lsum (valX f) (lx xa xb i0 i1 i2 i3 j0 j1 j2 j3) = T0 xa xb (fun i j => f (cod i j)) i0 i1 j0 j1 := by
  unfold lx T0
  cases crs (xa i0) (xb j0) (xa i1) (xb j1)
  · rfl
  · simp only [Bool.cond_true, lsum_one, Bool.true_and]; rfl
theorem SQ_list : sym (SQ C xa xb fun i j => f (cod i j)) 0 1 2 3 0 1 2 3 = lsum (valT C f) (allO (lt xa xb)) := by
  rw [allO_sum]; unfold sym
  exact sym4_ext (fun _ _ _ _ => sym4_ext (fun _ _ _ _ => (lt_val C xa xb f _ _ _ _ _ _ _ _).symm) _ _ _ _) _ _ _ _
theorem T0_list : sym (fun i0 i1 _ _ j0 j1 _ _ => T0 xa xb (fun i j => f (cod i j)) i0 i1 j0 j1) 0 1 2 3 0 1 2 3 = lsum (valX f) (allO (lx xa xb)) := by
  rw [allO_sum]; unfold sym
  exact sym4_ext (fun _ _ i2 i3 => sym4_ext (fun _ _ j2 j3 => (lx_val xa xb f _ _ i2 i3 _ _ j2 j3).symm) _ _ _ _) _ _ _ _
end

/-! ## Exchanges instead of numbers of edges -/
theorem cidx_ge {d : Nat} : ∀ (L : List (Nat × Nat)) (n : Nat), good d L = true → d ≤ n → cidx L n = n
  | [], _, _, _ => rfl
  | s :: L, n, h, hn => by
    have h' : (Nat.blt s.1 s.2 && Nat.blt s.2 d && good d L) = true := h
    rw [Bool.and_eq_true, Bool.and_eq_true] at h'
    have h1 := lt_of_blt h'.1.1
    have h2 := lt_of_blt h'.1.2
    show tr s (cidx L n) = n
    rw [cidx_ge L n h'.2 hn]
    unfold tr
    rw [beq_ne (show n ≠ s.1 by omega), beq_ne (show n ≠ s.2 by omega)]; rfl
theorem good_mono {d e : Nat} (hde : d ≤ e) {L : List (Nat × Nat)} (h : good d L = true) : good e L = true := by
  unfold good at *
  rw [List.all_eq_true] at *
  intro s hs
  have h1 := h s hs
  rw [Bool.and_eq_true] at *
  have h2 := lt_of_blt h1.2
  exact ⟨h1.1, Nat.ble_eq_true_of_le (Nat.lt_of_lt_of_le h2 hde)⟩
theorem good_append {d : Nat} {L M : List (Nat × Nat)} (h : good d L = true) (h' : good d M = true) : good d (L ++ M) = true := by
  unfold good at *
  rw [List.all_append, h, h']; rfl
theorem comp_append : ∀ (L M : List (Nat × Nat)) (f : Nat → Bool), comp (L ++ M) f = comp M (comp L f)
  | [], _, _ => rfl
  | _ :: L, M, _ => comp_append L M _
theorem cidx_lt {d : Nat} : ∀ (L : List (Nat × Nat)) (n : Nat), good d L = true → n < d → cidx L n < d
  | [], _, _, hn => hn
  | s :: L, n, h, hn => by
    have h' : (Nat.blt s.1 s.2 && Nat.blt s.2 d && good d L) = true := h
    rw [Bool.and_eq_true, Bool.and_eq_true] at h'
    have h1 := lt_of_blt h'.1.1
    have h2 := lt_of_blt h'.1.2
    have ih := cidx_lt L n h'.2 hn
    show tr s (cidx L n) < d
    unfold tr
    cases Nat.beq (cidx L n) s.1
    · cases Nat.beq (cidx L n) s.2
      · exact ih
      · show s.1 < d; omega
    · exact h2
theorem comp_upd {d : Nat} {L : List (Nat × Nat)} (h : good d L = true) (f : Nat → Bool) {n : Nat} (hn : d ≤ n) (x : Bool) : comp L (upd f n x) = upd (comp L f) n x := by
  funext m
  rw [comp_cidx]
  by_cases hm : m = n
  · subst hm
    rw [cidx_ge L m h hn, upd_same, upd_same]
  · rw [upd_ne _ _ hm, comp_cidx]
    apply upd_ne
    rcases Nat.lt_or_ge m d with h1 | h1
    · have := cidx_lt L m h h1; omega
    · rw [cidx_ge L m h h1]; exact hm
/-- the exchanges without the last one, for a function of the first fourteen arguments -/
def permS (s : Ts) (x : Nat) : Nat := perm 48 15 s.s1 (ext 48 14 1 (perm 48 14 s.sw x))
def goodS (s : Ts) : Bool := good 14 s.sw && (good 15 s.s1 && good 16 (last s.p)) && (Nat.blt s.h 32 && Nat.blt s.p 16)
theorem goodS_all {s : Ts} (h : goodS s = true) : good 16 s.all = true := by
  unfold goodS at h
  rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at h
  exact good_append h.1.2.2 (good_append (good_mono (by decide) h.1.2.1) (good_mono (by decide) h.1.1))
theorem goodS_h {s : Ts} (h : goodS s = true) : s.h < 32 ∧ s.p < 16 := by
  unfold goodS at h
  have h1 := (Bool.and_eq_true _ _).mp h
  have h2 := (Bool.and_eq_true _ _).mp h1.2
  exact ⟨lt_of_blt h2.1, lt_of_blt h2.2⟩
theorem local15 {s : Ts} (h : goodS s = true) (F : (Nat → Bool) → Nat) (hl : ∀ f n x, 14 ≤ n → F (upd f n x) = F f) (f : Nat → Bool) (n : Nat) (x : Bool) (hn : 15 ≤ n) :
    F (comp (s.s1 ++ s.sw) (upd f n x)) = F (comp (s.s1 ++ s.sw) f) := by
  unfold goodS at h
  rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at h
  rw [comp_append, comp_append, comp_upd h.1.2.1 f hn x, comp_upd h.1.1 _ (by omega) x, hl _ _ _ (by omega)]
theorem pack_permS {s : Ts} (h : goodS s = true) (F : (Nat → Bool) → Nat) (hF : ∀ f, F f < 2 ^ 48) (hl : ∀ f n x, 14 ≤ n → F (upd f n x) = F f) :
    pack 48 15 (fun f => F (comp (s.s1 ++ s.sw) f)) = permS s (pack 48 14 F) := by
  unfold goodS at h
  rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at h
  obtain ⟨⟨h0, h1, _⟩, _⟩ := h
  have l1 : ∀ f n x, 14 ≤ n → F (comp s.sw (upd f n x)) = F (comp s.sw f) := fun f n x hn => by rw [comp_upd h0 f hn x, hl _ _ _ hn]
  have e1 := pack_perm 48 14 F hF s.sw h0
  have e2 := ext_pack 48 14 (fun f => F (comp s.sw f)) l1 1
  have e3 := pack_perm 48 15 (fun f => F (comp s.sw f)) (fun f => hF _) s.s1 h1
  unfold permS
  rw [← e1, ← e2, ← e3]
  apply pack_congr
  intro f _
  rw [comp_append]
def sixteen : List Nat := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]
theorem mem_sixteen {n : Nat} (h : n < 16) : n ∈ sixteen := by
  have : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 ∨ n = 9 ∨ n = 10 ∨ n = 11 ∨ n = 12 ∨ n = 13 ∨ n = 14 ∨ n = 15 := by omega
  simp [sixteen, this]
def okTm (t : Tm) (s : Ts) : Bool :=
  Nat.beq t.fam s.fam && Nat.beq t.g s.g && Nat.beq t.h s.h && (goodS s && Nat.beq t.sg.length 16) && sixteen.all fun n => Nat.beq (cidx s.all n) (ent t.sg n)
def okL : List Tm → List Ts → Bool
  | [], [] => true
  | t :: L, s :: M => okTm t s && okL L M
  | _, _ => false
def valS (C : Cert) (f : Nat → Bool) (s : Ts) : Int := famF C s.fam s.g s.h (comp s.all f)
theorem bl_map (f : Nat → Bool) : ∀ (l : List Nat) (n : Nat), n < l.length → bl (l.map f) n = f (ent l n)
  | [], _, h => absurd h (Nat.not_lt_zero _)
  | _ :: _, 0, _ => rfl
  | _ :: l, n + 1, h => bl_map f l n (Nat.lt_of_succ_lt_succ h)
theorem bl_out : ∀ (l : List Bool) (n : Nat), l.length ≤ n → bl l n = false
  | [], _, _ => rfl
  | _ :: _, 0, h => absurd h (Nat.not_succ_le_zero _)
  | _ :: l, n + 1, h => bl_out l n (Nat.le_of_succ_le_succ h)
theorem okTm_good {t : Tm} {s : Ts} (h : okTm t s = true) : goodS s = true := by
  unfold okTm at h
  simp only [Bool.and_eq_true] at h
  exact h.1.2.1
theorem okTm_val (C : Cert) {f : Nat → Bool} (hf : Low 16 f) {t : Tm} {s : Ts} (h : okTm t s = true) : valT C f t = valS C f s := by
  have h4 := okTm_good h
  unfold okTm at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, _, h5⟩, h6⟩ := h
  unfold valT valS
  rw [Nat.eq_of_beq_eq_true h1, Nat.eq_of_beq_eq_true h2, Nat.eq_of_beq_eq_true h3]
  congr 1
  have hl := Nat.eq_of_beq_eq_true h5
  funext n
  rw [comp_cidx]
  rcases Nat.lt_or_ge n 16 with hn | hn
  · rw [bl_map f _ n (by omega), Nat.eq_of_beq_eq_true (List.all_eq_true.1 h6 n (mem_sixteen hn))]
  · rw [cidx_ge s.all n (goodS_all h4) hn, hf n hn, bl_out _ n (by rw [List.length_map]; omega)]
theorem okL_good : ∀ (L : List Tm) (M : List Ts), okL L M = true → ∀ s, s ∈ M → goodS s = true
  | [], [], _ => fun _ h => nomatch h
  | t :: L, s :: M, h => by
    have h' : (okTm t s && okL L M) = true := h
    rw [Bool.and_eq_true] at h'
    intro s' hs
    rcases List.mem_cons.1 hs with e | e
    · rw [e]; exact okTm_good h'.1
    · exact okL_good L M h'.2 s' e
  | [], _ :: _, h => nomatch h
  | _ :: _, [], h => nomatch h
theorem okL_val (C : Cert) {f : Nat → Bool} (hf : Low 16 f) : ∀ (L : List Tm) (M : List Ts), okL L M = true → lsum (valT C f) L = lsum (valS C f) M
  | [], [], _ => rfl
  | t :: L, s :: M, h => by
    have h' : (okTm t s && okL L M) = true := h
    rw [Bool.and_eq_true] at h'
    simp only [lsum]; rw [okTm_val C hf h'.1, okL_val C hf L M h'.2]
  | [], _ :: _, h => nomatch h
  | _ :: _, [], h => nomatch h

/-! ## The ten cyclic orders -/
/-- positions of the first part in the ten cyclic orders -/
def wa : Nat → List Nat
  | 0 => [0, 1, 2, 3]
  | 1 => [0, 1, 2, 4]
  | 2 => [0, 1, 2, 5]
  | 3 => [0, 1, 2, 6]
  | 4 => [0, 1, 3, 4]
  | 5 => [0, 1, 3, 5]
  | 6 => [0, 1, 3, 6]
  | 7 => [0, 1, 4, 5]
  | 8 => [0, 1, 4, 6]
  | _ => [0, 2, 4, 6]
def wb : Nat → List Nat
  | 0 => [4, 5, 6, 7]
  | 1 => [3, 5, 6, 7]
  | 2 => [3, 4, 6, 7]
  | 3 => [3, 4, 5, 7]
  | 4 => [2, 5, 6, 7]
  | 5 => [2, 4, 6, 7]
  | 6 => [2, 4, 5, 7]
  | 7 => [2, 3, 6, 7]
  | 8 => [2, 3, 5, 7]
  | _ => [1, 3, 5, 7]
def ten : List Nat := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9]

/-! ## Pairs of edges with a common vertex -/
/-- the 48 pairs of edges with a common vertex -/
def adj : List (Nat × Nat) :=
  [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3), (4, 5), (4, 6), (4, 7), (5, 6), (5, 7), (6, 7), (8, 9), (8, 10), (8, 11), (9, 10), (9, 11), (10, 11), (12, 13), (12, 14), (12, 15), (13, 14), (13, 15), (14, 15), (0, 4), (0, 8), (0, 12), (4, 8), (4, 12), (8, 12), (1, 5), (1, 9), (1, 13), (5, 9), (5, 13), (9, 13), (2, 6), (2, 10), (2, 14), (6, 10), (6, 14), (10, 14), (3, 7), (3, 11), (3, 15), (7, 11), (7, 15), (11, 15)]
theorem adj_ok : ∀ p, p ∈ adj → p.1 ≠ p.2 ∧ p.1 < 16 ∧ p.2 < 16 := by decide
theorem sym4_one (F : Nat → Int) : sym4 (fun a _ _ _ => F a) 0 1 2 3 = 6 * (F 0 + F 1 + F 2 + F 3) := by simp only [sym4, sym3]; omega
theorem sym4_two (F : Nat → Nat → Int) :
    sym4 (fun a b _ _ => F a b) 0 1 2 3 = 2 * (F 0 1 + F 0 2 + F 0 3 + (F 1 0 + F 1 2 + F 1 3) + (F 2 0 + F 2 1 + F 2 3) + (F 3 0 + F 3 1 + F 3 2)) := by
  simp only [sym4, sym3]; omega
theorem U0_list (f : Nat → Bool) : sym (fun i0 i1 _ _ j0 j1 _ _ => U0 (fun i j => f (cod i j)) i0 i1 j0 j1) 0 1 2 3 0 1 2 3 = 24 * lsum (valX f) adj := by
  have h1 : ∀ i0 i1, sym4 (fun j0 j1 _ _ => U0 (fun i j => f (cod i j)) i0 i1 j0 j1) 0 1 2 3 =
      2 * (valX f (cod i0 0, cod i0 1) + valX f (cod i0 0, cod i0 2) + valX f (cod i0 0, cod i0 3) + (valX f (cod i0 1, cod i0 0) + valX f (cod i0 1, cod i0 2) + valX f (cod i0 1, cod i0 3))
        + (valX f (cod i0 2, cod i0 0) + valX f (cod i0 2, cod i0 1) + valX f (cod i0 2, cod i0 3)) + (valX f (cod i0 3, cod i0 0) + valX f (cod i0 3, cod i0 1) + valX f (cod i0 3, cod i0 2)))
      + 6 * (valX f (cod i0 0, cod i1 0) + valX f (cod i0 1, cod i1 1) + valX f (cod i0 2, cod i1 2) + valX f (cod i0 3, cod i1 3)) := by
    intro i0 i1
    rw [← sym4_two fun j0 j1 => valX f (cod i0 j0, cod i0 j1), ← sym4_one fun j0 => valX f (cod i0 j0, cod i1 j0), ← sym4_add]
    rfl
  unfold sym
  rw [sym4_ext (fun i0 i1 _ _ => h1 i0 i1), sym4_add (fun i0 _ _ _ => 2 * (valX f (cod i0 0, cod i0 1) + valX f (cod i0 0, cod i0 2) + valX f (cod i0 0, cod i0 3) + (valX f (cod i0 1, cod i0 0) + valX f (cod i0 1, cod i0 2) + valX f (cod i0 1, cod i0 3))
        + (valX f (cod i0 2, cod i0 0) + valX f (cod i0 2, cod i0 1) + valX f (cod i0 2, cod i0 3)) + (valX f (cod i0 3, cod i0 0) + valX f (cod i0 3, cod i0 1) + valX f (cod i0 3, cod i0 2))))
      (fun i0 i1 _ _ => 6 * (valX f (cod i0 0, cod i1 0) + valX f (cod i0 1, cod i1 1) + valX f (cod i0 2, cod i1 2) + valX f (cod i0 3, cod i1 3))),
    sym4_one fun i0 => 2 * (valX f (cod i0 0, cod i0 1) + valX f (cod i0 0, cod i0 2) + valX f (cod i0 0, cod i0 3) + (valX f (cod i0 1, cod i0 0) + valX f (cod i0 1, cod i0 2) + valX f (cod i0 1, cod i0 3))
        + (valX f (cod i0 2, cod i0 0) + valX f (cod i0 2, cod i0 1) + valX f (cod i0 2, cod i0 3)) + (valX f (cod i0 3, cod i0 0) + valX f (cod i0 3, cod i0 1) + valX f (cod i0 3, cod i0 2))),
    sym4_two fun i0 i1 => 6 * (valX f (cod i0 0, cod i1 0) + valX f (cod i0 1, cod i1 1) + valX f (cod i0 2, cod i1 2) + valX f (cod i0 3, cod i1 3))]
  have c : ∀ a b, valX f (a, b) = valX f (b, a) := fun a b => by unfold valX; rw [Bool.and_comm]
  have e : ∀ i j, cod i j = 4 * i + j := fun _ _ => rfl
  simp only [e, adj, lsum, Nat.mul_zero, Nat.zero_add, Nat.mul_one, Nat.add_zero, Nat.reduceMul, Nat.reduceAdd]
  simp only [c 1 0, c 2 0, c 3 0, c 2 1, c 3 1, c 3 2, c 5 4, c 6 4, c 7 4, c 6 5, c 7 5, c 7 6, c 9 8, c 10 8, c 11 8, c 10 9, c 11 9, c 11 10, c 13 12, c 14 12, c 15 12, c 14 13, c 15 13, c 15 14, c 4 0, c 8 0, c 12 0, c 8 4, c 12 4, c 12 8, c 5 1, c 9 1, c 13 1, c 9 5, c 13 5, c 13 9, c 6 2, c 10 2, c 14 2, c 10 6, c 14 6, c 14 10, c 7 3, c 11 3, c 15 3, c 11 7, c 15 7, c 15 11]
  omega
end BookCrossing.OnePage
