import BookCrossing.Flag.Mask
/-! Rearrangement of a number whose digits belong to the pages of `n` edges: the variable at place `k` becomes the page of the edge `es k`.
A list of steps says in which order this is done. A list that has been checked by `okSched` gives the correct number for all pages. -/
namespace BookCrossing.Flag
open BookCrossing BookCrossing.Num

/-- `f i e M`: the variable at place `i` is the page of the edge `e`. `m i j M`: the variable at place `i` is moved to place `j`. In both cases `M` contains the other places that are used. -/
inductive Step where
  | f (i e : Nat) (M : List Nat)
  | m (i j : Nat) (M : List Nat)

noncomputable def mk (L : List Nat) : Nat := List.rec (motive := fun _ => Nat) msk (fun i _ X => jo (sp i) X X X) L
def fr (p0 p1 p2 i e M X : Nat) : Nat := jo (sp e) (cp (Nat.mul (sp i) p0) M X) (cp (Nat.mul (sp i) p1) M X) (cp (Nat.mul (sp i) p2) M X)
noncomputable def step (q v : Nat → Nat) (s : Step) (X : Nat) : Nat :=
  Step.rec (motive := fun _ => Nat) (fun i e M => bif Nat.blt e 8 then fr (q 0) (q 1) (q 2) i e (mk M) X else cp (Nat.mul (sp i) (q (v e))) (mk M) X) (fun i j M => fr 0 1 2 i j (mk M) X) s
/-- all steps one after the other; `q` gives the names of the pages, `v` the pages of the edges from number 8 on -/
noncomputable def run (S : List Step) (q v : Nat → Nat) : Nat → Nat := List.rec (motive := fun _ => Nat → Nat) (fun X => X) (fun s _ ih X => ih (step q v s X)) S

/-! ## The check of a list of steps -/
def elt (j : Nat) : List Nat → Bool
  | [] => false
  | i :: L => Nat.beq j i || elt j L
/-- decreasing list of numbers below `d` -/
def dec : Nat → List Nat → Bool
  | _, [] => true
  | d, i :: L => Nat.blt i d && dec i L
/-- The numbers `s < 20` stand for the variable at place `s`, the number `20 + e` for the page of the edge `e`; this is the place where it can be found (99: nowhere, the page is fixed). -/
def ps (s : Nat) : Nat := bif Nat.blt s 20 then s else bif Nat.blt (Nat.sub s 20) 8 then Nat.sub s 20 else 99
def nine : List Nat := [0, 1, 2, 3, 4, 5, 6, 7, 8]
def chk (loc Oc M : List Nat) (i : Nat) : Bool :=
  Nat.blt i 9 && (elt i Oc && (dec 9 M && (nine.all (fun j => elt j M == (elt j Oc && !(Nat.beq j i))) && (loc.all (fun s => Nat.beq s i || !(Nat.beq (ps s) i)) && loc.all (fun s => Nat.beq (ps s) 99 || elt (ps s) Oc)))))
def nxt (i t : Nat) (loc : List Nat) : List Nat := loc.map fun s => bif Nat.beq s i then t else s
def okSt (es : List Nat) : List Step → List Nat → List Nat → Bool
  | [], loc, Oc => loc == es.map (fun e => 20 + e) && nine.all (fun j => elt j Oc == (Nat.blt j 8 && elt j es))
  | .f i e M :: S, loc, Oc => chk loc Oc M i && (bif Nat.blt e 8 then !(elt e M) && okSt es S (nxt i (20 + e) loc) (e :: M) else okSt es S (nxt i (20 + e) loc) M)
  | .m i j M :: S, loc, Oc => chk loc Oc M i && (Nat.blt j 9 && (!(elt j M) && okSt es S (nxt i j loc) (j :: M)))
def okSched (n : Nat) (es : List Nat) (S : List Step) : Bool :=
  Nat.ble n 8 && (Nat.beq es.length n && okSt es S (List.range n) (down n))

/-! ## Correctness -/
theorem blt_true {a b : Nat} : Nat.blt a b = true ↔ a < b := ⟨fun h => Nat.le_of_ble_eq_true h, fun h => Nat.ble_eq_true_of_le h⟩
theorem blt_false {a b : Nat} : Nat.blt a b = false ↔ b ≤ a := by
  constructor
  · intro h
    rcases Nat.lt_or_ge a b with c | c
    · rw [blt_true.2 c] at h; cases h
    · exact c
  · intro h
    cases e : Nat.blt a b
    · rfl
    · have := blt_true.1 e; omega
theorem mem_nine {j : Nat} (h : j < 9) : j ∈ nine := by
  have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 := by omega
  simpa [nine] using this
theorem dec_elt : ∀ (L : List Nat) {d j : Nat}, dec d L = true → d ≤ j → elt j L = false
  | [], _, _, _, _ => rfl
  | i :: L, d, j, h, hj => by
    simp only [dec, Bool.and_eq_true] at h
    have h1 := blt_true.1 h.1
    simp only [elt, beq_ne (by omega : j ≠ i), Bool.false_or]
    exact dec_elt L h.2 (by omega)
theorem dec_mono {L : List Nat} {d d' : Nat} (h : dec d L = true) (hd : d ≤ d') : dec d' L = true := by
  cases L with
  | nil => rfl
  | cons i L =>
    simp only [dec, Bool.and_eq_true] at h ⊢
    exact ⟨blt_true.2 (by have := blt_true.1 h.1; omega), h.2⟩
theorem mk_eq (f : Nat → Nat) : ∀ (d : Nat) (L : List Nat), dec d L = true → mk L = N (fun j => elt j L) d (fun _ => msk) f
  | 0, [], _ => rfl
  | 0, i :: L, h => by
    simp only [dec, Bool.and_eq_true] at h
    exact absurd (blt_true.1 h.1) (Nat.not_lt_zero _)
  | d + 1, [], _ => by
    show _ = bif false then _ else _
    exact mk_eq f d [] rfl
  | d + 1, i :: L, h => by
    simp only [dec, Bool.and_eq_true] at h
    have h1 := blt_true.1 h.1
    by_cases e : i = d
    · subst e
      have hc : ∀ g, N (fun j => elt j (i :: L)) i (fun _ => msk) g = mk L := by
        intro g
        rw [N_mcongr (m' := fun j => elt j L) i (fun j hj => by simp [elt, beq_ne (by omega : j ≠ i)]), mk_eq g i L h.2]
      have ht : elt i (i :: L) = true := by simp [elt, Nat.beq_refl]
      simp only [N, ht, Bool.cond_true, hc]
      exact jo_eq i _ _ _
    · have hd : dec d (i :: L) = true := by
        simp only [dec, Bool.and_eq_true]
        exact ⟨blt_true.2 (by omega), h.2⟩
      have hf : elt d (i :: L) = false := dec_elt _ hd (Nat.le_refl d)
      simp only [N, hf, Bool.cond_false]
      exact mk_eq f d (i :: L) hd

theorem nxt_length (i t : Nat) (loc : List Nat) : (nxt i t loc).length = loc.length := List.length_map ..
section
variable (q v : Nat → Nat)
/-- the value that belongs to the number `s` -/
def rd (s : Nat) (g : Nat → Nat) : Nat := bif Nat.blt s 20 then g s else q (bif Nat.blt (Nat.sub s 20) 8 then g (Nat.sub s 20) else v (Nat.sub s 20))
theorem rd_upd {s i : Nat} (h : ps s ≠ i) (g : Nat → Nat) (x : Nat) : rd q v s (upd g i x) = rd q v s g := by
  unfold rd ps at *
  cases h1 : Nat.blt s 20
  · rw [h1] at h
    cases h2 : Nat.blt (Nat.sub s 20) 8
    · rfl
    · rw [h2] at h; simp only [Bool.cond_true, Bool.cond_false] at h ⊢; rw [upd_ne h]
  · rw [h1] at h; simp only [Bool.cond_true] at h ⊢; rw [upd_ne h]
theorem rd_edge (e : Nat) (g : Nat → Nat) : rd q v (20 + e) g = q (bif Nat.blt e 8 then g e else v e) := by
  have h1 : Nat.blt (20 + e) 20 = false := blt_false.2 (by omega)
  have h2 : Nat.sub (20 + e) 20 = e := by show 20 + e - 20 = e; omega
  simp only [rd, h1, h2, Bool.cond_false]

variable {n : Nat} (D : (Nat → Nat) → Nat) (hD : ∀ u, D u < 2 ^ 48) (hn : ∀ u u' : Nat → Nat, (∀ k, k < n → u k = u' k) → D u = D u')
def Fl (loc : List Nat) (g : Nat → Nat) : Nat := D fun k => rd q v (loc.getD k 0) g
theorem getD_mem {loc : List Nat} {k : Nat} (hk : k < loc.length) : loc.getD k 0 ∈ loc := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]; exact List.getElem_mem hk
theorem getD_nxt {loc : List Nat} {k : Nat} (hk : k < loc.length) (i t : Nat) : (nxt i t loc).getD k 0 = bif Nat.beq (loc.getD k 0) i then t else loc.getD k 0 := by
  unfold nxt
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hk]; rfl

theorem chk_spec {loc Oc M : List Nat} {i : Nat} (h : chk loc Oc M i = true) :
    i < 9 ∧ elt i Oc = true ∧ dec 9 M = true ∧ (∀ j, j < 9 → elt j M = (elt j Oc && !(Nat.beq j i))) ∧ (∀ s, s ∈ loc → s ≠ i → ps s ≠ i) ∧ (∀ s, s ∈ loc → ps s ≠ 99 → elt (ps s) Oc = true) := by
  simp only [chk, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  refine ⟨blt_true.1 h1, h2, h3, fun j hj => by simpa using h4 j (mem_nine hj), fun s hs hsi c => ?_, fun s hs c => ?_⟩
  · have := h5 s hs
    rw [beq_ne hsi, c, Nat.beq_refl] at this; simp at this
  · have := h6 s hs
    rw [beq_ne c] at this; simpa using this
include hD hn
/-- a variable is moved; its values get new names -/
theorem mv_ok {loc Oc M : List Nat} {i e t : Nat} (h : chk loc Oc M i = true) (hl : loc.length = n) (he : e < 9) (hM : elt e M = false) (r : Nat → Nat) (hr : ∀ a, a < 3 → r a < 3)
    (ht : ∀ g, rd q v t g = r (g e)) {X : Nat} (hX : X = N (fun j => elt j Oc) 9 (Fl q v D loc) v) :
    fr (r 0) (r 1) (r 2) i e (mk M) X = N (fun j => elt j (e :: M)) 9 (Fl q v D (nxt i t loc)) v := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := chk_spec h
  have hF : ∀ g, Fl q v D loc g < 2 ^ 48 := fun g => hD _
  have hm : mk M = N (del (fun j => elt j Oc) i) 9 (fun _ => msk) v := by
    rw [mk_eq v 9 M h3]
    exact N_mcongr 9 (fun j hj => h4 j hj) _ _
  have hs : ∀ (x : Nat) (g : Nat → Nat), Fl q v D loc (upd g i (r x)) = Fl q v D (nxt i t loc) (upd g e x) := by
    intro x g
    refine hn _ _ fun k hk => ?_
    rw [← hl] at hk
    have hmem := getD_mem hk
    show rd q v (loc.getD k 0) (upd g i (r x)) = rd q v ((nxt i t loc).getD k 0) (upd g e x)
    rw [getD_nxt hk]
    generalize loc.getD k 0 = s at hmem
    by_cases c : s = i
    · subst c
      rw [Nat.beq_refl, Bool.cond_true, ht, upd_self]
      have : Nat.blt s 20 = true := blt_true.2 (by omega)
      simp only [rd, this, Bool.cond_true, upd_self]
    · have c1 := h5 s hmem c
      rw [beq_ne c, Bool.cond_false, rd_upd q v c1, rd_upd]
      intro c2
      by_cases c3 : ps s = 99
      · omega
      · have c4 := h6 s hmem c3
        have c5 := h4 e he
        rw [hM, ← c2, c4, beq_ne c1] at c5; simp at c5
  have key : ∀ x, x < 3 → cp (Nat.mul (sp i) (r x)) (mk M) X = N (fun j => elt j M) 9 (fun g => Fl q v D (nxt i t loc) (upd g e x)) v := by
    intro x hx
    rw [hX, hm, cp_eq (m := fun j => elt j Oc) h2 h1 hF v (hr x hx), N_ext_fun (hs x)]
    exact N_mcongr 9 (fun j hj => (h4 j hj).symm) _ _
  unfold fr
  rw [key 0 (by decide), key 1 (by decide), key 2 (by decide), N_join (m := fun j => elt j M) hM he]
  have : ins (fun j => elt j M) e = fun j => elt j (e :: M) := funext fun j => Bool.or_comm _ _
  rw [this]
/-- the value of a variable is known -/
theorem fix_ok {loc Oc M : List Nat} {i t a : Nat} (h : chk loc Oc M i = true) (hl : loc.length = n) (ha : a < 3) (ht : ∀ g, rd q v t g = a)
    {X : Nat} (hX : X = N (fun j => elt j Oc) 9 (Fl q v D loc) v) : cp (Nat.mul (sp i) a) (mk M) X = N (fun j => elt j M) 9 (Fl q v D (nxt i t loc)) v := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := chk_spec h
  have hF : ∀ g, Fl q v D loc g < 2 ^ 48 := fun g => hD _
  have hm : mk M = N (del (fun j => elt j Oc) i) 9 (fun _ => msk) v := by
    rw [mk_eq v 9 M h3]
    exact N_mcongr 9 (fun j hj => h4 j hj) _ _
  have hs : ∀ (g : Nat → Nat), Fl q v D loc (upd g i a) = Fl q v D (nxt i t loc) g := by
    intro g
    refine hn _ _ fun k hk => ?_
    rw [← hl] at hk
    have hmem := getD_mem hk
    show rd q v (loc.getD k 0) (upd g i a) = rd q v ((nxt i t loc).getD k 0) g
    rw [getD_nxt hk]
    generalize loc.getD k 0 = s at hmem
    by_cases c : s = i
    · subst c
      rw [Nat.beq_refl, Bool.cond_true, ht]
      have : Nat.blt s 20 = true := blt_true.2 (by omega)
      simp only [rd, this, Bool.cond_true, upd_self]
    · rw [beq_ne c, Bool.cond_false, rd_upd q v (h5 s hmem c)]
  rw [hX, hm, cp_eq (m := fun j => elt j Oc) h2 h1 hF v ha, N_ext_fun hs]
  exact N_mcongr 9 (fun j hj => (h4 j hj).symm) _ _
theorem run_ok (hq : ∀ a, a < 3 → q a < 3) (hv : ∀ e, v e < 3) {es : List Nat} (hes : es.length = n) : ∀ (S : List Step) (loc Oc : List Nat) (X : Nat), okSt es S loc Oc = true → loc.length = n →
    X = N (fun j => elt j Oc) 9 (Fl q v D loc) v → run S q v X = N (fun j => Nat.blt j 8 && elt j es) 9 (Fl q v D (es.map fun e => 20 + e)) v
  | [], loc, Oc, X, h, _, hX => by
    simp only [okSt, Bool.and_eq_true, List.all_eq_true] at h
    have h1 : loc = es.map fun e => 20 + e := eq_of_beq h.1
    show X = _
    rw [hX, h1]
    exact N_mcongr 9 (fun j hj => by simpa using h.2 j (mem_nine hj)) _ _
  | .f i e M :: S, loc, Oc, X, h, hl, hX => by
    simp only [okSt, Bool.and_eq_true] at h
    show run S q v (step q v (.f i e M) X) = _
    show run S q v (bif Nat.blt e 8 then fr (q 0) (q 1) (q 2) i e (mk M) X else cp (Nat.mul (sp i) (q (v e))) (mk M) X) = _
    cases he : Nat.blt e 8
    · have h2 := h.2
      rw [he] at h2
      simp only [Bool.cond_false] at h2 ⊢
      refine run_ok hq hv hes S _ _ _ h2 ((nxt_length _ _ _).trans hl) ?_
      exact fix_ok q v D hD hn h.1 hl (hq _ (hv e)) (fun g => by rw [rd_edge, he]; rfl) hX
    · have h2 := h.2
      rw [he] at h2
      simp only [Bool.cond_true, Bool.and_eq_true, Bool.not_eq_true'] at h2 ⊢
      refine run_ok hq hv hes S _ _ _ h2.2 ((nxt_length _ _ _).trans hl) ?_
      exact mv_ok q v D hD hn h.1 hl (by have := blt_true.1 he; omega) h2.1 q hq (fun g => by rw [rd_edge, he]; rfl) hX
  | .m i j M :: S, loc, Oc, X, h, hl, hX => by
    simp only [okSt, Bool.and_eq_true, Bool.not_eq_true'] at h
    have hj := blt_true.1 h.2.1
    refine run_ok hq hv hes S _ _ _ h.2.2.2 ((nxt_length _ _ _).trans hl) ?_
    refine mv_ok q v D hD hn h.1 hl hj h.2.2.1 (fun x => x) (fun _ h => h) (fun g => ?_) hX
    have : Nat.blt j 20 = true := blt_true.2 (by omega)
    simp only [rd, this, Bool.cond_true]
end

/-! ## Sums over the pages of a list of edges -/
theorem N_none {m : Nat → Bool} (h : ∀ j, m j = false) (K : (Nat → Nat) → Nat) (f : Nat → Nat) : ∀ d, N m d K f = K f
  | 0 => rfl
  | d + 1 => by simp only [N, h, Bool.cond_false, N_none h K f d]
theorem elt_mem {j : Nat} : ∀ {L : List Nat}, elt j L = true ↔ j ∈ L
  | [] => by simp [elt]
  | i :: L => by
    simp only [elt, Bool.or_eq_true, elt_mem (L := L), List.mem_cons]
    constructor
    · rintro (h | h)
      · exact Or.inl (Nat.eq_of_beq_eq_true h)
      · exact Or.inr h
    · rintro (h | h)
      · exact Or.inl (by rw [h]; exact Nat.beq_refl i)
      · exact Or.inr h
theorem PS_eq_N : ∀ (L : List Nat), L.Nodup → ∀ (K : (Nat → Nat) → Nat) (f : Nat → Nat), PS L (fun g => (K g : Int)) f = ((N (fun j => Nat.blt j 8 && elt j L) 9 K f : Nat) : Int)
  | [], _, K, f => by rw [N_none (fun j => by simp [elt])]; rfl
  | e :: L, h, K, f => by
    obtain ⟨h1, h2⟩ := List.nodup_cons.1 h
    have h3 : elt e L = false := by
      cases c : elt e L
      · rfl
      · exact absurd (elt_mem.1 c) h1
    simp only [PS, PS_eq_N L h2]
    unfold st
    cases he : Nat.blt e 8
    · simp only [Bool.cond_false]
      have hu : upd f e (f e) = f := by
        funext i; simp only [upd]; split
        · rename_i c; rw [c]
        · rfl
      rw [hu]
      refine congrArg (fun a : Nat => (a : Int)) (N_mcongr 9 (fun j _ => ?_) _ _)
      by_cases c : j = e
      · subst c; rw [he]; rfl
      · simp [elt, beq_ne c]
    · have h4 := blt_true.1 he
      have h5 : (fun j => Nat.blt j 8 && elt j (e :: L)) e = true := by simp [he, elt, Nat.beq_refl]
      have h6 : del (fun j => Nat.blt j 8 && elt j (e :: L)) e = fun j => Nat.blt j 8 && elt j L := by
        funext j
        by_cases c : j = e
        · subst c; rw [del_self, h3]; simp
        · rw [del_ne _ c]; simp [elt, beq_ne c]
      rw [N_ext (m := fun j => Nat.blt j 8 && elt j (e :: L)) h5 9 (by omega), h6]
      simp only [Bool.cond_true, Int.natCast_add, Int.natCast_mul]
theorem elt_down : ∀ (n j : Nat), elt j (down n) = Nat.blt j n
  | 0, j => (blt_false.2 (Nat.zero_le j)).symm
  | n + 1, j => by
    simp only [down, elt, elt_down n j]
    by_cases c : j = n
    · subst c; rw [Nat.beq_refl, blt_true.2 (Nat.lt_succ_self j)]; rfl
    · rw [beq_ne c, Bool.false_or]
      rcases Nat.lt_or_ge j n with h | h
      · rw [blt_true.2 h, blt_true.2 (by omega)]
      · rw [blt_false.2 h, blt_false.2 (by omega)]
theorem down_nodup : ∀ n, (down n).Nodup
  | 0 => List.nodup_nil
  | n + 1 => List.nodup_cons.2 ⟨fun h => absurd (mem_down h) (Nat.lt_irrefl n), down_nodup n⟩
/-- The digits of `run S q v B` are the digits of `B`, where the variable `k` is replaced by the page of the edge `es k`, renamed by `q`. -/
theorem run_int {n : Nat} {es L : List Nat} {S : List Step} (h : okSched n es S = true) (hL : L.Nodup) (hLe : ∀ j, elt j L = elt j es)
    {D : (Nat → Nat) → Nat} (hD : ∀ u, D u < 2 ^ 48) (hn : ∀ u u' : Nat → Nat, (∀ k, k < n → u k = u' k) → D u = D u')
    {q : Nat → Nat} (hq : ∀ a, a < 3 → q a < 3) {v : Nat → Nat} (hv : ∀ e, v e < 3) {B : Nat} (hB : (B : Int) = PS (down n) (fun u => (D u : Int)) v) :
    ((run S q v B : Nat) : Int) = PS L (fun f => (D (fun k => q (f (es.getD k 0))) : Int)) v := by
  simp only [okSched, Bool.and_eq_true] at h
  have hn8 := Nat.le_of_ble_eq_true h.1
  have hes := Nat.eq_of_beq_eq_true h.2.1
  have hX : B = N (fun j => elt j (down n)) 9 (Fl q v D (List.range n)) v := by
    rw [PS_eq_N _ (down_nodup n)] at hB
    rw [Int.ofNat.inj hB]
    rw [N_mcongr (m' := fun j => elt j (down n)) 9 (fun j _ => ?_)]
    · refine N_ext_fun fun g => hn _ _ fun k hk => ?_
      have h1 : (List.range n).getD k 0 = k := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_range hk]; rfl
      have h2 : Nat.blt k 20 = true := blt_true.2 (by omega)
      rw [h1]; simp only [rd, h2, Bool.cond_true]
    · rw [elt_down]
      cases c : Nat.blt j n
      · simp
      · rw [blt_true.2 (by have := blt_true.1 c; omega)]; rfl
  rw [run_ok q v D hD hn hq hv hes S _ _ B h.2.2 List.length_range hX, PS_eq_N L hL (fun f => D fun k => q (f (es.getD k 0)))]
  refine congrArg (fun a : Nat => (a : Int)) ?_
  refine (N_mcongr (m' := fun j => Nat.blt j 8 && elt j L) 9 (fun j _ => by rw [hLe]) _ _).trans ?_
  refine N_congr 9 fun g hg => hn _ _ fun k hk => ?_
  rw [← hes] at hk
  have h1 : (es.map fun e => 20 + e).getD k 0 = 20 + es.getD k 0 := by
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hk]; rfl
  rw [h1, rd_edge]
  cases c : Nat.blt (es.getD k 0) 8
  · rw [Bool.cond_false, hg _ (Or.inl (by simp only [c, Bool.false_and]))]
  · rfl
end BookCrossing.Flag
