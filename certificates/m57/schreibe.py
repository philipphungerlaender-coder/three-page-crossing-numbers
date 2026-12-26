"""Schreibt K5/Core.lean und K7/Core.lean (Aufruf: python3 schreibe.py 5 | 7)."""
import os, pickle, sys
D=os.environ.get("LEANORDNER","../../BookCrossing")   # Zielordner
def mk(t): return "mk %d "%t[0]+" ".join(map(str,t[1]))
def nm(t): return "%d|%s"%(t[0],"".join(map(str,t[1])))
K={5:dict(NUM=71,DEN=114,s=10,w=2097152,sh=3974103040,u=1048576,v=114*15-71,k1=68719476736,O="O5",val="0|00112",tab="Side",bits=16),
   7:dict(NUM=1581,DEN=982,s=21,w=131072,sh=4326031360,u=65536,v=982*31-1581,k1=1073741824,O="O7",val="2|2001112",tab="Wide",bits=32)}
FORM={5:(1,1,[1],{"0|00112":[1],"0|01112":[0],"0|01122":[-1]}),
      7:(3432,6864,[1144,143,33,24,1560],{"1|2200011":[3,0,0,0,0],"1|2200111":[1,8,0,0,0],"2|2001112":[-2,-1,13,0,0],"2|2001122":[-2,-4,-4,11,0],"3|0011220":[3,0,0,0,0],"3|0011222":[1,-1,-11,-12,1]})}
def liste(xs,n=6):
    z=[]
    for i in range(0,len(xs),n): z.append(", ".join(xs[i:i+n]))
    return "["+",\n  ".join(z)+"]"
def pruefe(m,amb,A):
    c0,mu,ds,vec=FORM[m]
    for i,a in enumerate(amb):
        for j,b in enumerate(amb):
            assert mu+sum(d*x*y for d,x,y in zip(ds,vec[nm(a)],vec[nm(b)]))<=c0*A[i][j],(nm(a),nm(b))
    assert 100*c0*K[m]["NUM"]<81*K[m]["DEN"]*mu
def core(m):
    S,w,uq,amb,near,A=pickle.load(open(f"daten{m}.pkl","rb")); pruefe(m,amb,A); c=K[m]; r=len(uq); c0,mu,ds,vec=FORM[m]; T=f"Ty {m}"
    o=[]
    o.append(f"""import BookCrossing.Check.Slack
import BookCrossing.K{m}.Lower
/-! # Long lists of types for `m = {m}` with the least number of crossings

`core_large`: every long list of types can be replaced by a list of the same length that contains only the six types of the optimal solution; the sum over all pairs does not increase. -/
namespace BookCrossing.K{m}
open BookCrossing BookCrossing.Check
open BookCrossing.Num (cnt)
open BookCrossing.Cyclic (code allTy mem_allTy exists_max)

/-! ### Types -/
/-- the six types of the optimal solution: {", ".join(nm(t) for t in S)} -/
def S6 : List ({T}) := {liste([mk(t) for t in S],3)}
/-- the optimal solution: the types with their weights -/
def sol6 : List ({T} × Nat) := {liste([f"({mk(t)}, {x})" for t,x in zip(S,w)],3)}
/-- types that belong to more than one of the {r} optimal solutions with the type {c['val']}, each with a vector for a quadratic form -/
def amb : List ({T} × List Int) := {liste([f"({mk(t)}, {vec[nm(t)]})" for t in amb],3)}""")
    for q in range(r):
        o.append(f"""/-- types that belong only to solution {q} -/
def uq{q} : List ({T}) := {liste([mk(t) for t in uq[q]],4)}
/-- the types that have slack 0 with the types in `uq{q}`, each with its replacement -/
def near{q} : List ({T} × {T}) := {liste([f"({mk(a)}, {mk(b)})" for a,b in near[q]],3)}""")
    al="amb.map Prod.fst ++ ("+" ++ (".join(f"uq{q}" for q in range(r))+")"*(r-1)+")"
    o.append(f"""/-- all types that have slack 0 with themselves -/
def special : List ({T}) := {al}

/-! ### Checks -/
/-- case 1: positive slack on the diagonal outside the orbit -/
noncomputable def diagO (g : Nat) : Bool := C1.diag 1 ({c['O']} g) (fun _ => 0) (fun _ z => Nat.beq z 1) g
/-- case 2: positive slack on the diagonal for all types that are compatible with {c['val']}, except for the types in `special` -/
noncomputable def diagS (g : Nat) : Bool := C2.diag S2.wd (S2.lit g) (fun z => Nat.mul S2.kap (S2.ex z z)) (fun c z => or (not (S2.okT z)) (memT special g c)) g
/-- case 2: positive slack between the types in `U` and all compatible types in the gap `h`, except for the types in the table `R` -/
noncomputable def nearS (U : List ({T})) (R : List ({T} × {T})) (h : Nat) : Bool :=
  U.all fun x => C2.near S2.wd S2.lit S2.okT S2.dS (fun z => Nat.mul S2.kap (S2.ex (dgt x) z)) (S2.dS (dgt x)) (memT (R.map Prod.fst)) x h
set_option Elab.async false""")
    for g in range(m): o.append(f"theorem diagO_{g} : diagO {g} = true := by decide +kernel")
    for g in range(m): o.append(f"theorem diagS_{g} : diagS {g} = true := by decide +kernel")
    for q in range(r):
        for h in range(m): o.append(f"theorem near{q}_{h} : nearS uq{q} near{q} {h} = true := by decide +kernel")
    def fall(name,args=""): return "\n".join(f"  | {g}, _ => exact {name}_{g}" for g in range(m))
    o.append(f"""theorem diagO_all (g : Nat) (hg : g < {m}) : diagO g = true := by
  match g, hg with
{fall('diagO')}
theorem diagS_all (g : Nat) (hg : g < {m}) : diagS g = true := by
  match g, hg with
{fall('diagS')}""")
    for q in range(r): o.append(f"""theorem near{q}_all (h : Nat) (hh : h < {m}) : nearS uq{q} near{q} h = true := by
  match h, hh with
{fall(f'near{q}')}""")
    for q in range(r): o.append(f"theorem near{q}_ok : okR S6 near{q} = true := by decide +kernel")
    o.append(f"theorem amb_ok : okF amb {c0} {mu} {ds} = true := by decide +kernel")
    B="x ∈ "+" ∨ x ∈ ".join(f"uq{q}" for q in range(r))
    o.append(f"""
/-! ### The certificate of case 2 -/
theorem okT_of {{x : {T}}} (h : Cm F τ x) : S2.okT (dgt x) = true := by
  have e : S2.ct = Ty.co τ τ := by decide +kernel
  show Nat.ble (2 * S2.dV (dgt x)) (S2.dS (dgt x) + S2.ct) = true
  rw [dV_eq, dS_eq, e]
  unfold Cm F at h
  exact Nat.ble_eq_true_of_le (by omega)

/-- the certificate, `Pm` is a bound for the squares on the diagonal -/
def lc (Pm : Int) : LC ({T}) where
  F := F
  Q := fun x y => C2.Q x y
  U := U
  τ := τ
  s := {c['s']}
  a := {c['DEN']}
  l := {c['NUM']}
  κ := S2.kap
  w := {c['w']}
  u := {c['u']}
  v := {c['v']}
  Pm := Pm

theorem sl_eq (Pm : Int) (x y : {T}) : (lc Pm).sl x y = C2.M * F x y + Ex x y - (C2.lam + C2.Q x y) := by
  have e1 : (C2.lam : Int) = S2.kap * ({c['NUM']} * {c['w']} + {c['sh']}) := by decide +kernel
  have e2 : (C2.M : Int) = S2.kap * ({c['DEN']} * {c['w']}) := by decide +kernel
  rw [Ex_eq, e1, e2]
  show (S2.kap : Int) * ({c['w']} * ({c['DEN']} * F x y - {c['NUM']}) + (V x * U y + U x * V y)) - C2.Q x y = _
  generalize (S2.kap : Int) = κ
  generalize V x * U y + U x * V y = t
  generalize C2.Q x y = q
  grind

theorem lc_ok {{Pm : Int}} (h0 : 0 ≤ Pm) (h1 : ∀ x : {T}, C2.Q x x ≤ Pm) : (lc Pm).Ok where
  base := {{ sym := F_symm, nn := F_nonneg, self := F_self, s0 := by show (0 : Int) ≤ {c['s']}; decide, a0 := by show (0 : Int) < {c['DEN']}; decide, all := list_bound }}
  κ0 := by show (0 : Int) < S2.kap; decide +kernel
  w0 := by show (0 : Int) ≤ {c['w']}; decide
  Qsym := fun x y => C2.Q_comm x y
  Qnn := fun T => C2.dsum_Q T
  hU := fun x => ⟨by have := U_ge x; show -{c['u']} ≤ U x; omega, U_le x⟩
  hV := fun x => by
    have h := S2.dV_lt (dgt x)
    rw [dV_eq] at h
    show -{c['v']} ≤ {c['DEN']} * (Ty.co τ x : Int) - {c['NUM']} ∧ {c['DEN']} * (Ty.co τ x : Int) - {c['NUM']} ≤ {c['v']}
    omega
  V0 := fun x => by show {c['DEN']} * (Ty.co τ x : Int) - {c['NUM']} ≠ 0; omega
  Vτ := by show (1 : Int) ≤ {c['DEN']} * (Ty.co τ τ : Int) - {c['NUM']}; decide +kernel
  slack := fun x y hx hy hxy => by
    rw [sl_eq]
    have := pairs2 x y (okT_of hx) (okT_of hy) (by change 2 * (Ty.co x y : Int) ≤ Ty.co x x + Ty.co y y at hxy; omega)
    omega
  hPm := h1
  Pm0 := h0

/-! ### Slack 0 -/
theorem sl_diag {{Pm : Int}} {{x : {T}}} (h : Cm F τ x) (h0 : (lc Pm).sl x x ≤ 0) : x ∈ special := by
  have h1 := C2.diag_sound cap2 (diagS_all x.g.val x.g.isLt) x.fn x.fn_lt
  have e : (cnt {m} x.g x.g x.fn x.fn : Int) = F x x := by
    unfold F Ty.co
    rw [ite_eq_right (Nat.lt_irrefl _), ite_eq_right (Nat.lt_irrefl _), Nat.min_self]
  rw [sl_eq] at h0
  rcases h1 with h1 | h1
  · exfalso
    have h2 : (C2.lam : Int) + C2.Q x x + 1 ≤ C2.M * (cnt {m} x.g x.g x.fn x.fn : Int) + Ex x x := h1
    rw [e] at h2; omega
  · have h2 : (!(S2.okT (dgt x)) || memT special x.g.val (code {m} x.fn)) = true := h1
    rw [okT_of h] at h2
    exact memT_sound h2

theorem sl_near {{Pm : Int}} {{U : List ({T})}} {{R : List ({T} × {T})}} (hk : ∀ h, h < {m} → nearS U R h = true) {{x : {T}}} (hx : x ∈ U) {{y : {T}}} (h1 : Cm F τ y) (h2 : Cm F x y)
    (h0 : (lc Pm).sl x y ≤ 0) : y ∈ R.map Prod.fst := by
  have h3 := hk y.g.val y.g.isLt
  unfold nearS at h3
  rw [List.all_eq_true] at h3
  have h4 := C2.near_sound cap2 (by decide) y (h3 x hx) (okT_of h1) (by
    show 2 * Ty.co x y ≤ S2.dS (dgt x) + S2.dS (dgt y)
    rw [dS_eq, dS_eq]
    change 2 * (Ty.co x y : Int) ≤ Ty.co x x + Ty.co y y at h2; omega)
  rw [sl_eq] at h0
  rcases h4 with h4 | h4
  · exfalso
    have h5 : (C2.lam : Int) + C2.Q x y + 1 ≤ C2.M * F x y + Ex x y := h4
    omega
  · exact memT_sound h4

theorem replace {{Pm : Int}} {{U : List ({T})}} {{R : List ({T} × {T})}} (hk : ∀ h, h < {m} → nearS U R h = true) (hR : okR S6 R = true) {{x : {T}}} (hx : x ∈ U) :
    ∃ ρ : {T} → {T}, ∀ y, Cm F τ y → Cm F x y → (lc Pm).sl x y ≤ 0 → ρ y ∈ S6 ∧ ∀ z, Cm F τ z → Cm F x z → (lc Pm).sl x z ≤ 0 → F (ρ y) (ρ z) ≤ F y z := by
  obtain ⟨ρ, h⟩ := okR_sound hR
  refine ⟨ρ, fun y h1 h2 h3 => ?_⟩
  have h4 := h y (sl_near hk hx h1 h2 h3)
  exact ⟨h4.1, fun z h5 h6 h7 => Int.ofNat_le.mpr (h4.2 z (sl_near hk hx h5 h6 h7))⟩

theorem short (Pm : Int) : LC.Short (lc Pm) (allTy {m}) S6 where
  hE := mem_allTy
  sets := by
    refine ⟨fun x => x ∈ amb.map Prod.fst, fun x => {B}, fun x h1 h2 => ?_, ⟨{c0}, {mu}, by decide, by decide, by show 100 * ({c0} * {c['NUM']} : Int) < 81 * ({c['DEN']} * {mu}); decide, okF_sound amb_ok⟩, fun x hx => ?_⟩
    · have h3 := sl_diag h1 h2
      unfold special at h3
      simpa only [List.mem_append] using h3
    · rcases hx with {" | ".join(["hx"]*r)}
{chr(10).join(f"      · exact replace near{q}_all near{q}_ok hx" for q in range(r))}

/-! ### Result -/
/-- the optimal solution as a list of {c['DEN']} types -/
def sol : List ({T}) := (blow Prod.snd sol6).map Prod.fst
theorem sol_length : sol.length = {c['DEN']} := by decide +kernel
theorem sol_value : ({c['DEN']} : Int) * dsum F sol = {c['NUM']} * ((sol.length : Int) * sol.length) := by
  rw [sol_length]
  unfold sol
  rw [dsum_map, dsum_blow]
  unfold F
  decide +kernel

/-- Every long list of types can be replaced by a list of the same length that contains only the six types of the optimal solution. The sum over all pairs does not increase. -/
theorem core_large : ∃ N : Nat, ∀ T : List ({T}), N ≤ T.length →
    ∃ T' : List ({T}), T'.length = T.length ∧ (∀ t, t ∈ T' → t ∈ S6) ∧ pairs F T' ≤ pairs F T := by
  obtain ⟨Pm, h0, h1⟩ := exists_max (fun x : {T} => C2.Q x x) (allTy {m})
  have ok := lc_ok h0 fun x => h1 x (mem_allTy x)
  have e1 : (C1.lam : Int) = {c['NUM']} * {c['k1']} := by decide +kernel
  have e2 : (C1.M : Int) = {c['DEN']} * {c['k1']} := by decide +kernel
  refine ok.core_all (short Pm) (by show (0 : Int) ≤ {c['NUM']}; decide) (L := sol) (by rw [sol_length]; decide) sol_value inO (fun x hx => ?_) (fun x y => C1.Q x y) {c['k1']} (by decide) (fun T => C1.dsum_Q T)
    (fun x y hx hy => ?_) (fun x hx => ?_)
  · obtain ⟨σ, hσ, e⟩ := orbit x hx
    exact ⟨σ, fun a b => by show F (σ a) (σ b) = F a b; unfold F; rw [hσ], e⟩
  · have h := pairs1 x y hx hy
    rw [e1, e2] at h
    show C1.Q x y ≤ {c['k1']} * ({c['DEN']} * F x y - {c['NUM']})
    omega
  · have h := C1.diag_sound cap1 (diagO_all x.g.val x.g.isLt) x.fn x.fn_lt
    rcases h with h | h
    · have h2 : (C1.lam : Int) + C1.Q x x + 1 ≤ C1.M * (cnt {m} x.g x.g x.fn x.fn : Int) + ((0 : Nat) : Int) := h
      have e : (cnt {m} x.g x.g x.fn x.fn : Int) = F x x := by
        unfold F Ty.co
        rw [ite_eq_right (Nat.lt_irrefl _), ite_eq_right (Nat.lt_irrefl _), Nat.min_self]
      rw [e, e1, e2] at h2
      show C1.Q x x + 1 ≤ {c['k1']} * ({c['DEN']} * F x x - {c['NUM']})
      omega
    · exact absurd (Nat.eq_of_beq_eq_true h) hx
end BookCrossing.K{m}
""")
    open(f"{D}/K{m}/Core.lean","w",encoding="utf-8").write("\n".join(o)); print("geschrieben",f"{D}/K{m}/Core.lean")
for m in map(int,sys.argv[1:]): core(m)
