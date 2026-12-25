import BookCrossing.Num.Pack
import BookCrossing.Sums
/-! Numbers whose digits are the values of an integer function on the choices of finitely many pages.
The variables `0, …, 5` run through all pages, the variables from 6 on keep their value.
The variables can be treated in any order, and a product of functions of different variables gives a product of numbers. -/
namespace BookCrossing.Flag
open BookCrossing BookCrossing.Num

/-- all three values of the variable `e`, or only the value `c` if `e ≥ 6` -/
def st (e c : Nat) (g : Nat → Int) : Int := bif Nat.blt e 6 then g 0 + (W 48 e : Int) * (g 1 + (W 48 e : Int) * g 2) else g c

theorem st_congr {e c : Nat} {g h : Nat → Int} (H : ∀ x, g x = h x) : st e c g = st e c h := by rw [funext H]
theorem st_add (e c : Nat) (g h : Nat → Int) : st e c (fun x => g x + h x) = st e c g + st e c h := by
  unfold st
  cases Nat.blt e 6
  · rfl
  · simp only [Bool.cond_true]; generalize (W 48 e : Int) = u; grind
theorem st_smul (e c : Nat) (r : Int) (g : Nat → Int) : st e c (fun x => r * g x) = r * st e c g := by
  unfold st
  cases Nat.blt e 6
  · rfl
  · simp only [Bool.cond_true]; generalize (W 48 e : Int) = u; grind
theorem st_comm (e c e' c' : Nat) (g : Nat → Nat → Int) : st e c (fun x => st e' c' fun y => g x y) = st e' c' fun y => st e c fun x => g x y := by
  unfold st
  cases Nat.blt e 6 <;> cases Nat.blt e' 6 <;> simp only [Bool.cond_true, Bool.cond_false]
  generalize (W 48 e : Int) = u
  generalize (W 48 e' : Int) = v
  grind

/-- `∑ F(f) 2 ^ (48 ∑ 3 ^ e f(e))`, where the variables in the list with numbers below 6 have the values `0, 1, 2` -/
def PS : List Nat → ((Nat → Nat) → Int) → (Nat → Nat) → Int
  | [], F, f => F f
  | e :: L, F, f => st e (f e) fun x => PS L F (upd f e x)

theorem upd_comm {e e' : Nat} (h : e ≠ e') (f : Nat → Nat) (x y : Nat) : upd (upd f e x) e' y = upd (upd f e' y) e x := by
  funext i
  simp only [upd]
  by_cases h1 : i = e <;> by_cases h2 : i = e' <;> simp_all
theorem upd_ne {e e' : Nat} (h : e' ≠ e) (f : Nat → Nat) (x : Nat) : upd f e x e' = f e' := by simp [upd, h]
theorem upd_self (e : Nat) (f : Nat → Nat) (x : Nat) : upd f e x e = x := by simp [upd]

theorem PS_swap {e e' : Nat} (h : e ≠ e') (L : List Nat) (F : (Nat → Nat) → Int) (f : Nat → Nat) : PS (e :: e' :: L) F f = PS (e' :: e :: L) F f := by
  simp only [PS, upd_ne h, upd_ne h.symm]
  rw [st_comm]
  exact st_congr fun y => st_congr fun x => by rw [upd_comm h]

theorem PS_perm {L L' : List Nat} (p : L.Perm L') : L.Nodup → ∀ (F : (Nat → Nat) → Int) (f : Nat → Nat), PS L F f = PS L' F f := by
  induction p with
  | nil => intro _ _ _; rfl
  | cons a _ ih => intro h F f; simp only [PS]; exact st_congr fun x => ih (List.nodup_cons.1 h).2 F _
  | swap a c L =>
    intro h F f
    have : c ≠ a := by
      intro e; subst e
      simp at h
    exact PS_swap this L F f
  | trans p1 _ ih1 ih2 => intro h F f; rw [ih1 h, ih2 (p1.nodup_iff.1 h)]

theorem PS_congr {F G : (Nat → Nat) → Int} (h : ∀ f, F f = G f) (L : List Nat) (f : Nat → Nat) : PS L F f = PS L G f := by rw [funext h]
theorem PS_add : ∀ (L : List Nat) (F G : (Nat → Nat) → Int) (f : Nat → Nat), PS L (fun f => F f + G f) f = PS L F f + PS L G f
  | [], _, _, _ => rfl
  | e :: L, F, G, f => by simp only [PS, PS_add L, st_add]
theorem PS_smul (c : Int) : ∀ (L : List Nat) (F : (Nat → Nat) → Int) (f : Nat → Nat), PS L (fun f => c * F f) f = c * PS L F f
  | [], _, _ => rfl
  | e :: L, F, f => by simp only [PS, PS_smul c L, st_smul]
theorem PS_zero (L : List Nat) (f : Nat → Nat) : PS L (fun _ => 0) f = 0 := by
  have h := PS_smul 0 L (fun _ => 0) f
  simpa using h
theorem PS_lsum {ι : Type} (L : List Nat) (F : ι → (Nat → Nat) → Int) (f : Nat → Nat) : ∀ l : List ι, PS L (fun f => lsum (fun a => F a f) l) f = lsum (fun a => PS L (F a) f) l
  | [] => PS_zero L f
  | a :: l => by
    simp only [lsum]
    rw [PS_add L (F a) (fun f => lsum (fun a => F a f) l), PS_lsum L F f l]
theorem PS_append : ∀ (L L' : List Nat) (F : (Nat → Nat) → Int) (f : Nat → Nat), PS (L ++ L') F f = PS L (fun f => PS L' F f) f
  | [], _, _, _ => rfl
  | e :: L, L', F, f => by simp only [List.cons_append, PS, PS_append L L']

/-- `F` does not depend on the variables in `L` -/
def Indep (L : List Nat) (F : (Nat → Nat) → Int) : Prop := ∀ f e x, e ∈ L → F (upd f e x) = F f

theorem PS_mul_left : ∀ (L : List Nat) (F G : (Nat → Nat) → Int) (f : Nat → Nat), Indep L F → PS L (fun f => F f * G f) f = F f * PS L G f
  | [], _, _, _, _ => rfl
  | e :: L, F, G, f, h => by
    have h' : Indep L F := fun f e x he => h f e x (List.mem_cons_of_mem _ he)
    simp only [PS, PS_mul_left L F G _ h', h f e _ (List.mem_cons_self), st_smul]
theorem PS_indep : ∀ (L L' : List Nat) (F : (Nat → Nat) → Int), (∀ e, e ∈ L → e ∉ L') → Indep L F → Indep L (fun f => PS L' F f)
  | _, [], _, _, h => h
  | L, e' :: L', F, hd, h => by
    intro f e x he
    have h1 : e ≠ e' := fun c => hd e he (by simp [c])
    have ih := PS_indep L L' F (fun e he hc => hd e he (List.mem_cons_of_mem _ hc)) h
    simp only [PS, upd_ne h1.symm]
    exact st_congr fun y => by rw [upd_comm h1]; exact ih (upd f e' y) e x he
theorem PS_mul (L L' : List Nat) (F G : (Nat → Nat) → Int) (f : Nat → Nat) (hd : ∀ e, e ∈ L → e ∉ L') (hF : Indep L' F) (hG : Indep L G) :
    PS (L ++ L') (fun f => F f * G f) f = PS L F f * PS L' G f := by
  rw [PS_append]
  have h1 : ∀ f, PS L' (fun f => F f * G f) f = PS L' G f * F f := fun f => by rw [PS_mul_left L' F G f hF, Int.mul_comm]
  rw [PS_congr h1, PS_mul_left L _ F f (PS_indep L L' G hd hG), Int.mul_comm]
/-- a variable that is not in the list keeps its value -/
theorem PS_fix (e : Nat) : ∀ (L : List Nat) (F : Nat → (Nat → Nat) → Int) (f : Nat → Nat), e ∉ L → PS L (fun g => F (g e) g) f = PS L (fun g => F (f e) g) f
  | [], _, _, _ => rfl
  | e' :: L, F, f, h => by
    have h1 : e ≠ e' := fun c => h (by simp [c])
    have h2 : e ∉ L := fun c => h (List.mem_cons_of_mem _ c)
    simp only [PS]
    exact st_congr fun x => by rw [PS_fix e L F (upd f e' x) h2, upd_ne h1]

/-- the list `d - 1, …, 1, 0` -/
def down : Nat → List Nat
  | 0 => []
  | d + 1 => d :: down d
theorem mem_down : ∀ {d i : Nat}, i ∈ down d → i < d
  | 0, _, h => by cases h
  | d + 1, i, h => by
    rcases List.mem_cons.1 h with h | h
    · omega
    · have := mem_down h; omega
/-- a change of the argument that commutes with all updates of the variables in the list -/
theorem PS_arg (φ : (Nat → Nat) → Nat → Nat) : ∀ (L : List Nat) (F : (Nat → Nat) → Int) (f : Nat → Nat),
    (∀ f e x, e ∈ L → φ (upd f e x) = upd (φ f) e x) → (∀ f e, e ∈ L → φ f e = f e) → PS L (fun f => F (φ f)) f = PS L F (φ f)
  | [], _, _, _, _ => rfl
  | e :: L, F, f, h, h' => by
    simp only [PS, h' f e (List.mem_cons_self)]
    exact st_congr fun x => by rw [PS_arg φ L F _ (fun f e x he => h f e x (List.mem_cons_of_mem _ he)) (fun f e he => h' f e (List.mem_cons_of_mem _ he)), h f e x (List.mem_cons_self)]
/-- the natural number `pack` as a sum over all variables below `d` -/
theorem pack_eq_PS : ∀ (d : Nat) (F : (Nat → Nat) → Nat), d ≤ 6 → ((pack 48 d F : Nat) : Int) = PS (down d) (fun f => (F f : Int)) fun _ => 0
  | 0, _, _ => rfl
  | d + 1, F, hd6 => by
    have hd : ∀ e, e ∈ down d → e ≠ d := fun e he => by have := mem_down he; omega
    have hb : Nat.blt d 6 = true := Nat.ble_eq_true_of_le hd6
    have key : ∀ x, PS (down d) (fun f => (F (upd f d x) : Int)) (fun _ => 0) = PS (down d) (fun f => (F f : Int)) (upd (fun _ => 0) d x) := fun x =>
      PS_arg (fun f => upd f d x) (down d) (fun f => (F f : Int)) _ (fun f e y he => (upd_comm (hd e he) f y x)) (fun f e he => upd_ne (hd e he) f x)
    simp only [pack, down, PS, Int.natCast_add, Int.natCast_mul, pack_eq_PS d _ (by omega : d ≤ 6), key]
    unfold st
    rw [hb]; rfl
end BookCrossing.Flag
