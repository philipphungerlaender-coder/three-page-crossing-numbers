import BookCrossing.Full.Class
/-!
# Words, pairs and wrong edges together, with exact integers
-/
namespace BookCrossing.Stable
open BookCrossing BookCrossing.Num BookCrossing.Flag

section
variable {m n L a b : Nat} {D : BookDrawing m n 3} {sb : Fin n → Nat} {sa : Fin m → Nat}
/-- the value of a wrong edge between opposite groups with `f = 2` -/
def VL (a b : Nat) (D : BookDrawing m n 3) (sb : Fin n → Nat) (sa : Fin m → Nat) : Fin n → Fin m → Int :=
  edgeVal (LB D sb) (LA D sa) (HL (gb sb) (ga sa) (off D sb sa) (LB D sb) (LA D sa)) (fun q => pos (-dev (ga sa) a (pl (gb sb q) 1))) (fun p => pos (-dev (gb sb) b (pl (ga sa p) 2)))
/-- the value of a wrong edge between opposite groups with `f = 1` -/
def VR (a b : Nat) (D : BookDrawing m n 3) (sb : Fin n → Nat) (sa : Fin m → Nat) : Fin n → Fin m → Int :=
  edgeVal (fun x y => LB D sb y x) (fun x y => LA D sa y x) (HR (gb sb) (ga sa) (off D sb sa) (LB D sb) (LA D sa)) (fun q => pos (-dev (ga sa) a (pl (gb sb q) 1))) (fun p => pos (-dev (gb sb) b (pl (ga sa p) 2)))

/-- the number of additional pairs with the same letter in the words of the pairs of one group -/
def PBx (a : Nat) (D : BookDrawing m n 3) (sb : Fin n → Nat) (sa : Fin m → Nat) : Int :=
  su fun v => su fun w => bi (LB D sb v w) * (2 * ((dev (ga sa) a (pl (gb sb v) 1) + rho (gb sb) (ga sa) (off D sb sa) v + lam (gb sb) (ga sa) (off D sb sa) w) *
    (dev (ga sa) a (pl (gb sb v) 1) + rho (gb sb) (ga sa) (off D sb sa) v + lam (gb sb) (ga sa) (off D sb sa) w + 1)))
def PAx (b : Nat) (D : BookDrawing m n 3) (sb : Fin n → Nat) (sa : Fin m → Nat) : Int :=
  su fun s => su fun t => bi (LA D sa s t) * (2 * ((dev (gb sb) b (pl (ga sa s) 2) + mu (gb sb) (ga sa) (off D sb sa) s + sig (gb sb) (ga sa) (off D sb sa) t) *
    (dev (gb sb) b (pl (ga sa s) 2) + mu (gb sb) (ga sa) (off D sb sa) s + sig (gb sb) (ga sa) (off D sb sa) t + 1)))

theorem NearAny.words_b_exact (h : NearAny L a b D sb sa) :
    NB D sb * (2 * tri a (3 * a - m)) + PBx a D sb sa ≤ 2 * su fun v => su fun w => bi (LB D sb v w) * su fun s => su fun t => CB D sb sa v w s t := by
  unfold NB PBx
  rw [← su_smul', ← su_add, ← su_smul]
  refine su_le fun v => ?_
  rw [← su_smul', ← su_add, ← su_smul]
  refine su_le fun w => ?_
  rw [← Int.mul_add, Int.mul_left_comm 2 (bi (LB D sb v w))]
  refine bi_mul_le fun r => ?_
  have g := (ord_b h.rb).grp v w r
  have e : gs (WB D sb sa v w) 1 = rho (gb sb) (ga sa) (off D sb sa) v + gs (ga sa) (pl (gb sb v) 1) + lam (gb sb) (ga sa) (off D sb sa) w := by
    unfold gs rho lam
    rw [← su_add, ← su_add, ← g]
    exact su_congr fun s => wB_one ⟨gb sb v, gb_lt sb v⟩ ⟨ga sa s, h.ga_lt s⟩ ⟨off D sb sa v s, off_lt D sb sa v s⟩ ⟨off D sb sa w s, off_lt D sb sa w s⟩
  have k := word_exact a (WB D sb sa v w) (fun s => pl_lt _ _) (by decide : 1 < 3)
  rw [e] at k
  unfold dev
  have e2 : rho (gb sb) (ga sa) (off D sb sa) v + gs (ga sa) (pl (gb sb v) 1) + lam (gb sb) (ga sa) (off D sb sa) w - a =
    gs (ga sa) (pl (gb sb v) 1) - a + rho (gb sb) (ga sa) (off D sb sa) v + lam (gb sb) (ga sa) (off D sb sa) w := by omega
  rw [e2] at k
  exact k
theorem NearAny.words_a_exact (h : NearAny L a b D sb sa) :
    NA D sa * (2 * tri b (3 * b - n)) + PAx b D sb sa ≤ 2 * su fun s => su fun t => bi (LA D sa s t) * su fun v => su fun w => CA D sb sa v w s t := by
  unfold NA PAx
  rw [← su_smul', ← su_add, ← su_smul]
  refine su_le fun s => ?_
  rw [← su_smul', ← su_add, ← su_smul]
  refine su_le fun t => ?_
  rw [← Int.mul_add, Int.mul_left_comm 2 (bi (LA D sa s t))]
  refine bi_mul_le fun r => ?_
  have g := (ord_a h.ra).grp s t r
  have e : gs (WA D sb sa s t) 2 = sig (gb sb) (ga sa) (off D sb sa) t + gs (gb sb) (pl (ga sa s) 2) + mu (gb sb) (ga sa) (off D sb sa) s := by
    unfold gs sig mu
    rw [← su_add, ← su_add, ← g]
    exact su_congr fun v => wA_two ⟨ga sa s, h.ga_lt s⟩ ⟨gb sb v, gb_lt sb v⟩ ⟨off D sb sa v s, off_lt D sb sa v s⟩ ⟨off D sb sa v t, off_lt D sb sa v t⟩
  have k := word_exact b (WA D sb sa s t) (fun s => pl_lt _ _) (by decide : 2 < 3)
  rw [e] at k
  unfold dev
  have e2 : sig (gb sb) (ga sa) (off D sb sa) t + gs (gb sb) (pl (ga sa s) 2) + mu (gb sb) (ga sa) (off D sb sa) s - b =
    gs (gb sb) (pl (ga sa s) 2) - b + mu (gb sb) (ga sa) (off D sb sa) s + sig (gb sb) (ga sa) (off D sb sa) t := by omega
  rw [e2] at k
  exact k

theorem NearAny.combine_exact (h : NearAny L a b D sb sa) (hm : m ≤ 3 * a) (hn : n ≤ 3 * b) (hL : 1000 ≤ L) (ha : 1000 ≤ a) (hb : 1000 ≤ b) :
    (su fun v => su fun w => bi (LB D sb v w) * (2 * (pos (dev (ga sa) a (pl (gb sb v) 1)) * (pos (dev (ga sa) a (pl (gb sb v) 1)) + 1)))) +
      (su fun s => su fun t => bi (LA D sa s t) * (2 * (pos (dev (gb sb) b (pl (ga sa s) 2)) * (pos (dev (gb sb) b (pl (ga sa s) 2)) + 1)))) +
      (su fun q => su fun p => bi (OL (gb sb) (ga sa) (off D sb sa) q p) * VL a b D sb sa q p) +
      (su fun q => su fun p => bi (OR (gb sb) (ga sa) (off D sb sa) q p) * VR a b D sb sa q p) ≤
      PBx a D sb sa + PAx b D sb sa + 4 * Q4 (NQ D sb sa) := by
  have ob := ord_b (D := D) h.rb
  have oa := ord_a (D := D) h.ra
  have t1 := type_exact (OL (gb sb) (ga sa) (off D sb sa)) ob oa (fun i => pl i 2) (fun j => pl j 1) (fun q p r => ol_iff r) (fun q p r => opp_rev (gb_lt sb q) (ol_iff r)) (HL (gb sb) (ga sa) (off D sb sa) (LB D sb) (LA D sa))
    (fun q => pos (-dev (ga sa) a (pl (gb sb q) 1))) (fun p => pos (-dev (gb sb) b (pl (ga sa p) 2)))
  have t2 := type_exact (OR (gb sb) (ga sa) (off D sb sa)) ob.rev oa.rev (fun i => pl i 2) (fun j => pl j 1) (fun q p r => or_iff r) (fun q p r => opp_rev (gb_lt sb q) (or_iff r)) (HR (gb sb) (ga sa) (off D sb sa) (LB D sb) (LA D sa))
    (fun q => pos (-dev (ga sa) a (pl (gb sb q) 1))) (fun p => pos (-dev (gb sb) b (pl (ga sa p) 2)))
  have s1 := type_split (Rb := LB D sb) (Ra := LA D sa) (OL (gb sb) (ga sa) (off D sb sa)) (HL (gb sb) (ga sa) (off D sb sa) (LB D sb) (LA D sa)) (lam (gb sb) (ga sa) (off D sb sa)) (sig (gb sb) (ga sa) (off D sb sa))
  have s2 := type_split (Rb := fun x y => LB D sb y x) (Ra := fun x y => LA D sa y x) (OR (gb sb) (ga sa) (off D sb sa)) (HR (gb sb) (ga sa) (off D sb sa) (LB D sb) (LA D sa)) (rho (gb sb) (ga sa) (off D sb sa)) (mu (gb sb) (ga sa) (off D sb sa))
  have p1 := pair_sum_exact (R := LB D sb) (fun v => dev (ga sa) a (pl (gb sb v) 1)) (rho (gb sb) (ga sa) (off D sb sa)) (lam (gb sb) (ga sa) (off D sb sa)) (eb (OL (gb sb) (ga sa) (off D sb sa))) (eb (OR (gb sb) (ga sa) (off D sb sa)))
    (fun v w r => by rw [ob.grp v w r]) (fun _ => su_nonneg fun _ => bi_nonneg _) (fun _ => su_nonneg fun _ => bi_nonneg _) (eb_nonneg _) (eb_nonneg _)
  have p2 := pair_sum_exact (R := LA D sa) (fun s => dev (gb sb) b (pl (ga sa s) 2)) (mu (gb sb) (ga sa) (off D sb sa)) (sig (gb sb) (ga sa) (off D sb sa)) (ea (OL (gb sb) (ga sa) (off D sb sa))) (ea (OR (gb sb) (ga sa) (off D sb sa)))
    (fun v w r => by rw [oa.grp v w r]) (fun _ => su_nonneg fun _ => bi_nonneg _) (fun _ => su_nonneg fun _ => bi_nonneg _) (ea_nonneg _) (ea_nonneg _)
  have z := terms_sum (IV D sb sa) ob oa (gb_lt sb) h.ga_lt (off_lt D sb sa) fun q p r => h.swap hm hn hL (by omega) (by omega) q p r
  rw [s1] at z
  have z := (congrArg (· ≤ _) (congrArg (_ + ·) s2)).mp z
  unfold PBx PAx VL VR
  have e : Q4 (NQ D sb sa) = Q4 fun v w s t => ne v w * (ne s t * PS (IV D sb sa) (gb sb) (ga sa) (off D sb sa) (LB D sb) (LA D sa) v s w t) := rfl
  rw [← e] at z
  have t2 : _ ≤ 4 * (su fun q => su fun p => bi (OR (gb sb) (ga sa) (off D sb sa) q p) * HR (gb sb) (ga sa) (off D sb sa) (LB D sb) (LA D sa) q p) -
      (su fun q => lf (LB D sb) q * (2 * (eb (OR (gb sb) (ga sa) (off D sb sa)) q * (eb (OR (gb sb) (ga sa) (off D sb sa)) q - 1)) + 4 * (eb (OR (gb sb) (ga sa) (off D sb sa)) q * pos (-dev (ga sa) a (pl (gb sb q) 1))))) -
      su fun p => lf (LA D sa) p * (2 * (ea (OR (gb sb) (ga sa) (off D sb sa)) p * (ea (OR (gb sb) (ga sa) (off D sb sa)) p - 1)) + 4 * (ea (OR (gb sb) (ga sa) (off D sb sa)) p * pos (-dev (gb sb) b (pl (ga sa p) 2)))) := t2
  omega
end
end BookCrossing.Stable
