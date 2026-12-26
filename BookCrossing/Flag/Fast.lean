import BookCrossing.Flag.Eval
/-! The numbers `sf3` and `sf4`, which are computed with few operations on long numbers, agree with `spr3` and `spr4`. -/
namespace BookCrossing.Flag
open BookCrossing BookCrossing.Num

theorem jo_pow (s x y z : Nat) : jo s x y z = x + 2 ^ s * (y + 2 ^ s * z) := by
  show x + (y + z <<< s) <<< s = _
  rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq, Nat.mul_comm z, Nat.mul_comm (y + _)]
theorem jo_lt {s t x y z : Nat} (hx : x < 2 ^ s) (hy : y < 2 ^ s) (hz : z < 2 ^ s) (h : 3 * s ≤ t) : jo s x y z < 2 ^ t := by
  refine Nat.lt_of_lt_of_le ?_ (Nat.pow_le_pow_right (by decide) h)
  have e : 2 ^ (3 * s) = 2 ^ s * (2 ^ s * 2 ^ s) := by rw [← Nat.pow_add, ← Nat.pow_add]; congr 1; omega
  rw [jo_pow, e]
  exact three_lt hx hy hz
theorem jo_jo (s t a b c a' b' c' a'' b'' c'' : Nat) : jo t (jo s a b c) (jo s a' b' c') (jo s a'' b'' c'') = jo s (jo t a a' a'') (jo t b b' b'') (jo t c c' c'') := by
  simp only [jo_pow]; generalize 2 ^ s = u; generalize 2 ^ t = v; grind
theorem jo_land {s a b c a' b' c' : Nat} (ha : a < 2 ^ s) (hb : b < 2 ^ s) (ha' : a' < 2 ^ s) (hb' : b' < 2 ^ s) :
    jo s a b c &&& jo s a' b' c' = jo s (a &&& a') (b &&& b') (c &&& c') := by
  simp only [jo_pow]
  rw [land_join s rfl ha ha', land_join s rfl hb hb']
theorem jo_shl (s w a b c : Nat) : (jo s a b c) <<< w = jo s (a <<< w) (b <<< w) (c <<< w) := by
  simp only [jo_pow, Nat.shiftLeft_eq]; generalize 2 ^ s = u; generalize 2 ^ w = v; grind
theorem cp_shr (w M X : Nat) : cp w M X = (X >>> w) &&& M := by
  show (X &&& (M <<< w)) >>> w = _
  rw [Nat.shiftRight_and_distrib, Nat.shiftLeft_shiftRight]
theorem cp_shl (w M X : Nat) : (cp w M X) <<< w = X &&& (M <<< w) := by
  rw [cp_shr]
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [Nat.testBit_shiftLeft, Nat.testBit_and, Nat.testBit_shiftRight]
  by_cases h : w ≤ i
  · rw [show w + (i - w) = i by omega]; simp [h]
  · simp [h]
theorem cp_jo {s w m a b c : Nat} (ha : a < 2 ^ s) (hb : b < 2 ^ s) (hm : m <<< w < 2 ^ s) : cp w (jo s m m m) (jo s a b c) = jo s (cp w m a) (cp w m b) (cp w m c) := by
  show (jo s a b c &&& (jo s m m m) <<< w) >>> w = _
  rw [jo_shl, jo_land ha hb hm hm, ← cp_shl, ← cp_shl, ← cp_shl, ← jo_shl, Nat.shiftLeft_shiftRight]
theorem shl_lt {m w w' s : Nat} (h : w' ≤ w) (hm : m <<< w < 2 ^ s) : m <<< w' < 2 ^ s := by
  refine Nat.lt_of_le_of_lt ?_ hm
  rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq]
  exact Nat.mul_le_mul_left m (Nat.pow_le_pow_right (by decide) h)
theorem tri_jo {s w t m a b c : Nat} (ha : a < 2 ^ s) (hb : b < 2 ^ s) (hm : m <<< (2 * w) < 2 ^ s) : tri w t (jo s m m m) (jo s a b c) = jo s (tri w t m a) (tri w t m b) (tri w t m c) := by
  have h1 : m <<< w < 2 ^ s := shl_lt (by omega) hm
  have h0 : m < 2 ^ s := shl_lt (w' := 0) (by omega) hm
  have e0 : Nat.land (jo s a b c) (jo s m m m) = jo s (a &&& m) (b &&& m) (c &&& m) := jo_land ha hb h0 h0
  have e2 : cp (Nat.mul 2 w) (jo s m m m) (jo s a b c) = jo s (cp (2 * w) m a) (cp (2 * w) m b) (cp (2 * w) m c) := cp_jo ha hb hm
  unfold tri
  rw [e0, cp_jo ha hb h1, e2, jo_jo]; rfl
/-- one step for one block -/
theorem tri_sA (e m X : Nat) : tri (16 * m) (sp e) (2 ^ (16 * m) - 1) X = sA e m nid X := by
  unfold tri sA nid sl
  rw [cp_shr, cp_shr]
  show jo (sp e) (X &&& (2 ^ (16 * m) - 1)) ((X >>> (16 * m)) &&& (2 ^ (16 * m) - 1)) ((X >>> (2 * (16 * m))) &&& (2 ^ (16 * m) - 1)) =
    jo (sp e) ((X >>> (16 * (m * 0))) &&& (2 ^ (16 * m) - 1)) ((X >>> (16 * (m * 1))) &&& (2 ^ (16 * m) - 1)) ((X >>> (16 * (m * 2))) &&& (2 ^ (16 * m) - 1))
  rw [Nat.mul_zero, Nat.mul_zero, Nat.shiftRight_zero, Nat.mul_one, show 2 * (16 * m) = 16 * (m * 2) by omega]
theorem sl_lt {m v X s : Nat} (h : 16 * m ≤ s) : sl m v X < 2 ^ s := by
  refine Nat.lt_of_lt_of_le ?_ (Nat.pow_le_pow_right (by decide) h)
  show (X >>> (16 * (m * v))) &&& (2 ^ (16 * m) - 1) < 2 ^ (16 * m)
  rw [Nat.and_two_pow_sub_one_eq_mod]
  exact Nat.mod_lt _ (Nat.pow_pos (by decide))
/-- a step for all blocks is the same step in every block -/
theorem tri_lift {e m w t M X : Nat} {F : Nat → Nat} (hF : ∀ v, F (sl m v X) < 2 ^ sp e) (hM : M <<< (2 * w) < 2 ^ sp e) :
    tri w t (jo (sp e) M M M) (sA e m F X) = sA e m (fun Y => tri w t M (F Y)) X := tri_jo (hF 0) (hF 1) hM
theorem sA_lt {e m s X : Nat} {F : Nat → Nat} (hF : ∀ v, F (sl m v X) < 2 ^ sp e) (h : 3 * sp e ≤ s) : sA e m F X < 2 ^ s := jo_lt (hF 0) (hF 1) (hF 2) h
theorem sA_congr {e m X : Nat} {F K : Nat → Nat} (h : ∀ Y, F Y = K Y) : sA e m F X = sA e m K X := by unfold sA; simp only [h]
theorem bm_lt {s t m k : Nat} (h : m <<< k < 2 ^ s) (hs : 3 * s ≤ t) : (jo s m m m) <<< k < 2 ^ t := by rw [jo_shl]; exact jo_lt h h h hs

set_option exponentiation.threshold 512 in
theorem sf4_eq {e0 e1 e2 e3 : Nat} (h0 : 432 ≤ sp e0) (h1 : 144 ≤ sp e1) (h2 : 48 ≤ sp e2) (c0 : 3 * sp e1 ≤ sp e0) (c1 : 3 * sp e2 ≤ sp e1) (X : Nat) :
    sf4 e0 e1 e2 e3 X = spr4 e0 e1 e2 e3 X := by
  have a0 : ∀ X, tri 432 (sp e0) (2 ^ 432 - 1) X = sA e0 27 nid X := fun X => tri_sA e0 27 X
  have a1 : ∀ X, tri 144 (sp e1) (2 ^ 144 - 1) (nid X) = sA e1 9 nid X := fun X => tri_sA e1 9 X
  have a2 : ∀ X, tri 48 (sp e2) 281474976710655 (nid X) = sA e2 3 nid X := fun X => tri_sA e2 3 X
  have a3 : ∀ X, tri 16 (sp e3) 65535 (nid X) = sA e3 1 nid X := fun X => tri_sA e3 1 X
  have p0 : ∀ X v, nid (sl 27 v X) < 2 ^ sp e0 := fun X v => sl_lt h0
  have p1 : ∀ X v, nid (sl 9 v X) < 2 ^ sp e1 := fun X v => sl_lt h1
  have p2 : ∀ X v, nid (sl 3 v X) < 2 ^ sp e2 := fun X v => sl_lt h2
  have q1 : ∀ X, sA e1 9 nid X < 2 ^ sp e0 := fun X => sA_lt (p1 X) c0
  have q2 : ∀ X, sA e2 3 nid X < 2 ^ sp e1 := fun X => sA_lt (p2 X) c1
  have q12 : ∀ X, sA e1 9 (sA e2 3 nid) X < 2 ^ sp e0 := fun X => sA_lt (fun v => q2 _) c0
  have m1 : (2 ^ 144 - 1) <<< (2 * 144) < 2 ^ sp e0 := Nat.lt_of_lt_of_le (show (2 ^ 144 - 1) <<< (2 * 144) < 2 ^ 432 by decide) (Nat.pow_le_pow_right (by decide) h0)
  have m2 : 281474976710655 <<< (2 * 48) < 2 ^ sp e1 := Nat.lt_of_lt_of_le (show 281474976710655 <<< (2 * 48) < 2 ^ 144 by decide) (Nat.pow_le_pow_right (by decide) h1)
  have m2' := bm_lt m2 c0
  have m3 : 65535 <<< (2 * 16) < 2 ^ sp e2 := Nat.lt_of_lt_of_le (show 65535 <<< (2 * 16) < 2 ^ 48 by decide) (Nat.pow_le_pow_right (by decide) h2)
  have m3' := bm_lt m3 c1
  have m3'' := bm_lt m3' c0
  have s1 : tri 144 (sp e1) (jo (sp e0) (2 ^ 144 - 1) (2 ^ 144 - 1) (2 ^ 144 - 1)) (tri 432 (sp e0) (2 ^ 432 - 1) X) = sA e0 27 (sA e1 9 nid) X := by
    rw [a0, tri_lift (p0 X) m1]; exact sA_congr a1
  have s2 : tri 48 (sp e2) (bm 281474976710655 [e0, e1]) (sA e0 27 (sA e1 9 nid) X) = sA e0 27 (sA e1 9 (sA e2 3 nid)) X := by
    refine (tri_lift (fun v => q1 _) m2').trans (sA_congr fun Y => ?_)
    exact (tri_lift (p1 Y) m2).trans (sA_congr a2)
  have s3 : tri 16 (sp e3) (bm 65535 [e0, e1, e2]) (sA e0 27 (sA e1 9 (sA e2 3 nid)) X) = sA e0 27 (sA e1 9 (sA e2 3 (sA e3 1 nid))) X := by
    refine (tri_lift (fun v => q12 _) m3'').trans (sA_congr fun Y => ?_)
    refine (tri_lift (fun v => q2 _) m3').trans (sA_congr fun Z => ?_)
    exact (tri_lift (p2 Z) m3).trans (sA_congr a3)
  show tri 16 (sp e3) (bm 65535 [e0, e1, e2]) (tri 48 (sp e2) (bm 281474976710655 [e0, e1]) (tri 144 (sp e1) (jo (sp e0) (2 ^ 144 - 1) (2 ^ 144 - 1) (2 ^ 144 - 1)) (tri 432 (sp e0) (2 ^ 432 - 1) X))) =
    sA e0 27 (sA e1 9 (sA e2 3 (sA e3 1 nid))) X
  rw [s1, s2, s3]
theorem sf3_eq {e0 e1 e2 : Nat} (h0 : 144 ≤ sp e0) (h1 : 48 ≤ sp e1) (c0 : 3 * sp e1 ≤ sp e0) (X : Nat) : sf3 e0 e1 e2 X = spr3 e0 e1 e2 X := by
  have a0 : ∀ X, tri 144 (sp e0) (2 ^ 144 - 1) X = sA e0 9 nid X := fun X => tri_sA e0 9 X
  have a1 : ∀ X, tri 48 (sp e1) 281474976710655 (nid X) = sA e1 3 nid X := fun X => tri_sA e1 3 X
  have a2 : ∀ X, tri 16 (sp e2) 65535 (nid X) = sA e2 1 nid X := fun X => tri_sA e2 1 X
  have p0 : ∀ X v, nid (sl 9 v X) < 2 ^ sp e0 := fun X v => sl_lt h0
  have p1 : ∀ X v, nid (sl 3 v X) < 2 ^ sp e1 := fun X v => sl_lt h1
  have q1 : ∀ X, sA e1 3 nid X < 2 ^ sp e0 := fun X => sA_lt (p1 X) c0
  have m1 : 281474976710655 <<< (2 * 48) < 2 ^ sp e0 := Nat.lt_of_lt_of_le (show 281474976710655 <<< (2 * 48) < 2 ^ 144 by decide) (Nat.pow_le_pow_right (by decide) h0)
  have m2 : 65535 <<< (2 * 16) < 2 ^ sp e1 := Nat.lt_of_lt_of_le (show 65535 <<< (2 * 16) < 2 ^ 48 by decide) (Nat.pow_le_pow_right (by decide) h1)
  have m2' := bm_lt m2 c0
  have s1 : tri 48 (sp e1) (bm 281474976710655 [e0]) (tri 144 (sp e0) (2 ^ 144 - 1) X) = sA e0 9 (sA e1 3 nid) X := by
    rw [a0]; exact (tri_lift (p0 X) m1).trans (sA_congr a1)
  have s2 : tri 16 (sp e2) (bm 65535 [e0, e1]) (sA e0 9 (sA e1 3 nid) X) = sA e0 9 (sA e1 3 (sA e2 1 nid)) X := by
    refine (tri_lift (fun v => q1 _) m2').trans (sA_congr fun Y => ?_)
    exact (tri_lift (p1 Y) m2).trans (sA_congr a2)
  show tri 16 (sp e2) (bm 65535 [e0, e1]) (tri 48 (sp e1) (bm 281474976710655 [e0]) (tri 144 (sp e0) (2 ^ 144 - 1) X)) = sA e0 9 (sA e1 3 (sA e2 1 nid)) X
  rw [s1, s2]
end BookCrossing.Flag
