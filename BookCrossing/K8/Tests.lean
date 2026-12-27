import BookCrossing.K8.Facts
import BookCrossing.K8.C_0_0
import BookCrossing.K8.C_0_1
import BookCrossing.K8.C_0_3
import BookCrossing.K8.C_0_4
import BookCrossing.K8.C_0_5
import BookCrossing.K8.C_1_0
import BookCrossing.K8.C_1_1
import BookCrossing.K8.C_1_3
import BookCrossing.K8.C_1_4
import BookCrossing.K8.C_1_5
import BookCrossing.K8.C_2_0
import BookCrossing.K8.C_2_1
import BookCrossing.K8.C_2_3
import BookCrossing.K8.C_2_4
import BookCrossing.K8.C_2_5
import BookCrossing.K8.C_3_0
import BookCrossing.K8.C_3_1
import BookCrossing.K8.C_3_3
import BookCrossing.K8.C_3_4
import BookCrossing.K8.C_3_5
import BookCrossing.K8.C_4_0
import BookCrossing.K8.C_4_1
import BookCrossing.K8.C_4_3
import BookCrossing.K8.C_4_4
import BookCrossing.K8.C_4_5
import BookCrossing.K8.D_0_0
import BookCrossing.K8.D_0_1
import BookCrossing.K8.D_0_3
import BookCrossing.K8.D_0_4
import BookCrossing.K8.D_0_5
import BookCrossing.K8.D_1_0
import BookCrossing.K8.D_1_1
import BookCrossing.K8.D_1_3
import BookCrossing.K8.D_1_4
import BookCrossing.K8.D_1_5
import BookCrossing.K8.D_2_0
import BookCrossing.K8.D_2_1
import BookCrossing.K8.D_2_3
import BookCrossing.K8.D_2_4
import BookCrossing.K8.D_2_5
import BookCrossing.K8.D_3_0
import BookCrossing.K8.D_3_1
import BookCrossing.K8.D_3_3
import BookCrossing.K8.D_3_4
import BookCrossing.K8.D_3_5
import BookCrossing.K8.D_4_0
import BookCrossing.K8.D_4_1
import BookCrossing.K8.D_4_3
import BookCrossing.K8.D_4_4
import BookCrossing.K8.D_4_5
import BookCrossing.K8.C_rows_0
import BookCrossing.K8.C_rows_1
import BookCrossing.K8.C_rows_2
import BookCrossing.K8.C_rows_3
import BookCrossing.K8.C_rows_4
import BookCrossing.K8.D_rows_0
import BookCrossing.K8.D_rows_1
import BookCrossing.K8.D_rows_2
import BookCrossing.K8.D_rows_3
import BookCrossing.K8.D_rows_4
/-! All tests of the two certificates. -/
namespace BookCrossing.K8
open BookCrossing BookCrossing.Check BookCrossing.Cyclic

theorem split_opt (p : Opt → Bool) (h0 : ((opt.drop 0).take 6).all p = true) (h1 : ((opt.drop 6).take 6).all p = true) (h2 : ((opt.drop 12).take 6).all p = true) (h3 : ((opt.drop 18).take 6).all p = true) (h4 : ((opt.drop 24).take 6).all p = true) (h5 : ((opt.drop 30).take 6).all p = true) (h6 : ((opt.drop 36).take 6).all p = true) (h7 : ((opt.drop 42).take 6).all p = true) (h8 : ((opt.drop 48).take 6).all p = true) (h9 : ((opt.drop 54).take 6).all p = true) (h10 : ((opt.drop 60).take 6).all p = true) (h11 : ((opt.drop 66).take 6).all p = true) :
    ∀ e, e ∈ opt → p e = true := by
  intro e he
  have h : opt = (opt.drop 0).take 6 ++ ((opt.drop 6).take 6 ++ ((opt.drop 12).take 6 ++ ((opt.drop 18).take 6 ++ ((opt.drop 24).take 6 ++ ((opt.drop 30).take 6 ++ ((opt.drop 36).take 6 ++ ((opt.drop 42).take 6 ++ ((opt.drop 48).take 6 ++ ((opt.drop 54).take 6 ++ ((opt.drop 60).take 6 ++ ((opt.drop 66).take 6))))))))))) := rfl
  rw [h] at he
  simp only [List.mem_append] at he
  rcases he with h | h | h | h | h | h | h | h | h | h | h | h
  · exact List.all_eq_true.mp h0 e h
  · exact List.all_eq_true.mp h1 e h
  · exact List.all_eq_true.mp h2 e h
  · exact List.all_eq_true.mp h3 e h
  · exact List.all_eq_true.mp h4 e h
  · exact List.all_eq_true.mp h5 e h
  · exact List.all_eq_true.mp h6 e h
  · exact List.all_eq_true.mp h7 e h
  · exact List.all_eq_true.mp h8 e h
  · exact List.all_eq_true.mp h9 e h
  · exact List.all_eq_true.mp h10 e h
  · exact List.all_eq_true.mp h11 e h
theorem five (P : Nat → Prop) (h0 : ∀ a, a < 27 → P (0 * 27 + a)) (h1 : ∀ a, a < 27 → P (1 * 27 + a)) (h3 : ∀ a, a < 27 → P (3 * 27 + a)) (h4 : ∀ a, a < 27 → P (4 * 27 + a)) (h5 : ∀ a, a < 27 → P (5 * 27 + a)) :
    ∀ p, p ∈ [0, 1, 3, 4, 5] → ∀ a, a < 27 → P (p * 27 + a) := by
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl
  · exact h0
  · exact h1
  · exact h3
  · exact h4
  · exact h5
theorem all27 (P : Nat → Prop) (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) (h4 : P 4) (h5 : P 5) (h6 : P 6) (h7 : P 7) (h8 : P 8) (h9 : P 9) (h10 : P 10) (h11 : P 11) (h12 : P 12) (h13 : P 13) (h14 : P 14) (h15 : P 15) (h16 : P 16) (h17 : P 17) (h18 : P 18) (h19 : P 19) (h20 : P 20) (h21 : P 21) (h22 : P 22) (h23 : P 23) (h24 : P 24) (h25 : P 25) (h26 : P 26) : ∀ a, a < 27 → P a
  | 0, _ => h0 | 1, _ => h1 | 2, _ => h2 | 3, _ => h3 | 4, _ => h4 | 5, _ => h5 | 6, _ => h6 | 7, _ => h7 | 8, _ => h8 | 9, _ => h9 | 10, _ => h10 | 11, _ => h11 | 12, _ => h12 | 13, _ => h13 | 14, _ => h14 | 15, _ => h15 | 16, _ => h16 | 17, _ => h17 | 18, _ => h18 | 19, _ => h19 | 20, _ => h20 | 21, _ => h21 | 22, _ => h22 | 23, _ => h23 | 24, _ => h24 | 25, _ => h25 | 26, _ => h26
  | _ + 27, h => absurd h (by omega)
theorem testsC0 : C8.Tests 0 where
  blocks := five (fun a => C8.blkT 0 a = true)
    (all27 _ c_0_0 c_0_1 c_0_2 c_0_3 c_0_4 c_0_5 c_0_6 c_0_7 c_0_8 c_0_9 c_0_10 c_0_11 c_0_12 c_0_13 c_0_14 c_0_15 c_0_16 c_0_17 c_0_18 c_0_19 c_0_20 c_0_21 c_0_22 c_0_23 c_0_24 c_0_25 c_0_26)
    (all27 _ c_0_27 c_0_28 c_0_29 c_0_30 c_0_31 c_0_32 c_0_33 c_0_34 c_0_35 c_0_36 c_0_37 c_0_38 c_0_39 c_0_40 c_0_41 c_0_42 c_0_43 c_0_44 c_0_45 c_0_46 c_0_47 c_0_48 c_0_49 c_0_50 c_0_51 c_0_52 c_0_53)
    (all27 _ c_0_81 c_0_82 c_0_83 c_0_84 c_0_85 c_0_86 c_0_87 c_0_88 c_0_89 c_0_90 c_0_91 c_0_92 c_0_93 c_0_94 c_0_95 c_0_96 c_0_97 c_0_98 c_0_99 c_0_100 c_0_101 c_0_102 c_0_103 c_0_104 c_0_105 c_0_106 c_0_107)
    (all27 _ c_0_108 c_0_109 c_0_110 c_0_111 c_0_112 c_0_113 c_0_114 c_0_115 c_0_116 c_0_117 c_0_118 c_0_119 c_0_120 c_0_121 c_0_122 c_0_123 c_0_124 c_0_125 c_0_126 c_0_127 c_0_128 c_0_129 c_0_130 c_0_131 c_0_132 c_0_133 c_0_134)
    (all27 _ c_0_135 c_0_136 c_0_137 c_0_138 c_0_139 c_0_140 c_0_141 c_0_142 c_0_143 c_0_144 c_0_145 c_0_146 c_0_147 c_0_148 c_0_149 c_0_150 c_0_151 c_0_152 c_0_153 c_0_154 c_0_155 c_0_156 c_0_157 c_0_158 c_0_159 c_0_160 c_0_161)
  rows := split_opt (fun e => C8.rowO 0 e.c) cr_0_0 cr_0_1 cr_0_2 cr_0_3 cr_0_4 cr_0_5 cr_0_6 cr_0_7 cr_0_8 cr_0_9 cr_0_10 cr_0_11
theorem testsC1 : C8.Tests 1 where
  blocks := five (fun a => C8.blkT 1 a = true)
    (all27 _ c_1_0 c_1_1 c_1_2 c_1_3 c_1_4 c_1_5 c_1_6 c_1_7 c_1_8 c_1_9 c_1_10 c_1_11 c_1_12 c_1_13 c_1_14 c_1_15 c_1_16 c_1_17 c_1_18 c_1_19 c_1_20 c_1_21 c_1_22 c_1_23 c_1_24 c_1_25 c_1_26)
    (all27 _ c_1_27 c_1_28 c_1_29 c_1_30 c_1_31 c_1_32 c_1_33 c_1_34 c_1_35 c_1_36 c_1_37 c_1_38 c_1_39 c_1_40 c_1_41 c_1_42 c_1_43 c_1_44 c_1_45 c_1_46 c_1_47 c_1_48 c_1_49 c_1_50 c_1_51 c_1_52 c_1_53)
    (all27 _ c_1_81 c_1_82 c_1_83 c_1_84 c_1_85 c_1_86 c_1_87 c_1_88 c_1_89 c_1_90 c_1_91 c_1_92 c_1_93 c_1_94 c_1_95 c_1_96 c_1_97 c_1_98 c_1_99 c_1_100 c_1_101 c_1_102 c_1_103 c_1_104 c_1_105 c_1_106 c_1_107)
    (all27 _ c_1_108 c_1_109 c_1_110 c_1_111 c_1_112 c_1_113 c_1_114 c_1_115 c_1_116 c_1_117 c_1_118 c_1_119 c_1_120 c_1_121 c_1_122 c_1_123 c_1_124 c_1_125 c_1_126 c_1_127 c_1_128 c_1_129 c_1_130 c_1_131 c_1_132 c_1_133 c_1_134)
    (all27 _ c_1_135 c_1_136 c_1_137 c_1_138 c_1_139 c_1_140 c_1_141 c_1_142 c_1_143 c_1_144 c_1_145 c_1_146 c_1_147 c_1_148 c_1_149 c_1_150 c_1_151 c_1_152 c_1_153 c_1_154 c_1_155 c_1_156 c_1_157 c_1_158 c_1_159 c_1_160 c_1_161)
  rows := split_opt (fun e => C8.rowO 1 e.c) cr_1_0 cr_1_1 cr_1_2 cr_1_3 cr_1_4 cr_1_5 cr_1_6 cr_1_7 cr_1_8 cr_1_9 cr_1_10 cr_1_11
theorem testsC2 : C8.Tests 2 where
  blocks := five (fun a => C8.blkT 2 a = true)
    (all27 _ c_2_0 c_2_1 c_2_2 c_2_3 c_2_4 c_2_5 c_2_6 c_2_7 c_2_8 c_2_9 c_2_10 c_2_11 c_2_12 c_2_13 c_2_14 c_2_15 c_2_16 c_2_17 c_2_18 c_2_19 c_2_20 c_2_21 c_2_22 c_2_23 c_2_24 c_2_25 c_2_26)
    (all27 _ c_2_27 c_2_28 c_2_29 c_2_30 c_2_31 c_2_32 c_2_33 c_2_34 c_2_35 c_2_36 c_2_37 c_2_38 c_2_39 c_2_40 c_2_41 c_2_42 c_2_43 c_2_44 c_2_45 c_2_46 c_2_47 c_2_48 c_2_49 c_2_50 c_2_51 c_2_52 c_2_53)
    (all27 _ c_2_81 c_2_82 c_2_83 c_2_84 c_2_85 c_2_86 c_2_87 c_2_88 c_2_89 c_2_90 c_2_91 c_2_92 c_2_93 c_2_94 c_2_95 c_2_96 c_2_97 c_2_98 c_2_99 c_2_100 c_2_101 c_2_102 c_2_103 c_2_104 c_2_105 c_2_106 c_2_107)
    (all27 _ c_2_108 c_2_109 c_2_110 c_2_111 c_2_112 c_2_113 c_2_114 c_2_115 c_2_116 c_2_117 c_2_118 c_2_119 c_2_120 c_2_121 c_2_122 c_2_123 c_2_124 c_2_125 c_2_126 c_2_127 c_2_128 c_2_129 c_2_130 c_2_131 c_2_132 c_2_133 c_2_134)
    (all27 _ c_2_135 c_2_136 c_2_137 c_2_138 c_2_139 c_2_140 c_2_141 c_2_142 c_2_143 c_2_144 c_2_145 c_2_146 c_2_147 c_2_148 c_2_149 c_2_150 c_2_151 c_2_152 c_2_153 c_2_154 c_2_155 c_2_156 c_2_157 c_2_158 c_2_159 c_2_160 c_2_161)
  rows := split_opt (fun e => C8.rowO 2 e.c) cr_2_0 cr_2_1 cr_2_2 cr_2_3 cr_2_4 cr_2_5 cr_2_6 cr_2_7 cr_2_8 cr_2_9 cr_2_10 cr_2_11
theorem testsC3 : C8.Tests 3 where
  blocks := five (fun a => C8.blkT 3 a = true)
    (all27 _ c_3_0 c_3_1 c_3_2 c_3_3 c_3_4 c_3_5 c_3_6 c_3_7 c_3_8 c_3_9 c_3_10 c_3_11 c_3_12 c_3_13 c_3_14 c_3_15 c_3_16 c_3_17 c_3_18 c_3_19 c_3_20 c_3_21 c_3_22 c_3_23 c_3_24 c_3_25 c_3_26)
    (all27 _ c_3_27 c_3_28 c_3_29 c_3_30 c_3_31 c_3_32 c_3_33 c_3_34 c_3_35 c_3_36 c_3_37 c_3_38 c_3_39 c_3_40 c_3_41 c_3_42 c_3_43 c_3_44 c_3_45 c_3_46 c_3_47 c_3_48 c_3_49 c_3_50 c_3_51 c_3_52 c_3_53)
    (all27 _ c_3_81 c_3_82 c_3_83 c_3_84 c_3_85 c_3_86 c_3_87 c_3_88 c_3_89 c_3_90 c_3_91 c_3_92 c_3_93 c_3_94 c_3_95 c_3_96 c_3_97 c_3_98 c_3_99 c_3_100 c_3_101 c_3_102 c_3_103 c_3_104 c_3_105 c_3_106 c_3_107)
    (all27 _ c_3_108 c_3_109 c_3_110 c_3_111 c_3_112 c_3_113 c_3_114 c_3_115 c_3_116 c_3_117 c_3_118 c_3_119 c_3_120 c_3_121 c_3_122 c_3_123 c_3_124 c_3_125 c_3_126 c_3_127 c_3_128 c_3_129 c_3_130 c_3_131 c_3_132 c_3_133 c_3_134)
    (all27 _ c_3_135 c_3_136 c_3_137 c_3_138 c_3_139 c_3_140 c_3_141 c_3_142 c_3_143 c_3_144 c_3_145 c_3_146 c_3_147 c_3_148 c_3_149 c_3_150 c_3_151 c_3_152 c_3_153 c_3_154 c_3_155 c_3_156 c_3_157 c_3_158 c_3_159 c_3_160 c_3_161)
  rows := split_opt (fun e => C8.rowO 3 e.c) cr_3_0 cr_3_1 cr_3_2 cr_3_3 cr_3_4 cr_3_5 cr_3_6 cr_3_7 cr_3_8 cr_3_9 cr_3_10 cr_3_11
theorem testsC4 : C8.Tests 4 where
  blocks := five (fun a => C8.blkT 4 a = true)
    (all27 _ c_4_0 c_4_1 c_4_2 c_4_3 c_4_4 c_4_5 c_4_6 c_4_7 c_4_8 c_4_9 c_4_10 c_4_11 c_4_12 c_4_13 c_4_14 c_4_15 c_4_16 c_4_17 c_4_18 c_4_19 c_4_20 c_4_21 c_4_22 c_4_23 c_4_24 c_4_25 c_4_26)
    (all27 _ c_4_27 c_4_28 c_4_29 c_4_30 c_4_31 c_4_32 c_4_33 c_4_34 c_4_35 c_4_36 c_4_37 c_4_38 c_4_39 c_4_40 c_4_41 c_4_42 c_4_43 c_4_44 c_4_45 c_4_46 c_4_47 c_4_48 c_4_49 c_4_50 c_4_51 c_4_52 c_4_53)
    (all27 _ c_4_81 c_4_82 c_4_83 c_4_84 c_4_85 c_4_86 c_4_87 c_4_88 c_4_89 c_4_90 c_4_91 c_4_92 c_4_93 c_4_94 c_4_95 c_4_96 c_4_97 c_4_98 c_4_99 c_4_100 c_4_101 c_4_102 c_4_103 c_4_104 c_4_105 c_4_106 c_4_107)
    (all27 _ c_4_108 c_4_109 c_4_110 c_4_111 c_4_112 c_4_113 c_4_114 c_4_115 c_4_116 c_4_117 c_4_118 c_4_119 c_4_120 c_4_121 c_4_122 c_4_123 c_4_124 c_4_125 c_4_126 c_4_127 c_4_128 c_4_129 c_4_130 c_4_131 c_4_132 c_4_133 c_4_134)
    (all27 _ c_4_135 c_4_136 c_4_137 c_4_138 c_4_139 c_4_140 c_4_141 c_4_142 c_4_143 c_4_144 c_4_145 c_4_146 c_4_147 c_4_148 c_4_149 c_4_150 c_4_151 c_4_152 c_4_153 c_4_154 c_4_155 c_4_156 c_4_157 c_4_158 c_4_159 c_4_160 c_4_161)
  rows := split_opt (fun e => C8.rowO 4 e.c) cr_4_0 cr_4_1 cr_4_2 cr_4_3 cr_4_4 cr_4_5 cr_4_6 cr_4_7 cr_4_8 cr_4_9 cr_4_10 cr_4_11
theorem testsC (d : Nat) (h : 2 * d ≤ C8.m) : C8.Tests d := by
  have h' : 2 * d ≤ 8 := h
  match d, h' with
  | 0, _ => exact testsC0
  | 1, _ => exact testsC1
  | 2, _ => exact testsC2
  | 3, _ => exact testsC3
  | 4, _ => exact testsC4
theorem testsD0 : D8.Tests 0 where
  blocks := five (fun a => D8.blkT 0 a = true)
    (all27 _ d_0_0 d_0_1 d_0_2 d_0_3 d_0_4 d_0_5 d_0_6 d_0_7 d_0_8 d_0_9 d_0_10 d_0_11 d_0_12 d_0_13 d_0_14 d_0_15 d_0_16 d_0_17 d_0_18 d_0_19 d_0_20 d_0_21 d_0_22 d_0_23 d_0_24 d_0_25 d_0_26)
    (all27 _ d_0_27 d_0_28 d_0_29 d_0_30 d_0_31 d_0_32 d_0_33 d_0_34 d_0_35 d_0_36 d_0_37 d_0_38 d_0_39 d_0_40 d_0_41 d_0_42 d_0_43 d_0_44 d_0_45 d_0_46 d_0_47 d_0_48 d_0_49 d_0_50 d_0_51 d_0_52 d_0_53)
    (all27 _ d_0_81 d_0_82 d_0_83 d_0_84 d_0_85 d_0_86 d_0_87 d_0_88 d_0_89 d_0_90 d_0_91 d_0_92 d_0_93 d_0_94 d_0_95 d_0_96 d_0_97 d_0_98 d_0_99 d_0_100 d_0_101 d_0_102 d_0_103 d_0_104 d_0_105 d_0_106 d_0_107)
    (all27 _ d_0_108 d_0_109 d_0_110 d_0_111 d_0_112 d_0_113 d_0_114 d_0_115 d_0_116 d_0_117 d_0_118 d_0_119 d_0_120 d_0_121 d_0_122 d_0_123 d_0_124 d_0_125 d_0_126 d_0_127 d_0_128 d_0_129 d_0_130 d_0_131 d_0_132 d_0_133 d_0_134)
    (all27 _ d_0_135 d_0_136 d_0_137 d_0_138 d_0_139 d_0_140 d_0_141 d_0_142 d_0_143 d_0_144 d_0_145 d_0_146 d_0_147 d_0_148 d_0_149 d_0_150 d_0_151 d_0_152 d_0_153 d_0_154 d_0_155 d_0_156 d_0_157 d_0_158 d_0_159 d_0_160 d_0_161)
  rows := split_opt (fun e => D8.rowO 0 e.c) dr_0_0 dr_0_1 dr_0_2 dr_0_3 dr_0_4 dr_0_5 dr_0_6 dr_0_7 dr_0_8 dr_0_9 dr_0_10 dr_0_11
theorem testsD1 : D8.Tests 1 where
  blocks := five (fun a => D8.blkT 1 a = true)
    (all27 _ d_1_0 d_1_1 d_1_2 d_1_3 d_1_4 d_1_5 d_1_6 d_1_7 d_1_8 d_1_9 d_1_10 d_1_11 d_1_12 d_1_13 d_1_14 d_1_15 d_1_16 d_1_17 d_1_18 d_1_19 d_1_20 d_1_21 d_1_22 d_1_23 d_1_24 d_1_25 d_1_26)
    (all27 _ d_1_27 d_1_28 d_1_29 d_1_30 d_1_31 d_1_32 d_1_33 d_1_34 d_1_35 d_1_36 d_1_37 d_1_38 d_1_39 d_1_40 d_1_41 d_1_42 d_1_43 d_1_44 d_1_45 d_1_46 d_1_47 d_1_48 d_1_49 d_1_50 d_1_51 d_1_52 d_1_53)
    (all27 _ d_1_81 d_1_82 d_1_83 d_1_84 d_1_85 d_1_86 d_1_87 d_1_88 d_1_89 d_1_90 d_1_91 d_1_92 d_1_93 d_1_94 d_1_95 d_1_96 d_1_97 d_1_98 d_1_99 d_1_100 d_1_101 d_1_102 d_1_103 d_1_104 d_1_105 d_1_106 d_1_107)
    (all27 _ d_1_108 d_1_109 d_1_110 d_1_111 d_1_112 d_1_113 d_1_114 d_1_115 d_1_116 d_1_117 d_1_118 d_1_119 d_1_120 d_1_121 d_1_122 d_1_123 d_1_124 d_1_125 d_1_126 d_1_127 d_1_128 d_1_129 d_1_130 d_1_131 d_1_132 d_1_133 d_1_134)
    (all27 _ d_1_135 d_1_136 d_1_137 d_1_138 d_1_139 d_1_140 d_1_141 d_1_142 d_1_143 d_1_144 d_1_145 d_1_146 d_1_147 d_1_148 d_1_149 d_1_150 d_1_151 d_1_152 d_1_153 d_1_154 d_1_155 d_1_156 d_1_157 d_1_158 d_1_159 d_1_160 d_1_161)
  rows := split_opt (fun e => D8.rowO 1 e.c) dr_1_0 dr_1_1 dr_1_2 dr_1_3 dr_1_4 dr_1_5 dr_1_6 dr_1_7 dr_1_8 dr_1_9 dr_1_10 dr_1_11
theorem testsD2 : D8.Tests 2 where
  blocks := five (fun a => D8.blkT 2 a = true)
    (all27 _ d_2_0 d_2_1 d_2_2 d_2_3 d_2_4 d_2_5 d_2_6 d_2_7 d_2_8 d_2_9 d_2_10 d_2_11 d_2_12 d_2_13 d_2_14 d_2_15 d_2_16 d_2_17 d_2_18 d_2_19 d_2_20 d_2_21 d_2_22 d_2_23 d_2_24 d_2_25 d_2_26)
    (all27 _ d_2_27 d_2_28 d_2_29 d_2_30 d_2_31 d_2_32 d_2_33 d_2_34 d_2_35 d_2_36 d_2_37 d_2_38 d_2_39 d_2_40 d_2_41 d_2_42 d_2_43 d_2_44 d_2_45 d_2_46 d_2_47 d_2_48 d_2_49 d_2_50 d_2_51 d_2_52 d_2_53)
    (all27 _ d_2_81 d_2_82 d_2_83 d_2_84 d_2_85 d_2_86 d_2_87 d_2_88 d_2_89 d_2_90 d_2_91 d_2_92 d_2_93 d_2_94 d_2_95 d_2_96 d_2_97 d_2_98 d_2_99 d_2_100 d_2_101 d_2_102 d_2_103 d_2_104 d_2_105 d_2_106 d_2_107)
    (all27 _ d_2_108 d_2_109 d_2_110 d_2_111 d_2_112 d_2_113 d_2_114 d_2_115 d_2_116 d_2_117 d_2_118 d_2_119 d_2_120 d_2_121 d_2_122 d_2_123 d_2_124 d_2_125 d_2_126 d_2_127 d_2_128 d_2_129 d_2_130 d_2_131 d_2_132 d_2_133 d_2_134)
    (all27 _ d_2_135 d_2_136 d_2_137 d_2_138 d_2_139 d_2_140 d_2_141 d_2_142 d_2_143 d_2_144 d_2_145 d_2_146 d_2_147 d_2_148 d_2_149 d_2_150 d_2_151 d_2_152 d_2_153 d_2_154 d_2_155 d_2_156 d_2_157 d_2_158 d_2_159 d_2_160 d_2_161)
  rows := split_opt (fun e => D8.rowO 2 e.c) dr_2_0 dr_2_1 dr_2_2 dr_2_3 dr_2_4 dr_2_5 dr_2_6 dr_2_7 dr_2_8 dr_2_9 dr_2_10 dr_2_11
theorem testsD3 : D8.Tests 3 where
  blocks := five (fun a => D8.blkT 3 a = true)
    (all27 _ d_3_0 d_3_1 d_3_2 d_3_3 d_3_4 d_3_5 d_3_6 d_3_7 d_3_8 d_3_9 d_3_10 d_3_11 d_3_12 d_3_13 d_3_14 d_3_15 d_3_16 d_3_17 d_3_18 d_3_19 d_3_20 d_3_21 d_3_22 d_3_23 d_3_24 d_3_25 d_3_26)
    (all27 _ d_3_27 d_3_28 d_3_29 d_3_30 d_3_31 d_3_32 d_3_33 d_3_34 d_3_35 d_3_36 d_3_37 d_3_38 d_3_39 d_3_40 d_3_41 d_3_42 d_3_43 d_3_44 d_3_45 d_3_46 d_3_47 d_3_48 d_3_49 d_3_50 d_3_51 d_3_52 d_3_53)
    (all27 _ d_3_81 d_3_82 d_3_83 d_3_84 d_3_85 d_3_86 d_3_87 d_3_88 d_3_89 d_3_90 d_3_91 d_3_92 d_3_93 d_3_94 d_3_95 d_3_96 d_3_97 d_3_98 d_3_99 d_3_100 d_3_101 d_3_102 d_3_103 d_3_104 d_3_105 d_3_106 d_3_107)
    (all27 _ d_3_108 d_3_109 d_3_110 d_3_111 d_3_112 d_3_113 d_3_114 d_3_115 d_3_116 d_3_117 d_3_118 d_3_119 d_3_120 d_3_121 d_3_122 d_3_123 d_3_124 d_3_125 d_3_126 d_3_127 d_3_128 d_3_129 d_3_130 d_3_131 d_3_132 d_3_133 d_3_134)
    (all27 _ d_3_135 d_3_136 d_3_137 d_3_138 d_3_139 d_3_140 d_3_141 d_3_142 d_3_143 d_3_144 d_3_145 d_3_146 d_3_147 d_3_148 d_3_149 d_3_150 d_3_151 d_3_152 d_3_153 d_3_154 d_3_155 d_3_156 d_3_157 d_3_158 d_3_159 d_3_160 d_3_161)
  rows := split_opt (fun e => D8.rowO 3 e.c) dr_3_0 dr_3_1 dr_3_2 dr_3_3 dr_3_4 dr_3_5 dr_3_6 dr_3_7 dr_3_8 dr_3_9 dr_3_10 dr_3_11
theorem testsD4 : D8.Tests 4 where
  blocks := five (fun a => D8.blkT 4 a = true)
    (all27 _ d_4_0 d_4_1 d_4_2 d_4_3 d_4_4 d_4_5 d_4_6 d_4_7 d_4_8 d_4_9 d_4_10 d_4_11 d_4_12 d_4_13 d_4_14 d_4_15 d_4_16 d_4_17 d_4_18 d_4_19 d_4_20 d_4_21 d_4_22 d_4_23 d_4_24 d_4_25 d_4_26)
    (all27 _ d_4_27 d_4_28 d_4_29 d_4_30 d_4_31 d_4_32 d_4_33 d_4_34 d_4_35 d_4_36 d_4_37 d_4_38 d_4_39 d_4_40 d_4_41 d_4_42 d_4_43 d_4_44 d_4_45 d_4_46 d_4_47 d_4_48 d_4_49 d_4_50 d_4_51 d_4_52 d_4_53)
    (all27 _ d_4_81 d_4_82 d_4_83 d_4_84 d_4_85 d_4_86 d_4_87 d_4_88 d_4_89 d_4_90 d_4_91 d_4_92 d_4_93 d_4_94 d_4_95 d_4_96 d_4_97 d_4_98 d_4_99 d_4_100 d_4_101 d_4_102 d_4_103 d_4_104 d_4_105 d_4_106 d_4_107)
    (all27 _ d_4_108 d_4_109 d_4_110 d_4_111 d_4_112 d_4_113 d_4_114 d_4_115 d_4_116 d_4_117 d_4_118 d_4_119 d_4_120 d_4_121 d_4_122 d_4_123 d_4_124 d_4_125 d_4_126 d_4_127 d_4_128 d_4_129 d_4_130 d_4_131 d_4_132 d_4_133 d_4_134)
    (all27 _ d_4_135 d_4_136 d_4_137 d_4_138 d_4_139 d_4_140 d_4_141 d_4_142 d_4_143 d_4_144 d_4_145 d_4_146 d_4_147 d_4_148 d_4_149 d_4_150 d_4_151 d_4_152 d_4_153 d_4_154 d_4_155 d_4_156 d_4_157 d_4_158 d_4_159 d_4_160 d_4_161)
  rows := split_opt (fun e => D8.rowO 4 e.c) dr_4_0 dr_4_1 dr_4_2 dr_4_3 dr_4_4 dr_4_5 dr_4_6 dr_4_7 dr_4_8 dr_4_9 dr_4_10 dr_4_11
theorem testsD (d : Nat) (h : 2 * d ≤ D8.m) : D8.Tests d := by
  have h' : 2 * d ≤ 8 := h
  match d, h' with
  | 0, _ => exact testsD0
  | 1, _ => exact testsD1
  | 2, _ => exact testsD2
  | 3, _ => exact testsD3
  | 4, _ => exact testsD4
end BookCrossing.K8
