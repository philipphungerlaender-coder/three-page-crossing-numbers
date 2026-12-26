import BookCrossing.Flag.TabA
import BookCrossing.Flag.TabB
import BookCrossing.Flag.TabC
import BookCrossing.Flag.TabD
import BookCrossing.Flag.TabE
/-! The tables of products. -/
namespace BookCrossing.Flag
noncomputable def gtab1a : List (List (List (List Nat))) := [
  [ga_0, ga_1, [], ga_3, ga_4, ga_5, [], [], [], ga_9, ga_10, ga_11, ga_12, ga_13, ga_14, ga_15, ga_16, ga_17, [], [], [], [], [], [], [], [], []],
  [[], ga_28, ga_29, ga_30, ga_31, ga_32, ga_33, ga_34, ga_35, ga_36, ga_37, ga_38, ga_39, [], ga_41, ga_42, ga_43, ga_44, ga_45, ga_46, ga_47, ga_48, [], ga_50, ga_51, ga_52, []],
  [[], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], []],
  [[], ga_82, ga_83, ga_84, [], ga_86, ga_87, ga_88, [], [], ga_91, ga_92, ga_93, [], ga_95, ga_96, ga_97, [], [], ga_100, [], ga_102, [], ga_104, ga_105, ga_106, []],
  [[], ga_109, ga_110, [], [], ga_113, [], ga_115, [], [], [], ga_119, ga_120, [], ga_122, ga_123, [], [], [], ga_127, [], ga_129, [], [], ga_132, [], []],
  [[], [], [], [], [], ga_140, [], ga_142, [], [], [], [], [], [], [], ga_150, [], [], [], ga_154, [], ga_156, [], [], [], [], []],
  [[], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], []],
  [[], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], []],
  [[], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], []]]
noncomputable def gtab1b : List (List (List (List Nat))) := [
  [gb_0, gb_1, [], [], gb_4, gb_5, [], [], [], gb_9, gb_10, gb_11, gb_12, gb_13, gb_14, gb_15, gb_16, gb_17, [], [], [], [], [], [], [], [], []],
  [gb_27, gb_28, gb_29, gb_30, gb_31, gb_32, gb_33, gb_34, gb_35, gb_36, gb_37, gb_38, gb_39, [], gb_41, [], [], gb_44, gb_45, gb_46, gb_47, gb_48, gb_49, gb_50, gb_51, gb_52, gb_53],
  [[], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], []],
  [[], [], [], [], [], [], [], [], [], gb_90, gb_91, gb_92, gb_93, [], gb_95, [], [], gb_98, gb_99, gb_100, gb_101, gb_102, gb_103, gb_104, gb_105, gb_106, gb_107],
  [gb_108, gb_109, gb_110, [], gb_112, gb_113, [], [], gb_116, [], [], [], [], [], [], [], [], [], gb_126, gb_127, gb_128, gb_129, gb_130, [], gb_132, [], []],
  [gb_135, gb_136, gb_137, [], gb_139, gb_140, [], gb_142, [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], []],
  [[], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], []],
  [[], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], []],
  [[], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], []]]
noncomputable def gtab2 : List (List (List Nat)) := [gc_0, gc_1, [], gc_3, gc_4, gc_5, [], [], [], [], gc_10, gc_11, gc_12, [], gc_14, gc_15, [], [], [], [], [], [], [], [], [], [], []]
noncomputable def gsA : List (List Nat) := [ix [] gsA_0 0, ix [] gsA_1 0, ix [] gsA_2 0, ix [] gsA_2 1, ix [] gsA_1 1, ix [] gsA_0 1, ix [] gsA_6 0, ix [] gsA_7 0, ix [] gsA_8 0, ix [] gsA_8 1, ix [] gsA_7 1, ix [] gsA_6 1]
noncomputable def gsB : List (List Nat) := [ix [] gsB_0 0, ix [] gsB_1 0, ix [] gsB_2 0, ix [] gsB_2 1, ix [] gsB_1 1, ix [] gsB_0 1, ix [] gsB_6 0, ix [] gsB_7 0, ix [] gsB_8 0, ix [] gsB_8 1, ix [] gsB_7 1, ix [] gsB_6 1]
theorem gt3_nil : gt3 [] = [] := rfl
theorem gt4_nil : gt4 [] = [] := rfl
theorem gtab1a_eq : gtab1a = tab1a.map fun l => l.map gt3 := by
  simp only [gtab1a, tab1a, List.map_cons, List.map_nil, gt3_nil, ga_0.eq, ga_1.eq, ga_3.eq, ga_4.eq, ga_5.eq, ga_9.eq, ga_10.eq, ga_11.eq, ga_12.eq, ga_13.eq, ga_14.eq, ga_15.eq, ga_16.eq, ga_17.eq, ga_28.eq, ga_29.eq, ga_30.eq, ga_31.eq, ga_32.eq, ga_33.eq, ga_34.eq, ga_35.eq, ga_36.eq, ga_37.eq, ga_38.eq, ga_39.eq, ga_41.eq, ga_42.eq, ga_43.eq, ga_44.eq, ga_45.eq, ga_46.eq, ga_47.eq, ga_48.eq, ga_50.eq, ga_51.eq, ga_52.eq, ga_82.eq, ga_83.eq, ga_84.eq, ga_86.eq, ga_87.eq, ga_88.eq, ga_91.eq, ga_92.eq, ga_93.eq, ga_95.eq, ga_96.eq, ga_97.eq, ga_100.eq, ga_102.eq, ga_104.eq, ga_105.eq, ga_106.eq, ga_109.eq, ga_110.eq, ga_113.eq, ga_115.eq, ga_119.eq, ga_120.eq, ga_122.eq, ga_123.eq, ga_127.eq, ga_129.eq, ga_132.eq, ga_140.eq, ga_142.eq, ga_150.eq, ga_154.eq, ga_156.eq]
theorem gtab1b_eq : gtab1b = tab1b.map fun l => l.map gt3 := by
  simp only [gtab1b, tab1b, List.map_cons, List.map_nil, gt3_nil, gb_0.eq, gb_1.eq, gb_4.eq, gb_5.eq, gb_9.eq, gb_10.eq, gb_11.eq, gb_12.eq, gb_13.eq, gb_14.eq, gb_15.eq, gb_16.eq, gb_17.eq, gb_27.eq, gb_28.eq, gb_29.eq, gb_30.eq, gb_31.eq, gb_32.eq, gb_33.eq, gb_34.eq, gb_35.eq, gb_36.eq, gb_37.eq, gb_38.eq, gb_39.eq, gb_41.eq, gb_44.eq, gb_45.eq, gb_46.eq, gb_47.eq, gb_48.eq, gb_49.eq, gb_50.eq, gb_51.eq, gb_52.eq, gb_53.eq, gb_90.eq, gb_91.eq, gb_92.eq, gb_93.eq, gb_95.eq, gb_98.eq, gb_99.eq, gb_100.eq, gb_101.eq, gb_102.eq, gb_103.eq, gb_104.eq, gb_105.eq, gb_106.eq, gb_107.eq, gb_108.eq, gb_109.eq, gb_110.eq, gb_112.eq, gb_113.eq, gb_116.eq, gb_126.eq, gb_127.eq, gb_128.eq, gb_129.eq, gb_130.eq, gb_132.eq, gb_135.eq, gb_136.eq, gb_137.eq, gb_139.eq, gb_140.eq, gb_142.eq]
theorem gtab2_eq : gtab2 = tab2.map gt4 := by
  simp only [gtab2, tab2, List.map_cons, List.map_nil, gt4_nil, gc_0.eq, gc_1.eq, gc_3.eq, gc_4.eq, gc_5.eq, gc_10.eq, gc_11.eq, gc_12.eq, gc_14.eq, gc_15.eq]
theorem gsA_eq : gsA = tab (symA dd_0) gap_12 := by
  simp only [gsA, ← gsA_0.eq, ← gsA_1.eq, ← gsA_2.eq, ← gsA_6.eq, ← gsA_7.eq, ← gsA_8.eq]
  rfl
theorem gsB_eq : gsB = tab (symB dd_1) gap_12 := by
  simp only [gsB, ← gsB_0.eq, ← gsB_1.eq, ← gsB_2.eq, ← gsB_6.eq, ← gsB_7.eq, ← gsB_8.eq]
  rfl
end BookCrossing.Flag
