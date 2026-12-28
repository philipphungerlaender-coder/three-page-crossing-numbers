import BookCrossing.K8.Small.E32.Dead0
import BookCrossing.K8.Small.E32.Dead1
import BookCrossing.K8.Small.E32.Dead2
import BookCrossing.K8.Small.E32.Dead3
import BookCrossing.K8.Small.E32.Dead4
import BookCrossing.K8.Small.E32.Dead5
import BookCrossing.K8.Small.E32.L32_0
import BookCrossing.K8.Small.E32.L32_1
import BookCrossing.K8.Small.E32.L32_2
import BookCrossing.K8.Small.E32.L32_3
import BookCrossing.K8.Small.E32.L32_4
import BookCrossing.K8.Small.E32.L32_5
import BookCrossing.K8.Small.E32.L32_6
import BookCrossing.K8.Small.E32.L32_7
import BookCrossing.K8.Small.E32.L32_8
import BookCrossing.K8.Small.E32.L32_9
import BookCrossing.K8.Small.E32.L32_10
import BookCrossing.K8.Small.E32.L32_11
import BookCrossing.K8.Small.E32.L32_12
import BookCrossing.K8.Small.E32.L32_13
import BookCrossing.K8.Small.E32.L32_14
import BookCrossing.K8.Small.E32.L32_15
import BookCrossing.K8.Small.E32.L32_16
import BookCrossing.K8.Small.E32.L32_17
import BookCrossing.K8.Small.E32.L32_18
import BookCrossing.K8.Small.E32.L32_19
import BookCrossing.K8.Small.E32.L32_20
import BookCrossing.K8.Small.E32.L32_21
import BookCrossing.K8.Small.E32.L32_22
import BookCrossing.K8.Small.E32.L32_23
import BookCrossing.K8.Small.E32.L32_24
import BookCrossing.K8.Small.E32.L32_25
import BookCrossing.K8.Small.E32.L32_26
import BookCrossing.K8.Small.E32.L32_27
import BookCrossing.K8.Small.E32.L32_28
import BookCrossing.K8.Small.E32.L32_29
import BookCrossing.K8.Small.E32.L32_30
import BookCrossing.K8.Small.E32.L32_31
import BookCrossing.K8.Small.E32.L32_32
import BookCrossing.K8.Small.E32.L32_33
import BookCrossing.K8.Small.E32.L32_34
import BookCrossing.K8.Small.E32.L32_35
import BookCrossing.K8.Small.E32.L32_36
import BookCrossing.K8.Small.E32.L32_37
import BookCrossing.K8.Small.E32.L32_38
import BookCrossing.K8.Small.E32.L32_39
import BookCrossing.K8.Small.E32.L32_40
import BookCrossing.K8.Small.E32.L32_41
import BookCrossing.K8.Small.E32.L32_42
import BookCrossing.K8.Small.E32.L32_43
import BookCrossing.K8.Small.E32.L32_44
import BookCrossing.K8.Small.E32.L32_45
import BookCrossing.K8.Small.E32.L32_46
import BookCrossing.K8.Small.E32.L32_47
import BookCrossing.K8.Small.E32.L32_48
import BookCrossing.K8.Small.E32.L32_49
import BookCrossing.K8.Small.E32.L32_50
import BookCrossing.K8.Small.E32.L32_51
import BookCrossing.K8.Small.E32.L32_52
import BookCrossing.K8.Small.E32.L32_53
import BookCrossing.K8.Small.E32.L32_54
import BookCrossing.K8.Small.E32.L32_55
import BookCrossing.K8.Small.E32.L32_56
import BookCrossing.K8.Small.E32.L32_57
import BookCrossing.K8.Small.E32.L32_58
import BookCrossing.K8.Small.E32.Live32_0
import BookCrossing.K8.Small.E32.Live32_1
import BookCrossing.K8.Small.E32.Live32_2
import BookCrossing.K8.Small.E32.Live32_3
import BookCrossing.K8.Small.E32.Live32_4
import BookCrossing.K8.Small.E32.Live32_5
import BookCrossing.K8.Small.E32.Live32_6
import BookCrossing.K8.Small.E32.Live32_7
import BookCrossing.K8.Small.E32.Live32_8
import BookCrossing.K8.Small.E32.Live32_9
import BookCrossing.K8.Small.E32.Live32_10
import BookCrossing.K8.Small.E32.Live32_11
import BookCrossing.K8.Small.E32.Live32_12
import BookCrossing.K8.Small.E32.Live32_13
import BookCrossing.K8.Small.E32.Live32_14
import BookCrossing.K8.Small.E32.Live32_15
import BookCrossing.K8.Small.E32.Live32_16
import BookCrossing.K8.Small.E32.Live32_17
import BookCrossing.K8.Small.E32.Bad32_0
import BookCrossing.K8.Small.E32.Bad32_1
import BookCrossing.K8.Small.E32.Bad32_2
import BookCrossing.K8.Small.E32.Bad32_3
import BookCrossing.K8.Small.E32.Bad32_4
import BookCrossing.K8.Small.E32.Bad32_5
/-! Lower bounds for lists of 32 types whose page functions belong to the set. -/
namespace BookCrossing.K8.Small.E32
open BookCrossing BookCrossing.Check BookCrossing.Cyclic
set_option Elab.async false

theorem dg0 : ∀ o, o < 31 → DC.Dg E (0 + o)
  | 0, _ => ⟨_, _, (.head _), d0⟩
  | 1, _ => ⟨_, _, (.tail _ (.head _)), d0⟩
  | 2, _ => ⟨_, _, (.tail _ (.tail _ (.head _))), d0⟩
  | 3, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.head _)))), d0⟩
  | 4, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))), d0⟩
  | 5, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))), d0⟩
  | 6, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))), d0⟩
  | 7, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))), d0⟩
  | 8, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))), d0⟩
  | 9, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))), d0⟩
  | 10, _ => ⟨_, _, (.head _), d1⟩
  | 11, _ => ⟨_, _, (.tail _ (.head _)), d1⟩
  | 12, _ => ⟨_, _, (.tail _ (.tail _ (.head _))), d1⟩
  | 13, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.head _)))), d1⟩
  | 14, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))), d1⟩
  | 15, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))), d1⟩
  | 16, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))), d1⟩
  | 17, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))), d1⟩
  | 18, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))), d1⟩
  | 19, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))), d1⟩
  | 20, _ => ⟨_, _, (.head _), d2⟩
  | 21, _ => ⟨_, _, (.tail _ (.head _)), d2⟩
  | 22, _ => ⟨_, _, (.tail _ (.tail _ (.head _))), d2⟩
  | 23, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.head _)))), d2⟩
  | 24, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))), d2⟩
  | 25, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))), d2⟩
  | 26, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))), d2⟩
  | 27, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))), d2⟩
  | 28, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))), d2⟩
  | 29, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))), d2⟩
  | 30, _ => ⟨_, _, (.head _), d3⟩
  | _ + 31, h => absurd h (by omega)
theorem dg1 : ∀ o, o < 31 → DC.Dg E (31 + o)
  | 0, _ => ⟨_, _, (.tail _ (.head _)), d3⟩
  | 1, _ => ⟨_, _, (.tail _ (.tail _ (.head _))), d3⟩
  | 2, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.head _)))), d3⟩
  | 3, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))), d3⟩
  | 4, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))), d3⟩
  | 5, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))), d3⟩
  | 6, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))), d3⟩
  | 7, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))), d3⟩
  | 8, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))), d3⟩
  | 9, _ => ⟨_, _, (.head _), d4⟩
  | 10, _ => ⟨_, _, (.tail _ (.head _)), d4⟩
  | 11, _ => ⟨_, _, (.head _), d21⟩
  | 12, _ => ⟨_, _, (.tail _ (.tail _ (.head _))), d4⟩
  | 13, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.head _)))), d4⟩
  | 14, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))), d4⟩
  | 15, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))), d4⟩
  | 16, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))), d4⟩
  | 17, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))), d4⟩
  | 18, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))), d4⟩
  | 19, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))), d4⟩
  | 20, _ => ⟨_, _, (.head _), d5⟩
  | 21, _ => ⟨_, _, (.tail _ (.head _)), d5⟩
  | 22, _ => ⟨_, _, (.tail _ (.tail _ (.head _))), d5⟩
  | 23, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.head _)))), d5⟩
  | 24, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))), d5⟩
  | 25, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))), d5⟩
  | 26, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))), d5⟩
  | 27, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))), d5⟩
  | 28, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))), d5⟩
  | 29, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))), d5⟩
  | 30, _ => ⟨_, _, (.head _), d6⟩
  | _ + 31, h => absurd h (by omega)
theorem dg2 : ∀ o, o < 31 → DC.Dg E (62 + o)
  | 0, _ => ⟨_, _, (.tail _ (.head _)), d6⟩
  | 1, _ => ⟨_, _, (.tail _ (.tail _ (.head _))), d6⟩
  | 2, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.head _)))), d6⟩
  | 3, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))), d6⟩
  | 4, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))), d6⟩
  | 5, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))), d6⟩
  | 6, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))), d6⟩
  | 7, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))), d6⟩
  | 8, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))), d6⟩
  | 9, _ => ⟨_, _, (.head _), d7⟩
  | 10, _ => ⟨_, _, (.tail _ (.head _)), d7⟩
  | 11, _ => ⟨_, _, (.tail _ (.tail _ (.head _))), d7⟩
  | 12, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.head _)))), d7⟩
  | 13, _ => ⟨_, _, (.tail _ (.head _)), d21⟩
  | 14, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))), d7⟩
  | 15, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))), d7⟩
  | 16, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))), d7⟩
  | 17, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))), d7⟩
  | 18, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))), d7⟩
  | 19, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))), d7⟩
  | 20, _ => ⟨_, _, (.head _), d8⟩
  | 21, _ => ⟨_, _, (.tail _ (.head _)), d8⟩
  | 22, _ => ⟨_, _, (.tail _ (.tail _ (.head _))), d8⟩
  | 23, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.head _)))), d8⟩
  | 24, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))), d8⟩
  | 25, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))), d8⟩
  | 26, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))), d8⟩
  | 27, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))), d8⟩
  | 28, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))), d8⟩
  | 29, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))), d8⟩
  | 30, _ => ⟨_, _, (.tail _ (.tail _ (.head _))), d21⟩
  | _ + 31, h => absurd h (by omega)
theorem dg3 : ∀ o, o < 31 → DC.Dg E (93 + o)
  | 0, _ => ⟨_, _, (.head _), d9⟩
  | 1, _ => ⟨_, _, (.tail _ (.head _)), d9⟩
  | 2, _ => ⟨_, _, (.tail _ (.tail _ (.head _))), d9⟩
  | 3, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.head _)))), d9⟩
  | 4, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))), d9⟩
  | 5, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))), d9⟩
  | 6, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))), d9⟩
  | 7, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))), d9⟩
  | 8, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))), d9⟩
  | 9, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))), d9⟩
  | 10, _ => ⟨_, _, (.head _), d10⟩
  | 11, _ => ⟨_, _, (.tail _ (.head _)), d10⟩
  | 12, _ => ⟨_, _, (.tail _ (.tail _ (.head _))), d10⟩
  | 13, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.head _)))), d10⟩
  | 14, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))), d10⟩
  | 15, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))), d10⟩
  | 16, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))), d10⟩
  | 17, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))), d10⟩
  | 18, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))), d10⟩
  | 19, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))), d10⟩
  | 20, _ => ⟨_, _, (.head _), d11⟩
  | 21, _ => ⟨_, _, (.tail _ (.head _)), d11⟩
  | 22, _ => ⟨_, _, (.tail _ (.tail _ (.head _))), d11⟩
  | 23, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.head _)))), d11⟩
  | 24, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))), d11⟩
  | 25, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))), d11⟩
  | 26, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))), d11⟩
  | 27, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))), d11⟩
  | 28, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))), d11⟩
  | 29, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))), d11⟩
  | 30, _ => ⟨_, _, (.head _), d12⟩
  | _ + 31, h => absurd h (by omega)
theorem dg4 : ∀ o, o < 31 → DC.Dg E (124 + o)
  | 0, _ => ⟨_, _, (.tail _ (.head _)), d12⟩
  | 1, _ => ⟨_, _, (.tail _ (.tail _ (.head _))), d12⟩
  | 2, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.head _)))), d12⟩
  | 3, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))), d12⟩
  | 4, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))), d12⟩
  | 5, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))), d12⟩
  | 6, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))), d12⟩
  | 7, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))), d12⟩
  | 8, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))), d12⟩
  | 9, _ => ⟨_, _, (.head _), d13⟩
  | 10, _ => ⟨_, _, (.tail _ (.head _)), d13⟩
  | 11, _ => ⟨_, _, (.tail _ (.tail _ (.head _))), d13⟩
  | 12, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.head _)))), d13⟩
  | 13, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))), d13⟩
  | 14, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))), d13⟩
  | 15, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))), d13⟩
  | 16, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))), d13⟩
  | 17, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))), d13⟩
  | 18, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))), d13⟩
  | 19, _ => ⟨_, _, (.head _), d14⟩
  | 20, _ => ⟨_, _, (.tail _ (.head _)), d14⟩
  | 21, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.head _)))), d21⟩
  | 22, _ => ⟨_, _, (.tail _ (.tail _ (.head _))), d14⟩
  | 23, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.head _)))), d14⟩
  | 24, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))), d14⟩
  | 25, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))), d14⟩
  | 26, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))), d14⟩
  | 27, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))), d14⟩
  | 28, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))), d14⟩
  | 29, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))), d14⟩
  | 30, _ => ⟨_, _, (.head _), d15⟩
  | _ + 31, h => absurd h (by omega)
theorem dg5 : ∀ o, o < 31 → DC.Dg E (155 + o)
  | 0, _ => ⟨_, _, (.tail _ (.head _)), d15⟩
  | 1, _ => ⟨_, _, (.tail _ (.tail _ (.head _))), d15⟩
  | 2, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.head _)))), d15⟩
  | 3, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))), d15⟩
  | 4, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))), d15⟩
  | 5, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))), d15⟩
  | 6, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))), d15⟩
  | 7, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))), d15⟩
  | 8, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))), d15⟩
  | 9, _ => ⟨_, _, (.head _), d16⟩
  | 10, _ => ⟨_, _, (.tail _ (.head _)), d16⟩
  | 11, _ => ⟨_, _, (.tail _ (.tail _ (.head _))), d16⟩
  | 12, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.head _)))), d16⟩
  | 13, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))), d16⟩
  | 14, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))), d16⟩
  | 15, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))), d16⟩
  | 16, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))), d16⟩
  | 17, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))), d16⟩
  | 18, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))), d16⟩
  | 19, _ => ⟨_, _, (.head _), d17⟩
  | 20, _ => ⟨_, _, (.tail _ (.head _)), d17⟩
  | 21, _ => ⟨_, _, (.tail _ (.tail _ (.head _))), d17⟩
  | 22, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.head _)))), d17⟩
  | 23, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))), d21⟩
  | 24, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))), d17⟩
  | 25, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))), d17⟩
  | 26, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))), d17⟩
  | 27, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))), d17⟩
  | 28, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))), d17⟩
  | 29, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))), d17⟩
  | 30, _ => ⟨_, _, (.head _), d18⟩
  | _ + 31, h => absurd h (by omega)
theorem dg6 : ∀ o, o < 31 → DC.Dg E (186 + o)
  | 0, _ => ⟨_, _, (.tail _ (.head _)), d18⟩
  | 1, _ => ⟨_, _, (.tail _ (.tail _ (.head _))), d18⟩
  | 2, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.head _)))), d18⟩
  | 3, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))), d18⟩
  | 4, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))), d18⟩
  | 5, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))), d18⟩
  | 6, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))), d18⟩
  | 7, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))), d18⟩
  | 8, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))), d18⟩
  | 9, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))), d21⟩
  | 10, _ => ⟨_, _, (.head _), d19⟩
  | 11, _ => ⟨_, _, (.tail _ (.head _)), d19⟩
  | 12, _ => ⟨_, _, (.tail _ (.tail _ (.head _))), d19⟩
  | 13, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.head _)))), d19⟩
  | 14, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))), d19⟩
  | 15, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))), d19⟩
  | 16, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))), d19⟩
  | 17, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))), d19⟩
  | 18, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))), d19⟩
  | 19, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))), d19⟩
  | 20, _ => ⟨_, _, (.head _), d20⟩
  | 21, _ => ⟨_, _, (.tail _ (.head _)), d20⟩
  | 22, _ => ⟨_, _, (.tail _ (.tail _ (.head _))), d20⟩
  | 23, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.head _)))), d20⟩
  | 24, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))), d20⟩
  | 25, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))), d20⟩
  | 26, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))), d20⟩
  | 27, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))), d20⟩
  | 28, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))), d20⟩
  | 29, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))), d20⟩
  | 30, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))), d21⟩
  | _ + 31, h => absurd h (by omega)
theorem diag (o : Nat) (h : o < E.Q) : DC.Dg E o := by
  have h : o < 217 := h
  by_cases h0 : o < 31
  · have := dg0 (o - 0) (by omega); rwa [show 0 + (o - 0) = o by omega] at this
  by_cases h1 : o < 62
  · have := dg1 (o - 31) (by omega); rwa [show 31 + (o - 31) = o by omega] at this
  by_cases h2 : o < 93
  · have := dg2 (o - 62) (by omega); rwa [show 62 + (o - 62) = o by omega] at this
  by_cases h3 : o < 124
  · have := dg3 (o - 93) (by omega); rwa [show 93 + (o - 93) = o by omega] at this
  by_cases h4 : o < 155
  · have := dg4 (o - 124) (by omega); rwa [show 124 + (o - 124) = o by omega] at this
  by_cases h5 : o < 186
  · have := dg5 (o - 155) (by omega); rwa [show 155 + (o - 155) = o by omega] at this
  by_cases h6 : o < 217
  · have := dg6 (o - 186) (by omega); rwa [show 186 + (o - 186) = o by omega] at this
  omega
theorem bad32_0 : ∀ o, o < 31 → E.Bad 32 1082 (62, 1, 501064904) (0 + o)
  | 0, _ => b32_0
  | 1, _ => b32_1
  | 2, _ => b32_2
  | 3, _ => b32_3
  | 4, _ => b32_4
  | 5, _ => b32_5
  | 6, _ => b32_6
  | 7, _ => b32_7
  | 8, _ => b32_8
  | 9, _ => b32_9
  | 10, _ => b32_10
  | 11, _ => b32_11
  | 12, _ => b32_12
  | 13, _ => b32_13
  | 14, _ => b32_14
  | 15, _ => b32_15
  | 16, _ => b32_16
  | 17, _ => b32_17
  | 18, _ => b32_18
  | 19, _ => b32_19
  | 20, _ => b32_20
  | 21, _ => b32_21
  | 22, _ => b32_22
  | 23, _ => b32_23
  | 24, _ => b32_24
  | 25, _ => b32_25
  | 26, _ => b32_26
  | 27, _ => b32_27
  | 28, _ => b32_28
  | 29, _ => b32_29
  | 30, _ => b32_30
  | _ + 31, h => absurd h (by omega)
theorem bad32_1 : ∀ o, o < 31 → E.Bad 32 1082 (62, 1, 501064904) (31 + o)
  | 0, _ => b32_31
  | 1, _ => b32_32
  | 2, _ => b32_33
  | 3, _ => b32_34
  | 4, _ => b32_35
  | 5, _ => b32_36
  | 6, _ => b32_37
  | 7, _ => b32_38
  | 8, _ => b32_39
  | 9, _ => b32_40
  | 10, _ => b32_41
  | 11, _ => DC.bad_dead geo8 facts cap optIn d21 (.head _) (.head _) (by decide +kernel) (by decide +kernel)
  | 12, _ => b32_43
  | 13, _ => b32_44
  | 14, _ => b32_45
  | 15, _ => b32_46
  | 16, _ => b32_47
  | 17, _ => b32_48
  | 18, _ => b32_49
  | 19, _ => b32_50
  | 20, _ => b32_51
  | 21, _ => b32_52
  | 22, _ => b32_53
  | 23, _ => b32_54
  | 24, _ => b32_55
  | 25, _ => b32_56
  | 26, _ => b32_57
  | 27, _ => b32_58
  | 28, _ => b32_59
  | 29, _ => b32_60
  | 30, _ => b32_61
  | _ + 31, h => absurd h (by omega)
theorem bad32_2 : ∀ o, o < 31 → E.Bad 32 1082 (62, 1, 501064904) (62 + o)
  | 0, _ => b32_62
  | 1, _ => b32_63
  | 2, _ => b32_64
  | 3, _ => b32_65
  | 4, _ => b32_66
  | 5, _ => b32_67
  | 6, _ => b32_68
  | 7, _ => b32_69
  | 8, _ => b32_70
  | 9, _ => b32_71
  | 10, _ => b32_72
  | 11, _ => b32_73
  | 12, _ => b32_74
  | 13, _ => DC.bad_dead geo8 facts cap optIn d21 (.tail _ (.head _)) (.head _) (by decide +kernel) (by decide +kernel)
  | 14, _ => b32_76
  | 15, _ => b32_77
  | 16, _ => b32_78
  | 17, _ => b32_79
  | 18, _ => b32_80
  | 19, _ => b32_81
  | 20, _ => b32_82
  | 21, _ => b32_83
  | 22, _ => b32_84
  | 23, _ => b32_85
  | 24, _ => b32_86
  | 25, _ => b32_87
  | 26, _ => b32_88
  | 27, _ => b32_89
  | 28, _ => b32_90
  | 29, _ => b32_91
  | 30, _ => DC.bad_dead geo8 facts cap optIn d21 (.tail _ (.tail _ (.head _))) (.head _) (by decide +kernel) (by decide +kernel)
  | _ + 31, h => absurd h (by omega)
theorem bad32_3 : ∀ o, o < 31 → E.Bad 32 1082 (62, 1, 501064904) (93 + o)
  | 0, _ => b32_93
  | 1, _ => b32_94
  | 2, _ => b32_95
  | 3, _ => b32_96
  | 4, _ => b32_97
  | 5, _ => b32_98
  | 6, _ => b32_99
  | 7, _ => b32_100
  | 8, _ => b32_101
  | 9, _ => b32_102
  | 10, _ => b32_103
  | 11, _ => b32_104
  | 12, _ => b32_105
  | 13, _ => b32_106
  | 14, _ => b32_107
  | 15, _ => b32_108
  | 16, _ => b32_109
  | 17, _ => b32_110
  | 18, _ => b32_111
  | 19, _ => b32_112
  | 20, _ => b32_113
  | 21, _ => b32_114
  | 22, _ => b32_115
  | 23, _ => b32_116
  | 24, _ => b32_117
  | 25, _ => b32_118
  | 26, _ => b32_119
  | 27, _ => b32_120
  | 28, _ => b32_121
  | 29, _ => b32_122
  | 30, _ => b32_123
  | _ + 31, h => absurd h (by omega)
theorem bad32_4 : ∀ o, o < 31 → E.Bad 32 1082 (62, 1, 501064904) (124 + o)
  | 0, _ => b32_124
  | 1, _ => b32_125
  | 2, _ => b32_126
  | 3, _ => b32_127
  | 4, _ => b32_128
  | 5, _ => b32_129
  | 6, _ => b32_130
  | 7, _ => b32_131
  | 8, _ => b32_132
  | 9, _ => b32_133
  | 10, _ => b32_134
  | 11, _ => b32_135
  | 12, _ => b32_136
  | 13, _ => b32_137
  | 14, _ => b32_138
  | 15, _ => b32_139
  | 16, _ => b32_140
  | 17, _ => b32_141
  | 18, _ => b32_142
  | 19, _ => b32_143
  | 20, _ => b32_144
  | 21, _ => DC.bad_dead geo8 facts cap optIn d21 (.tail _ (.tail _ (.tail _ (.head _)))) (.head _) (by decide +kernel) (by decide +kernel)
  | 22, _ => b32_146
  | 23, _ => b32_147
  | 24, _ => b32_148
  | 25, _ => b32_149
  | 26, _ => b32_150
  | 27, _ => b32_151
  | 28, _ => b32_152
  | 29, _ => b32_153
  | 30, _ => b32_154
  | _ + 31, h => absurd h (by omega)
theorem bad32_5 : ∀ o, o < 31 → E.Bad 32 1082 (62, 1, 501064904) (155 + o)
  | 0, _ => b32_155
  | 1, _ => b32_156
  | 2, _ => b32_157
  | 3, _ => b32_158
  | 4, _ => b32_159
  | 5, _ => b32_160
  | 6, _ => b32_161
  | 7, _ => b32_162
  | 8, _ => b32_163
  | 9, _ => b32_164
  | 10, _ => b32_165
  | 11, _ => b32_166
  | 12, _ => b32_167
  | 13, _ => b32_168
  | 14, _ => b32_169
  | 15, _ => b32_170
  | 16, _ => b32_171
  | 17, _ => b32_172
  | 18, _ => b32_173
  | 19, _ => b32_174
  | 20, _ => b32_175
  | 21, _ => b32_176
  | 22, _ => b32_177
  | 23, _ => DC.bad_dead geo8 facts cap optIn d21 (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.head _) (by decide +kernel) (by decide +kernel)
  | 24, _ => b32_179
  | 25, _ => b32_180
  | 26, _ => b32_181
  | 27, _ => b32_182
  | 28, _ => b32_183
  | 29, _ => b32_184
  | 30, _ => b32_185
  | _ + 31, h => absurd h (by omega)
theorem bad32_6 : ∀ o, o < 31 → E.Bad 32 1082 (62, 1, 501064904) (186 + o)
  | 0, _ => b32_186
  | 1, _ => b32_187
  | 2, _ => b32_188
  | 3, _ => b32_189
  | 4, _ => b32_190
  | 5, _ => b32_191
  | 6, _ => b32_192
  | 7, _ => b32_193
  | 8, _ => b32_194
  | 9, _ => DC.bad_dead geo8 facts cap optIn d21 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.head _) (by decide +kernel) (by decide +kernel)
  | 10, _ => b32_196
  | 11, _ => b32_197
  | 12, _ => b32_198
  | 13, _ => b32_199
  | 14, _ => b32_200
  | 15, _ => b32_201
  | 16, _ => b32_202
  | 17, _ => b32_203
  | 18, _ => b32_204
  | 19, _ => b32_205
  | 20, _ => b32_206
  | 21, _ => b32_207
  | 22, _ => b32_208
  | 23, _ => b32_209
  | 24, _ => b32_210
  | 25, _ => b32_211
  | 26, _ => b32_212
  | 27, _ => b32_213
  | 28, _ => b32_214
  | 29, _ => b32_215
  | 30, _ => DC.bad_dead geo8 facts cap optIn d21 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.head _) (by decide +kernel) (by decide +kernel)
  | _ + 31, h => absurd h (by omega)
theorem bad32 (o : Nat) (h : o < E.Q) : E.Bad 32 1082 (62, 1, 501064904) o := by
  have h : o < 217 := h
  by_cases h0 : o < 31
  · have := bad32_0 (o - 0) (by omega); rwa [show 0 + (o - 0) = o by omega] at this
  by_cases h1 : o < 62
  · have := bad32_1 (o - 31) (by omega); rwa [show 31 + (o - 31) = o by omega] at this
  by_cases h2 : o < 93
  · have := bad32_2 (o - 62) (by omega); rwa [show 62 + (o - 62) = o by omega] at this
  by_cases h3 : o < 124
  · have := bad32_3 (o - 93) (by omega); rwa [show 93 + (o - 93) = o by omega] at this
  by_cases h4 : o < 155
  · have := bad32_4 (o - 124) (by omega); rwa [show 124 + (o - 124) = o by omega] at this
  by_cases h5 : o < 186
  · have := bad32_5 (o - 155) (by omega); rwa [show 155 + (o - 155) = o by omega] at this
  by_cases h6 : o < 217
  · have := bad32_6 (o - 186) (by omega); rwa [show 186 + (o - 186) = o by omega] at this
  omega
/-- lists of 32 types -/
theorem low32 (T : List (Ty 8)) (hT : MissL opt T) (hD : ∀ y, y ∈ T → E.In (code 8 (rel y))) (hl : T.length = 32) : 1082 < pairs (fun x y => (Ty.co x y : Int)) T :=
  DC.stage geo8 facts cap clu cov diag (n := 32) (s0 := (62, 1, 501064904)) (by decide +kernel) (by decide) bad32 T hT hD hl
end BookCrossing.K8.Small.E32
