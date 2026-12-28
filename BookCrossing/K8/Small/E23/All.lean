import BookCrossing.K8.Small.E23.Dead0
import BookCrossing.K8.Small.E23.Dead1
import BookCrossing.K8.Small.E23.Dead2
import BookCrossing.K8.Small.E23.Dead3
import BookCrossing.K8.Small.E23.Dead4
import BookCrossing.K8.Small.E23.Dead5
import BookCrossing.K8.Small.E23.L23_0
import BookCrossing.K8.Small.E23.L23_1
import BookCrossing.K8.Small.E23.L23_2
import BookCrossing.K8.Small.E23.L23_3
import BookCrossing.K8.Small.E23.L23_4
import BookCrossing.K8.Small.E23.L23_5
import BookCrossing.K8.Small.E23.L23_6
import BookCrossing.K8.Small.E23.L23_7
import BookCrossing.K8.Small.E23.L23_8
import BookCrossing.K8.Small.E23.L23_9
import BookCrossing.K8.Small.E23.L23_10
import BookCrossing.K8.Small.E23.L23_11
import BookCrossing.K8.Small.E23.L23_12
import BookCrossing.K8.Small.E23.L23_13
import BookCrossing.K8.Small.E23.L23_14
import BookCrossing.K8.Small.E23.L23_15
import BookCrossing.K8.Small.E23.L23_16
import BookCrossing.K8.Small.E23.L23_17
import BookCrossing.K8.Small.E23.L23_18
import BookCrossing.K8.Small.E23.L23_19
import BookCrossing.K8.Small.E23.L23_20
import BookCrossing.K8.Small.E23.L23_21
import BookCrossing.K8.Small.E23.L23_22
import BookCrossing.K8.Small.E23.L23_23
import BookCrossing.K8.Small.E23.L23_24
import BookCrossing.K8.Small.E23.L23_25
import BookCrossing.K8.Small.E23.L23_26
import BookCrossing.K8.Small.E23.L23_27
import BookCrossing.K8.Small.E23.L23_28
import BookCrossing.K8.Small.E23.L23_29
import BookCrossing.K8.Small.E23.L23_30
import BookCrossing.K8.Small.E23.L23_31
import BookCrossing.K8.Small.E23.L23_32
import BookCrossing.K8.Small.E23.L23_33
import BookCrossing.K8.Small.E23.L23_34
import BookCrossing.K8.Small.E23.L23_35
import BookCrossing.K8.Small.E23.L23_36
import BookCrossing.K8.Small.E23.L23_37
import BookCrossing.K8.Small.E23.L23_38
import BookCrossing.K8.Small.E23.L23_39
import BookCrossing.K8.Small.E23.L23_40
import BookCrossing.K8.Small.E23.L23_41
import BookCrossing.K8.Small.E23.L23_42
import BookCrossing.K8.Small.E23.L23_43
import BookCrossing.K8.Small.E23.L23_44
import BookCrossing.K8.Small.E23.L23_45
import BookCrossing.K8.Small.E23.L23_46
import BookCrossing.K8.Small.E23.L23_47
import BookCrossing.K8.Small.E23.L23_48
import BookCrossing.K8.Small.E23.L23_49
import BookCrossing.K8.Small.E23.L23_50
import BookCrossing.K8.Small.E23.L23_51
import BookCrossing.K8.Small.E23.L23_52
import BookCrossing.K8.Small.E23.L23_53
import BookCrossing.K8.Small.E23.L23_54
import BookCrossing.K8.Small.E23.L23_55
import BookCrossing.K8.Small.E23.Live23_0
import BookCrossing.K8.Small.E23.Live23_1
import BookCrossing.K8.Small.E23.Live23_2
import BookCrossing.K8.Small.E23.Live23_3
import BookCrossing.K8.Small.E23.Live23_4
import BookCrossing.K8.Small.E23.Live23_5
import BookCrossing.K8.Small.E23.Live23_6
import BookCrossing.K8.Small.E23.Live23_7
import BookCrossing.K8.Small.E23.Live23_8
import BookCrossing.K8.Small.E23.Live23_9
import BookCrossing.K8.Small.E23.Live23_10
import BookCrossing.K8.Small.E23.Live23_11
import BookCrossing.K8.Small.E23.Live23_12
import BookCrossing.K8.Small.E23.Live23_13
import BookCrossing.K8.Small.E23.Live23_14
import BookCrossing.K8.Small.E23.Live23_15
import BookCrossing.K8.Small.E23.Live23_16
import BookCrossing.K8.Small.E23.Live23_17
import BookCrossing.K8.Small.E23.Bad23_0
import BookCrossing.K8.Small.E23.Bad23_1
import BookCrossing.K8.Small.E23.Bad23_2
import BookCrossing.K8.Small.E23.Bad23_3
import BookCrossing.K8.Small.E23.Bad23_4
/-! Lower bounds for lists of 23 types whose page functions belong to the set. -/
namespace BookCrossing.K8.Small.E23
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
  | 12, _ => ⟨_, _, (.head _), d20⟩
  | 13, _ => ⟨_, _, (.tail _ (.tail _ (.head _))), d1⟩
  | 14, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.head _)))), d1⟩
  | 15, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))), d1⟩
  | 16, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))), d1⟩
  | 17, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))), d1⟩
  | 18, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))), d1⟩
  | 19, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))), d1⟩
  | 20, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))), d1⟩
  | 21, _ => ⟨_, _, (.head _), d2⟩
  | 22, _ => ⟨_, _, (.tail _ (.head _)), d2⟩
  | 23, _ => ⟨_, _, (.tail _ (.tail _ (.head _))), d2⟩
  | 24, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.head _)))), d2⟩
  | 25, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))), d2⟩
  | 26, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))), d2⟩
  | 27, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))), d2⟩
  | 28, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))), d2⟩
  | 29, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))), d2⟩
  | 30, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))), d2⟩
  | _ + 31, h => absurd h (by omega)
theorem dg1 : ∀ o, o < 31 → DC.Dg E (31 + o)
  | 0, _ => ⟨_, _, (.head _), d3⟩
  | 1, _ => ⟨_, _, (.tail _ (.head _)), d3⟩
  | 2, _ => ⟨_, _, (.tail _ (.tail _ (.head _))), d3⟩
  | 3, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.head _)))), d3⟩
  | 4, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))), d3⟩
  | 5, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))), d3⟩
  | 6, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))), d3⟩
  | 7, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))), d3⟩
  | 8, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))), d3⟩
  | 9, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))), d3⟩
  | 10, _ => ⟨_, _, (.tail _ (.head _)), d20⟩
  | 11, _ => ⟨_, _, (.tail _ (.tail _ (.head _))), d20⟩
  | 12, _ => ⟨_, _, (.head _), d4⟩
  | 13, _ => ⟨_, _, (.tail _ (.head _)), d4⟩
  | 14, _ => ⟨_, _, (.tail _ (.tail _ (.head _))), d4⟩
  | 15, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.head _)))), d4⟩
  | 16, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))), d4⟩
  | 17, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))), d4⟩
  | 18, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))), d4⟩
  | 19, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))), d4⟩
  | 20, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))), d4⟩
  | 21, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))), d4⟩
  | 22, _ => ⟨_, _, (.head _), d5⟩
  | 23, _ => ⟨_, _, (.tail _ (.head _)), d5⟩
  | 24, _ => ⟨_, _, (.tail _ (.tail _ (.head _))), d5⟩
  | 25, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.head _)))), d5⟩
  | 26, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))), d5⟩
  | 27, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))), d5⟩
  | 28, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))), d5⟩
  | 29, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))), d5⟩
  | 30, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))), d5⟩
  | _ + 31, h => absurd h (by omega)
theorem dg2 : ∀ o, o < 31 → DC.Dg E (62 + o)
  | 0, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.head _)))), d20⟩
  | 1, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))), d5⟩
  | 2, _ => ⟨_, _, (.head _), d6⟩
  | 3, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))), d20⟩
  | 4, _ => ⟨_, _, (.tail _ (.head _)), d6⟩
  | 5, _ => ⟨_, _, (.tail _ (.tail _ (.head _))), d6⟩
  | 6, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.head _)))), d6⟩
  | 7, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))), d6⟩
  | 8, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))), d6⟩
  | 9, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))), d6⟩
  | 10, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))), d6⟩
  | 11, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))), d6⟩
  | 12, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))), d6⟩
  | 13, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))), d20⟩
  | 14, _ => ⟨_, _, (.head _), d7⟩
  | 15, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))), d20⟩
  | 16, _ => ⟨_, _, (.tail _ (.head _)), d7⟩
  | 17, _ => ⟨_, _, (.tail _ (.tail _ (.head _))), d7⟩
  | 18, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.head _)))), d7⟩
  | 19, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))), d7⟩
  | 20, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))), d7⟩
  | 21, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))), d7⟩
  | 22, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))), d7⟩
  | 23, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))), d7⟩
  | 24, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))), d7⟩
  | 25, _ => ⟨_, _, (.head _), d8⟩
  | 26, _ => ⟨_, _, (.tail _ (.head _)), d8⟩
  | 27, _ => ⟨_, _, (.tail _ (.tail _ (.head _))), d8⟩
  | 28, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.head _)))), d8⟩
  | 29, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))), d8⟩
  | 30, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))), d20⟩
  | _ + 31, h => absurd h (by omega)
theorem dg3 : ∀ o, o < 31 → DC.Dg E (93 + o)
  | 0, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))), d20⟩
  | 1, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))), d8⟩
  | 2, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))), d8⟩
  | 3, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))), d8⟩
  | 4, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))), d8⟩
  | 5, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))), d8⟩
  | 6, _ => ⟨_, _, (.head _), d9⟩
  | 7, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))), d20⟩
  | 8, _ => ⟨_, _, (.tail _ (.head _)), d9⟩
  | 9, _ => ⟨_, _, (.tail _ (.tail _ (.head _))), d9⟩
  | 10, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.head _)))), d9⟩
  | 11, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))), d9⟩
  | 12, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))), d9⟩
  | 13, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))), d9⟩
  | 14, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))), d9⟩
  | 15, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))), d9⟩
  | 16, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))), d9⟩
  | 17, _ => ⟨_, _, (.head _), d10⟩
  | 18, _ => ⟨_, _, (.tail _ (.head _)), d10⟩
  | 19, _ => ⟨_, _, (.tail _ (.tail _ (.head _))), d10⟩
  | 20, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.head _)))), d10⟩
  | 21, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))), d10⟩
  | 22, _ => ⟨_, _, (.head _), d21⟩
  | 23, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))), d10⟩
  | 24, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))), d10⟩
  | 25, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))), d10⟩
  | 26, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))), d10⟩
  | 27, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))), d10⟩
  | 28, _ => ⟨_, _, (.head _), d11⟩
  | 29, _ => ⟨_, _, (.tail _ (.head _)), d11⟩
  | 30, _ => ⟨_, _, (.tail _ (.tail _ (.head _))), d11⟩
  | _ + 31, h => absurd h (by omega)
theorem dg4 : ∀ o, o < 31 → DC.Dg E (124 + o)
  | 0, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.head _)))), d11⟩
  | 1, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))), d11⟩
  | 2, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))), d11⟩
  | 3, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))), d11⟩
  | 4, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))), d11⟩
  | 5, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))), d11⟩
  | 6, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))), d11⟩
  | 7, _ => ⟨_, _, (.head _), d12⟩
  | 8, _ => ⟨_, _, (.tail _ (.head _)), d12⟩
  | 9, _ => ⟨_, _, (.tail _ (.tail _ (.head _))), d12⟩
  | 10, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.head _)))), d12⟩
  | 11, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))), d12⟩
  | 12, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))), d12⟩
  | 13, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))), d12⟩
  | 14, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))), d12⟩
  | 15, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))), d12⟩
  | 16, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))), d12⟩
  | 17, _ => ⟨_, _, (.head _), d13⟩
  | 18, _ => ⟨_, _, (.tail _ (.head _)), d13⟩
  | 19, _ => ⟨_, _, (.tail _ (.tail _ (.head _))), d13⟩
  | 20, _ => ⟨_, _, (.tail _ (.head _)), d21⟩
  | 21, _ => ⟨_, _, (.tail _ (.tail _ (.head _))), d21⟩
  | 22, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.head _)))), d13⟩
  | 23, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))), d13⟩
  | 24, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))), d13⟩
  | 25, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))), d13⟩
  | 26, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))), d13⟩
  | 27, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))), d13⟩
  | 28, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))), d13⟩
  | 29, _ => ⟨_, _, (.head _), d14⟩
  | 30, _ => ⟨_, _, (.tail _ (.head _)), d14⟩
  | _ + 31, h => absurd h (by omega)
theorem dg5 : ∀ o, o < 31 → DC.Dg E (155 + o)
  | 0, _ => ⟨_, _, (.tail _ (.tail _ (.head _))), d14⟩
  | 1, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.head _)))), d14⟩
  | 2, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))), d14⟩
  | 3, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))), d14⟩
  | 4, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))), d14⟩
  | 5, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))), d14⟩
  | 6, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))), d14⟩
  | 7, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))), d14⟩
  | 8, _ => ⟨_, _, (.head _), d15⟩
  | 9, _ => ⟨_, _, (.tail _ (.head _)), d15⟩
  | 10, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.head _)))), d21⟩
  | 11, _ => ⟨_, _, (.tail _ (.tail _ (.head _))), d15⟩
  | 12, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.head _)))), d15⟩
  | 13, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))), d21⟩
  | 14, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))), d15⟩
  | 15, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))), d15⟩
  | 16, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))), d15⟩
  | 17, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))), d15⟩
  | 18, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))), d15⟩
  | 19, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))), d15⟩
  | 20, _ => ⟨_, _, (.head _), d16⟩
  | 21, _ => ⟨_, _, (.tail _ (.head _)), d16⟩
  | 22, _ => ⟨_, _, (.tail _ (.tail _ (.head _))), d16⟩
  | 23, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))), d21⟩
  | 24, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.head _)))), d16⟩
  | 25, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))), d21⟩
  | 26, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))), d16⟩
  | 27, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))), d16⟩
  | 28, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))), d16⟩
  | 29, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))), d16⟩
  | 30, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))), d16⟩
  | _ + 31, h => absurd h (by omega)
theorem dg6 : ∀ o, o < 31 → DC.Dg E (186 + o)
  | 0, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))), d16⟩
  | 1, _ => ⟨_, _, (.head _), d17⟩
  | 2, _ => ⟨_, _, (.tail _ (.head _)), d17⟩
  | 3, _ => ⟨_, _, (.tail _ (.tail _ (.head _))), d17⟩
  | 4, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.head _)))), d17⟩
  | 5, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))), d17⟩
  | 6, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))), d17⟩
  | 7, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))), d17⟩
  | 8, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))), d17⟩
  | 9, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))), d21⟩
  | 10, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))), d21⟩
  | 11, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))), d17⟩
  | 12, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))), d17⟩
  | 13, _ => ⟨_, _, (.head _), d18⟩
  | 14, _ => ⟨_, _, (.tail _ (.head _)), d18⟩
  | 15, _ => ⟨_, _, (.tail _ (.tail _ (.head _))), d18⟩
  | 16, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.head _)))), d18⟩
  | 17, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))), d21⟩
  | 18, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))), d18⟩
  | 19, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))), d18⟩
  | 20, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))), d18⟩
  | 21, _ => ⟨_, _, (.head _), d22⟩
  | 22, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))), d18⟩
  | 23, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))), d18⟩
  | 24, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))), d18⟩
  | 25, _ => ⟨_, _, (.head _), d19⟩
  | 26, _ => ⟨_, _, (.tail _ (.head _)), d19⟩
  | 27, _ => ⟨_, _, (.tail _ (.tail _ (.head _))), d19⟩
  | 28, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.head _)))), d19⟩
  | 29, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))), d19⟩
  | 30, _ => ⟨_, _, (.tail _ (.head _)), d22⟩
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
theorem bad23_0 : ∀ o, o < 31 → E.Bad 23 534 (44, 1, 492715742) (0 + o)
  | 0, _ => b23_0
  | 1, _ => b23_1
  | 2, _ => b23_2
  | 3, _ => b23_3
  | 4, _ => b23_4
  | 5, _ => b23_5
  | 6, _ => b23_6
  | 7, _ => b23_7
  | 8, _ => b23_8
  | 9, _ => b23_9
  | 10, _ => b23_10
  | 11, _ => b23_11
  | 12, _ => DC.bad_dead geo8 facts cap optIn d20 (.head _) (.head _) (by decide +kernel) (by decide +kernel)
  | 13, _ => b23_13
  | 14, _ => b23_14
  | 15, _ => b23_15
  | 16, _ => b23_16
  | 17, _ => b23_17
  | 18, _ => b23_18
  | 19, _ => b23_19
  | 20, _ => b23_20
  | 21, _ => b23_21
  | 22, _ => b23_22
  | 23, _ => b23_23
  | 24, _ => b23_24
  | 25, _ => b23_25
  | 26, _ => b23_26
  | 27, _ => b23_27
  | 28, _ => b23_28
  | 29, _ => b23_29
  | 30, _ => b23_30
  | _ + 31, h => absurd h (by omega)
theorem bad23_1 : ∀ o, o < 31 → E.Bad 23 534 (44, 1, 492715742) (31 + o)
  | 0, _ => b23_31
  | 1, _ => b23_32
  | 2, _ => b23_33
  | 3, _ => b23_34
  | 4, _ => b23_35
  | 5, _ => b23_36
  | 6, _ => b23_37
  | 7, _ => b23_38
  | 8, _ => b23_39
  | 9, _ => b23_40
  | 10, _ => DC.bad_dead geo8 facts cap optIn d20 (.tail _ (.head _)) (.head _) (by decide +kernel) (by decide +kernel)
  | 11, _ => DC.bad_dead geo8 facts cap optIn d20 (.tail _ (.tail _ (.head _))) (.head _) (by decide +kernel) (by decide +kernel)
  | 12, _ => b23_43
  | 13, _ => b23_44
  | 14, _ => b23_45
  | 15, _ => b23_46
  | 16, _ => b23_47
  | 17, _ => b23_48
  | 18, _ => b23_49
  | 19, _ => b23_50
  | 20, _ => b23_51
  | 21, _ => b23_52
  | 22, _ => b23_53
  | 23, _ => b23_54
  | 24, _ => b23_55
  | 25, _ => b23_56
  | 26, _ => b23_57
  | 27, _ => b23_58
  | 28, _ => b23_59
  | 29, _ => b23_60
  | 30, _ => b23_61
  | _ + 31, h => absurd h (by omega)
theorem bad23_2 : ∀ o, o < 31 → E.Bad 23 534 (44, 1, 492715742) (62 + o)
  | 0, _ => DC.bad_dead geo8 facts cap optIn d20 (.tail _ (.tail _ (.tail _ (.head _)))) (.head _) (by decide +kernel) (by decide +kernel)
  | 1, _ => b23_63
  | 2, _ => b23_64
  | 3, _ => DC.bad_dead geo8 facts cap optIn d20 (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.head _) (by decide +kernel) (by decide +kernel)
  | 4, _ => b23_66
  | 5, _ => b23_67
  | 6, _ => b23_68
  | 7, _ => b23_69
  | 8, _ => b23_70
  | 9, _ => b23_71
  | 10, _ => b23_72
  | 11, _ => b23_73
  | 12, _ => b23_74
  | 13, _ => DC.bad_dead geo8 facts cap optIn d20 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.head _) (by decide +kernel) (by decide +kernel)
  | 14, _ => b23_76
  | 15, _ => DC.bad_dead geo8 facts cap optIn d20 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.head _) (by decide +kernel) (by decide +kernel)
  | 16, _ => b23_78
  | 17, _ => b23_79
  | 18, _ => b23_80
  | 19, _ => b23_81
  | 20, _ => b23_82
  | 21, _ => b23_83
  | 22, _ => b23_84
  | 23, _ => b23_85
  | 24, _ => b23_86
  | 25, _ => b23_87
  | 26, _ => b23_88
  | 27, _ => b23_89
  | 28, _ => b23_90
  | 29, _ => b23_91
  | 30, _ => DC.bad_dead geo8 facts cap optIn d20 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.head _) (by decide +kernel) (by decide +kernel)
  | _ + 31, h => absurd h (by omega)
theorem bad23_3 : ∀ o, o < 31 → E.Bad 23 534 (44, 1, 492715742) (93 + o)
  | 0, _ => DC.bad_dead geo8 facts cap optIn d20 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.head _) (by decide +kernel) (by decide +kernel)
  | 1, _ => b23_94
  | 2, _ => b23_95
  | 3, _ => b23_96
  | 4, _ => b23_97
  | 5, _ => b23_98
  | 6, _ => b23_99
  | 7, _ => DC.bad_dead geo8 facts cap optIn d20 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.head _) (by decide +kernel) (by decide +kernel)
  | 8, _ => b23_101
  | 9, _ => b23_102
  | 10, _ => b23_103
  | 11, _ => b23_104
  | 12, _ => b23_105
  | 13, _ => b23_106
  | 14, _ => b23_107
  | 15, _ => b23_108
  | 16, _ => b23_109
  | 17, _ => b23_110
  | 18, _ => b23_111
  | 19, _ => b23_112
  | 20, _ => b23_113
  | 21, _ => b23_114
  | 22, _ => DC.bad_dead geo8 facts cap optIn d21 (.head _) (.head _) (by decide +kernel) (by decide +kernel)
  | 23, _ => b23_116
  | 24, _ => b23_117
  | 25, _ => b23_118
  | 26, _ => b23_119
  | 27, _ => b23_120
  | 28, _ => b23_121
  | 29, _ => b23_122
  | 30, _ => b23_123
  | _ + 31, h => absurd h (by omega)
theorem bad23_4 : ∀ o, o < 31 → E.Bad 23 534 (44, 1, 492715742) (124 + o)
  | 0, _ => b23_124
  | 1, _ => b23_125
  | 2, _ => b23_126
  | 3, _ => b23_127
  | 4, _ => b23_128
  | 5, _ => b23_129
  | 6, _ => b23_130
  | 7, _ => b23_131
  | 8, _ => b23_132
  | 9, _ => b23_133
  | 10, _ => b23_134
  | 11, _ => b23_135
  | 12, _ => b23_136
  | 13, _ => b23_137
  | 14, _ => b23_138
  | 15, _ => b23_139
  | 16, _ => b23_140
  | 17, _ => b23_141
  | 18, _ => b23_142
  | 19, _ => b23_143
  | 20, _ => DC.bad_dead geo8 facts cap optIn d21 (.tail _ (.head _)) (.head _) (by decide +kernel) (by decide +kernel)
  | 21, _ => DC.bad_dead geo8 facts cap optIn d21 (.tail _ (.tail _ (.head _))) (.head _) (by decide +kernel) (by decide +kernel)
  | 22, _ => b23_146
  | 23, _ => b23_147
  | 24, _ => b23_148
  | 25, _ => b23_149
  | 26, _ => b23_150
  | 27, _ => b23_151
  | 28, _ => b23_152
  | 29, _ => b23_153
  | 30, _ => b23_154
  | _ + 31, h => absurd h (by omega)
theorem bad23_5 : ∀ o, o < 31 → E.Bad 23 534 (44, 1, 492715742) (155 + o)
  | 0, _ => b23_155
  | 1, _ => b23_156
  | 2, _ => b23_157
  | 3, _ => b23_158
  | 4, _ => b23_159
  | 5, _ => b23_160
  | 6, _ => b23_161
  | 7, _ => b23_162
  | 8, _ => b23_163
  | 9, _ => b23_164
  | 10, _ => DC.bad_dead geo8 facts cap optIn d21 (.tail _ (.tail _ (.tail _ (.head _)))) (.head _) (by decide +kernel) (by decide +kernel)
  | 11, _ => b23_166
  | 12, _ => b23_167
  | 13, _ => DC.bad_dead geo8 facts cap optIn d21 (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.head _) (by decide +kernel) (by decide +kernel)
  | 14, _ => b23_169
  | 15, _ => b23_170
  | 16, _ => b23_171
  | 17, _ => b23_172
  | 18, _ => b23_173
  | 19, _ => b23_174
  | 20, _ => b23_175
  | 21, _ => b23_176
  | 22, _ => b23_177
  | 23, _ => DC.bad_dead geo8 facts cap optIn d21 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.head _) (by decide +kernel) (by decide +kernel)
  | 24, _ => b23_179
  | 25, _ => DC.bad_dead geo8 facts cap optIn d21 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.head _) (by decide +kernel) (by decide +kernel)
  | 26, _ => b23_181
  | 27, _ => b23_182
  | 28, _ => b23_183
  | 29, _ => b23_184
  | 30, _ => b23_185
  | _ + 31, h => absurd h (by omega)
theorem bad23_6 : ∀ o, o < 31 → E.Bad 23 534 (44, 1, 492715742) (186 + o)
  | 0, _ => b23_186
  | 1, _ => b23_187
  | 2, _ => b23_188
  | 3, _ => b23_189
  | 4, _ => b23_190
  | 5, _ => b23_191
  | 6, _ => b23_192
  | 7, _ => b23_193
  | 8, _ => b23_194
  | 9, _ => DC.bad_dead geo8 facts cap optIn d21 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.head _) (by decide +kernel) (by decide +kernel)
  | 10, _ => DC.bad_dead geo8 facts cap optIn d21 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.head _) (by decide +kernel) (by decide +kernel)
  | 11, _ => b23_197
  | 12, _ => b23_198
  | 13, _ => b23_199
  | 14, _ => b23_200
  | 15, _ => b23_201
  | 16, _ => b23_202
  | 17, _ => DC.bad_dead geo8 facts cap optIn d21 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.head _) (by decide +kernel) (by decide +kernel)
  | 18, _ => b23_204
  | 19, _ => b23_205
  | 20, _ => b23_206
  | 21, _ => DC.bad_dead geo8 facts cap optIn d22 (.head _) (.head _) (by decide +kernel) (by decide +kernel)
  | 22, _ => b23_208
  | 23, _ => b23_209
  | 24, _ => b23_210
  | 25, _ => b23_211
  | 26, _ => b23_212
  | 27, _ => b23_213
  | 28, _ => b23_214
  | 29, _ => b23_215
  | 30, _ => DC.bad_dead geo8 facts cap optIn d22 (.tail _ (.head _)) (.head _) (by decide +kernel) (by decide +kernel)
  | _ + 31, h => absurd h (by omega)
theorem bad23 (o : Nat) (h : o < E.Q) : E.Bad 23 534 (44, 1, 492715742) o := by
  have h : o < 217 := h
  by_cases h0 : o < 31
  · have := bad23_0 (o - 0) (by omega); rwa [show 0 + (o - 0) = o by omega] at this
  by_cases h1 : o < 62
  · have := bad23_1 (o - 31) (by omega); rwa [show 31 + (o - 31) = o by omega] at this
  by_cases h2 : o < 93
  · have := bad23_2 (o - 62) (by omega); rwa [show 62 + (o - 62) = o by omega] at this
  by_cases h3 : o < 124
  · have := bad23_3 (o - 93) (by omega); rwa [show 93 + (o - 93) = o by omega] at this
  by_cases h4 : o < 155
  · have := bad23_4 (o - 124) (by omega); rwa [show 124 + (o - 124) = o by omega] at this
  by_cases h5 : o < 186
  · have := bad23_5 (o - 155) (by omega); rwa [show 155 + (o - 155) = o by omega] at this
  by_cases h6 : o < 217
  · have := bad23_6 (o - 186) (by omega); rwa [show 186 + (o - 186) = o by omega] at this
  omega
/-- lists of 23 types -/
theorem low23 (T : List (Ty 8)) (hT : MissL opt T) (hD : ∀ y, y ∈ T → E.In (code 8 (rel y))) (hl : T.length = 23) : 534 < pairs (fun x y => (Ty.co x y : Int)) T :=
  DC.stage geo8 facts cap clu cov diag (n := 23) (s0 := (44, 1, 492715742)) (by decide +kernel) (by decide) bad23 T hT hD hl
end BookCrossing.K8.Small.E23
