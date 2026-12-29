import BookCrossing.K8.Small1.E16.Dead0
import BookCrossing.K8.Small1.E16.Dead1
import BookCrossing.K8.Small1.E16.Dead2
import BookCrossing.K8.Small1.E16.Dead3
import BookCrossing.K8.Small1.E16.Dead4
import BookCrossing.K8.Small1.E16.Dead5
import BookCrossing.K8.Small1.E16.Dead6
import BookCrossing.K8.Small1.E16.Dead7
import BookCrossing.K8.Small1.E16.Dead8
import BookCrossing.K8.Small1.E16.L16_0
import BookCrossing.K8.Small1.E16.L16_1
import BookCrossing.K8.Small1.E16.L16_2
import BookCrossing.K8.Small1.E16.L16_3
import BookCrossing.K8.Small1.E16.L16_4
import BookCrossing.K8.Small1.E16.L16_5
import BookCrossing.K8.Small1.E16.L16_6
import BookCrossing.K8.Small1.E16.L16_7
import BookCrossing.K8.Small1.E16.L16_8
import BookCrossing.K8.Small1.E16.L16_9
import BookCrossing.K8.Small1.E16.L16_10
import BookCrossing.K8.Small1.E16.L16_11
import BookCrossing.K8.Small1.E16.L16_12
import BookCrossing.K8.Small1.E16.L16_13
import BookCrossing.K8.Small1.E16.L16_14
import BookCrossing.K8.Small1.E16.L16_15
import BookCrossing.K8.Small1.E16.L16_16
import BookCrossing.K8.Small1.E16.L16_17
import BookCrossing.K8.Small1.E16.L16_18
import BookCrossing.K8.Small1.E16.L16_19
import BookCrossing.K8.Small1.E16.L16_20
import BookCrossing.K8.Small1.E16.L16_21
import BookCrossing.K8.Small1.E16.L16_22
import BookCrossing.K8.Small1.E16.L16_23
import BookCrossing.K8.Small1.E16.L16_24
import BookCrossing.K8.Small1.E16.L16_25
import BookCrossing.K8.Small1.E16.L16_26
import BookCrossing.K8.Small1.E16.L16_27
import BookCrossing.K8.Small1.E16.L16_28
import BookCrossing.K8.Small1.E16.L16_29
import BookCrossing.K8.Small1.E16.L16_30
import BookCrossing.K8.Small1.E16.L16_31
import BookCrossing.K8.Small1.E16.L16_32
import BookCrossing.K8.Small1.E16.L16_33
import BookCrossing.K8.Small1.E16.L16_34
import BookCrossing.K8.Small1.E16.L16_35
import BookCrossing.K8.Small1.E16.L16_36
import BookCrossing.K8.Small1.E16.L16_37
import BookCrossing.K8.Small1.E16.L16_38
import BookCrossing.K8.Small1.E16.L16_39
import BookCrossing.K8.Small1.E16.L16_40
import BookCrossing.K8.Small1.E16.L16_41
import BookCrossing.K8.Small1.E16.L16_42
import BookCrossing.K8.Small1.E16.L16_43
import BookCrossing.K8.Small1.E16.L16_44
import BookCrossing.K8.Small1.E16.L16_45
import BookCrossing.K8.Small1.E16.L16_46
import BookCrossing.K8.Small1.E16.L16_47
import BookCrossing.K8.Small1.E16.L16_48
import BookCrossing.K8.Small1.E16.L16_49
import BookCrossing.K8.Small1.E16.L16_50
import BookCrossing.K8.Small1.E16.L16_51
import BookCrossing.K8.Small1.E16.L16_52
import BookCrossing.K8.Small1.E16.L16_53
import BookCrossing.K8.Small1.E16.L16_54
import BookCrossing.K8.Small1.E16.L16_55
import BookCrossing.K8.Small1.E16.L16_56
import BookCrossing.K8.Small1.E16.L16_57
import BookCrossing.K8.Small1.E16.Live16_0
import BookCrossing.K8.Small1.E16.Live16_1
import BookCrossing.K8.Small1.E16.Live16_2
import BookCrossing.K8.Small1.E16.Live16_3
import BookCrossing.K8.Small1.E16.Live16_4
import BookCrossing.K8.Small1.E16.Live16_5
import BookCrossing.K8.Small1.E16.Live16_6
import BookCrossing.K8.Small1.E16.Live16_7
import BookCrossing.K8.Small1.E16.Live16_8
import BookCrossing.K8.Small1.E16.Live16_9
import BookCrossing.K8.Small1.E16.Live16_10
import BookCrossing.K8.Small1.E16.Live16_11
import BookCrossing.K8.Small1.E16.Live16_12
import BookCrossing.K8.Small1.E16.Live16_13
import BookCrossing.K8.Small1.E16.Live16_14
import BookCrossing.K8.Small1.E16.Live16_15
import BookCrossing.K8.Small1.E16.Live16_16
import BookCrossing.K8.Small1.E16.Live16_17
import BookCrossing.K8.Small1.E16.Live16_18
import BookCrossing.K8.Small1.E16.Live16_19
import BookCrossing.K8.Small1.E16.Live16_20
import BookCrossing.K8.Small1.E16.Live16_21
import BookCrossing.K8.Small1.E16.Bad16_0
import BookCrossing.K8.Small1.E16.Bad16_1
import BookCrossing.K8.Small1.E16.Bad16_2
import BookCrossing.K8.Small1.E16.Bad16_3
import BookCrossing.K8.Small1.E16.Bad16_4
import BookCrossing.K8.Small1.E16.Bad16_5
import BookCrossing.K8.Small1.E16.Bad16_6
import BookCrossing.K8.Small1.E16.Bad16_7
/-! Lower bounds for lists of 16 types whose page functions belong to the set. -/
namespace BookCrossing.K8.Small1.E16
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
  | 3, _ => ⟨_, _, (.head _), d30⟩
  | 4, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))), d3⟩
  | 5, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))), d3⟩
  | 6, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))), d3⟩
  | 7, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))), d3⟩
  | 8, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))), d3⟩
  | 9, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))), d3⟩
  | 10, _ => ⟨_, _, (.head _), d4⟩
  | 11, _ => ⟨_, _, (.tail _ (.head _)), d4⟩
  | 12, _ => ⟨_, _, (.tail _ (.head _)), d30⟩
  | 13, _ => ⟨_, _, (.tail _ (.tail _ (.head _))), d4⟩
  | 14, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.head _)))), d4⟩
  | 15, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))), d4⟩
  | 16, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))), d4⟩
  | 17, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))), d4⟩
  | 18, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))), d4⟩
  | 19, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))), d4⟩
  | 20, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))), d4⟩
  | 21, _ => ⟨_, _, (.head _), d5⟩
  | 22, _ => ⟨_, _, (.tail _ (.head _)), d5⟩
  | 23, _ => ⟨_, _, (.tail _ (.tail _ (.head _))), d5⟩
  | 24, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.head _)))), d5⟩
  | 25, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))), d5⟩
  | 26, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))), d5⟩
  | 27, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))), d5⟩
  | 28, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))), d5⟩
  | 29, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))), d5⟩
  | 30, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))), d5⟩
  | _ + 31, h => absurd h (by omega)
theorem dg2 : ∀ o, o < 31 → DC.Dg E (62 + o)
  | 0, _ => ⟨_, _, (.head _), d6⟩
  | 1, _ => ⟨_, _, (.tail _ (.head _)), d6⟩
  | 2, _ => ⟨_, _, (.tail _ (.tail _ (.head _))), d6⟩
  | 3, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.head _)))), d6⟩
  | 4, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))), d6⟩
  | 5, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))), d6⟩
  | 6, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))), d6⟩
  | 7, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))), d6⟩
  | 8, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))), d6⟩
  | 9, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))), d6⟩
  | 10, _ => ⟨_, _, (.head _), d7⟩
  | 11, _ => ⟨_, _, (.tail _ (.head _)), d7⟩
  | 12, _ => ⟨_, _, (.tail _ (.tail _ (.head _))), d7⟩
  | 13, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.head _)))), d7⟩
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
  | 24, _ => ⟨_, _, (.tail _ (.tail _ (.head _))), d30⟩
  | 25, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))), d8⟩
  | 26, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))), d8⟩
  | 27, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))), d8⟩
  | 28, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))), d8⟩
  | 29, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))), d8⟩
  | 30, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))), d8⟩
  | _ + 31, h => absurd h (by omega)
theorem dg3 : ∀ o, o < 31 → DC.Dg E (93 + o)
  | 0, _ => ⟨_, _, (.head _), d9⟩
  | 1, _ => ⟨_, _, (.tail _ (.head _)), d9⟩
  | 2, _ => ⟨_, _, (.tail _ (.tail _ (.head _))), d9⟩
  | 3, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.head _)))), d9⟩
  | 4, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))), d9⟩
  | 5, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))), d9⟩
  | 6, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))), d9⟩
  | 7, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.head _)))), d30⟩
  | 8, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))), d30⟩
  | 9, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))), d9⟩
  | 10, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))), d9⟩
  | 11, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))), d9⟩
  | 12, _ => ⟨_, _, (.head _), d10⟩
  | 13, _ => ⟨_, _, (.tail _ (.head _)), d10⟩
  | 14, _ => ⟨_, _, (.tail _ (.tail _ (.head _))), d10⟩
  | 15, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))), d30⟩
  | 16, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.head _)))), d10⟩
  | 17, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))), d10⟩
  | 18, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))), d10⟩
  | 19, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))), d30⟩
  | 20, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))), d10⟩
  | 21, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))), d10⟩
  | 22, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))), d10⟩
  | 23, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))), d10⟩
  | 24, _ => ⟨_, _, (.head _), d11⟩
  | 25, _ => ⟨_, _, (.tail _ (.head _)), d11⟩
  | 26, _ => ⟨_, _, (.tail _ (.tail _ (.head _))), d11⟩
  | 27, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.head _)))), d11⟩
  | 28, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))), d11⟩
  | 29, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))), d11⟩
  | 30, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))), d11⟩
  | _ + 31, h => absurd h (by omega)
theorem dg4 : ∀ o, o < 31 → DC.Dg E (124 + o)
  | 0, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))), d11⟩
  | 1, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))), d30⟩
  | 2, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))), d11⟩
  | 3, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))), d11⟩
  | 4, _ => ⟨_, _, (.head _), d12⟩
  | 5, _ => ⟨_, _, (.tail _ (.head _)), d12⟩
  | 6, _ => ⟨_, _, (.tail _ (.tail _ (.head _))), d12⟩
  | 7, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.head _)))), d12⟩
  | 8, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))), d12⟩
  | 9, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))), d30⟩
  | 10, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))), d12⟩
  | 11, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))), d12⟩
  | 12, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))), d12⟩
  | 13, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))), d12⟩
  | 14, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))), d12⟩
  | 15, _ => ⟨_, _, (.head _), d13⟩
  | 16, _ => ⟨_, _, (.tail _ (.head _)), d13⟩
  | 17, _ => ⟨_, _, (.tail _ (.tail _ (.head _))), d13⟩
  | 18, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.head _)))), d13⟩
  | 19, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))), d13⟩
  | 20, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))), d30⟩
  | 21, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))), d13⟩
  | 22, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))), d13⟩
  | 23, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))), d13⟩
  | 24, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))), d13⟩
  | 25, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))), d13⟩
  | 26, _ => ⟨_, _, (.head _), d14⟩
  | 27, _ => ⟨_, _, (.tail _ (.head _)), d14⟩
  | 28, _ => ⟨_, _, (.tail _ (.tail _ (.head _))), d14⟩
  | 29, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.head _)))), d14⟩
  | 30, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))), d14⟩
  | _ + 31, h => absurd h (by omega)
theorem dg5 : ∀ o, o < 31 → DC.Dg E (155 + o)
  | 0, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))), d14⟩
  | 1, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))), d14⟩
  | 2, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))), d14⟩
  | 3, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))), d14⟩
  | 4, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))), d14⟩
  | 5, _ => ⟨_, _, (.head _), d15⟩
  | 6, _ => ⟨_, _, (.tail _ (.head _)), d15⟩
  | 7, _ => ⟨_, _, (.tail _ (.tail _ (.head _))), d15⟩
  | 8, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.head _)))), d15⟩
  | 9, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))), d15⟩
  | 10, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))), d15⟩
  | 11, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))), d15⟩
  | 12, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))), d15⟩
  | 13, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))), d15⟩
  | 14, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))), d15⟩
  | 15, _ => ⟨_, _, (.head _), d16⟩
  | 16, _ => ⟨_, _, (.tail _ (.head _)), d16⟩
  | 17, _ => ⟨_, _, (.tail _ (.tail _ (.head _))), d16⟩
  | 18, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.head _)))), d16⟩
  | 19, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))), d16⟩
  | 20, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))), d16⟩
  | 21, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))), d16⟩
  | 22, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))), d16⟩
  | 23, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))), d16⟩
  | 24, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))), d16⟩
  | 25, _ => ⟨_, _, (.head _), d17⟩
  | 26, _ => ⟨_, _, (.tail _ (.head _)), d17⟩
  | 27, _ => ⟨_, _, (.tail _ (.tail _ (.head _))), d17⟩
  | 28, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.head _)))), d17⟩
  | 29, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))), d17⟩
  | 30, _ => ⟨_, _, (.head _), d31⟩
  | _ + 31, h => absurd h (by omega)
theorem dg6 : ∀ o, o < 31 → DC.Dg E (186 + o)
  | 0, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))), d17⟩
  | 1, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))), d17⟩
  | 2, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))), d17⟩
  | 3, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))), d17⟩
  | 4, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))), d17⟩
  | 5, _ => ⟨_, _, (.head _), d18⟩
  | 6, _ => ⟨_, _, (.tail _ (.head _)), d18⟩
  | 7, _ => ⟨_, _, (.tail _ (.tail _ (.head _))), d18⟩
  | 8, _ => ⟨_, _, (.tail _ (.head _)), d31⟩
  | 9, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.head _)))), d18⟩
  | 10, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))), d18⟩
  | 11, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))), d18⟩
  | 12, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))), d18⟩
  | 13, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))), d18⟩
  | 14, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))), d18⟩
  | 15, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))), d18⟩
  | 16, _ => ⟨_, _, (.head _), d19⟩
  | 17, _ => ⟨_, _, (.tail _ (.head _)), d19⟩
  | 18, _ => ⟨_, _, (.tail _ (.tail _ (.head _))), d19⟩
  | 19, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.head _)))), d19⟩
  | 20, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))), d19⟩
  | 21, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))), d19⟩
  | 22, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))), d19⟩
  | 23, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))), d19⟩
  | 24, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))), d19⟩
  | 25, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))), d19⟩
  | 26, _ => ⟨_, _, (.head _), d20⟩
  | 27, _ => ⟨_, _, (.tail _ (.head _)), d20⟩
  | 28, _ => ⟨_, _, (.tail _ (.tail _ (.head _))), d20⟩
  | 29, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.head _)))), d20⟩
  | 30, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))), d20⟩
  | _ + 31, h => absurd h (by omega)
theorem dg7 : ∀ o, o < 31 → DC.Dg E (217 + o)
  | 0, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))), d20⟩
  | 1, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))), d20⟩
  | 2, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))), d20⟩
  | 3, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))), d20⟩
  | 4, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))), d20⟩
  | 5, _ => ⟨_, _, (.head _), d21⟩
  | 6, _ => ⟨_, _, (.tail _ (.head _)), d21⟩
  | 7, _ => ⟨_, _, (.tail _ (.tail _ (.head _))), d21⟩
  | 8, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.head _)))), d21⟩
  | 9, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))), d21⟩
  | 10, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))), d21⟩
  | 11, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))), d21⟩
  | 12, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))), d21⟩
  | 13, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))), d21⟩
  | 14, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))), d21⟩
  | 15, _ => ⟨_, _, (.head _), d22⟩
  | 16, _ => ⟨_, _, (.tail _ (.head _)), d22⟩
  | 17, _ => ⟨_, _, (.tail _ (.tail _ (.head _))), d22⟩
  | 18, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.head _)))), d22⟩
  | 19, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))), d22⟩
  | 20, _ => ⟨_, _, (.tail _ (.tail _ (.head _))), d31⟩
  | 21, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))), d22⟩
  | 22, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))), d22⟩
  | 23, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))), d22⟩
  | 24, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))), d22⟩
  | 25, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))), d22⟩
  | 26, _ => ⟨_, _, (.head _), d23⟩
  | 27, _ => ⟨_, _, (.tail _ (.head _)), d23⟩
  | 28, _ => ⟨_, _, (.tail _ (.tail _ (.head _))), d23⟩
  | 29, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.head _)))), d23⟩
  | 30, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))), d23⟩
  | _ + 31, h => absurd h (by omega)
theorem dg8 : ∀ o, o < 31 → DC.Dg E (248 + o)
  | 0, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))), d23⟩
  | 1, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))), d23⟩
  | 2, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))), d23⟩
  | 3, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.head _)))), d31⟩
  | 4, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))), d31⟩
  | 5, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))), d23⟩
  | 6, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))), d23⟩
  | 7, _ => ⟨_, _, (.head _), d24⟩
  | 8, _ => ⟨_, _, (.tail _ (.head _)), d24⟩
  | 9, _ => ⟨_, _, (.tail _ (.tail _ (.head _))), d24⟩
  | 10, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.head _)))), d24⟩
  | 11, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))), d31⟩
  | 12, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))), d24⟩
  | 13, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))), d24⟩
  | 14, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))), d24⟩
  | 15, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))), d31⟩
  | 16, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))), d24⟩
  | 17, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))), d24⟩
  | 18, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))), d24⟩
  | 19, _ => ⟨_, _, (.head _), d25⟩
  | 20, _ => ⟨_, _, (.tail _ (.head _)), d25⟩
  | 21, _ => ⟨_, _, (.tail _ (.tail _ (.head _))), d25⟩
  | 22, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.head _)))), d25⟩
  | 23, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))), d25⟩
  | 24, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))), d25⟩
  | 25, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))), d25⟩
  | 26, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))), d25⟩
  | 27, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))), d25⟩
  | 28, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))), d31⟩
  | 29, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))), d25⟩
  | 30, _ => ⟨_, _, (.head _), d26⟩
  | _ + 31, h => absurd h (by omega)
theorem dg9 : ∀ o, o < 31 → DC.Dg E (279 + o)
  | 0, _ => ⟨_, _, (.tail _ (.head _)), d26⟩
  | 1, _ => ⟨_, _, (.tail _ (.tail _ (.head _))), d26⟩
  | 2, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.head _)))), d26⟩
  | 3, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))), d26⟩
  | 4, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))), d26⟩
  | 5, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))), d31⟩
  | 6, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))), d26⟩
  | 7, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))), d26⟩
  | 8, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))), d26⟩
  | 9, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))), d26⟩
  | 10, _ => ⟨_, _, (.head _), d27⟩
  | 11, _ => ⟨_, _, (.tail _ (.head _)), d27⟩
  | 12, _ => ⟨_, _, (.tail _ (.tail _ (.head _))), d27⟩
  | 13, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.head _)))), d27⟩
  | 14, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))), d27⟩
  | 15, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))), d27⟩
  | 16, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))), d31⟩
  | 17, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))), d27⟩
  | 18, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))), d27⟩
  | 19, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))), d27⟩
  | 20, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))), d27⟩
  | 21, _ => ⟨_, _, (.head _), d28⟩
  | 22, _ => ⟨_, _, (.tail _ (.head _)), d28⟩
  | 23, _ => ⟨_, _, (.tail _ (.tail _ (.head _))), d28⟩
  | 24, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.head _)))), d28⟩
  | 25, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))), d28⟩
  | 26, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))), d28⟩
  | 27, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))), d28⟩
  | 28, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))), d28⟩
  | 29, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))), d28⟩
  | 30, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))), d28⟩
  | _ + 31, h => absurd h (by omega)
theorem dg10 : ∀ o, o < 5 → DC.Dg E (310 + o)
  | 0, _ => ⟨_, _, (.head _), d29⟩
  | 1, _ => ⟨_, _, (.tail _ (.head _)), d29⟩
  | 2, _ => ⟨_, _, (.tail _ (.tail _ (.head _))), d29⟩
  | 3, _ => ⟨_, _, (.head _), d32⟩
  | 4, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.head _)))), d29⟩
  | _ + 5, h => absurd h (by omega)
theorem diag (o : Nat) (h : o < E.Q) : DC.Dg E o := by
  have h : o < 315 := h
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
  by_cases h7 : o < 248
  · have := dg7 (o - 217) (by omega); rwa [show 217 + (o - 217) = o by omega] at this
  by_cases h8 : o < 279
  · have := dg8 (o - 248) (by omega); rwa [show 248 + (o - 248) = o by omega] at this
  by_cases h9 : o < 310
  · have := dg9 (o - 279) (by omega); rwa [show 279 + (o - 279) = o by omega] at this
  by_cases h10 : o < 315
  · have := dg10 (o - 310) (by omega); rwa [show 310 + (o - 310) = o by omega] at this
  omega
theorem bad16_0 : ∀ o, o < 31 → E.Bad 16 239 (30, 1, 448767435) (0 + o)
  | 0, _ => b16_0
  | 1, _ => b16_1
  | 2, _ => b16_2
  | 3, _ => b16_3
  | 4, _ => b16_4
  | 5, _ => b16_5
  | 6, _ => b16_6
  | 7, _ => b16_7
  | 8, _ => b16_8
  | 9, _ => b16_9
  | 10, _ => b16_10
  | 11, _ => b16_11
  | 12, _ => b16_12
  | 13, _ => b16_13
  | 14, _ => b16_14
  | 15, _ => b16_15
  | 16, _ => b16_16
  | 17, _ => b16_17
  | 18, _ => b16_18
  | 19, _ => b16_19
  | 20, _ => b16_20
  | 21, _ => b16_21
  | 22, _ => b16_22
  | 23, _ => b16_23
  | 24, _ => b16_24
  | 25, _ => b16_25
  | 26, _ => b16_26
  | 27, _ => b16_27
  | 28, _ => b16_28
  | 29, _ => b16_29
  | 30, _ => b16_30
  | _ + 31, h => absurd h (by omega)
theorem bad16_1 : ∀ o, o < 31 → E.Bad 16 239 (30, 1, 448767435) (31 + o)
  | 0, _ => b16_31
  | 1, _ => b16_32
  | 2, _ => b16_33
  | 3, _ => DC.bad_dead geo8 facts cap optIn d30 (.head _) (.head _) (by decide +kernel) (by decide +kernel)
  | 4, _ => b16_35
  | 5, _ => b16_36
  | 6, _ => b16_37
  | 7, _ => b16_38
  | 8, _ => b16_39
  | 9, _ => b16_40
  | 10, _ => b16_41
  | 11, _ => b16_42
  | 12, _ => DC.bad_dead geo8 facts cap optIn d30 (.tail _ (.head _)) (.head _) (by decide +kernel) (by decide +kernel)
  | 13, _ => b16_44
  | 14, _ => b16_45
  | 15, _ => b16_46
  | 16, _ => b16_47
  | 17, _ => b16_48
  | 18, _ => b16_49
  | 19, _ => b16_50
  | 20, _ => b16_51
  | 21, _ => b16_52
  | 22, _ => b16_53
  | 23, _ => b16_54
  | 24, _ => b16_55
  | 25, _ => b16_56
  | 26, _ => b16_57
  | 27, _ => b16_58
  | 28, _ => b16_59
  | 29, _ => b16_60
  | 30, _ => b16_61
  | _ + 31, h => absurd h (by omega)
theorem bad16_2 : ∀ o, o < 31 → E.Bad 16 239 (30, 1, 448767435) (62 + o)
  | 0, _ => b16_62
  | 1, _ => b16_63
  | 2, _ => b16_64
  | 3, _ => b16_65
  | 4, _ => b16_66
  | 5, _ => b16_67
  | 6, _ => b16_68
  | 7, _ => b16_69
  | 8, _ => b16_70
  | 9, _ => b16_71
  | 10, _ => b16_72
  | 11, _ => b16_73
  | 12, _ => b16_74
  | 13, _ => b16_75
  | 14, _ => b16_76
  | 15, _ => b16_77
  | 16, _ => b16_78
  | 17, _ => b16_79
  | 18, _ => b16_80
  | 19, _ => b16_81
  | 20, _ => b16_82
  | 21, _ => b16_83
  | 22, _ => b16_84
  | 23, _ => b16_85
  | 24, _ => DC.bad_dead geo8 facts cap optIn d30 (.tail _ (.tail _ (.head _))) (.head _) (by decide +kernel) (by decide +kernel)
  | 25, _ => b16_87
  | 26, _ => b16_88
  | 27, _ => b16_89
  | 28, _ => b16_90
  | 29, _ => b16_91
  | 30, _ => b16_92
  | _ + 31, h => absurd h (by omega)
theorem bad16_3 : ∀ o, o < 31 → E.Bad 16 239 (30, 1, 448767435) (93 + o)
  | 0, _ => b16_93
  | 1, _ => b16_94
  | 2, _ => b16_95
  | 3, _ => b16_96
  | 4, _ => b16_97
  | 5, _ => b16_98
  | 6, _ => b16_99
  | 7, _ => DC.bad_dead geo8 facts cap optIn d30 (.tail _ (.tail _ (.tail _ (.head _)))) (.head _) (by decide +kernel) (by decide +kernel)
  | 8, _ => DC.bad_dead geo8 facts cap optIn d30 (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.head _) (by decide +kernel) (by decide +kernel)
  | 9, _ => b16_102
  | 10, _ => b16_103
  | 11, _ => b16_104
  | 12, _ => b16_105
  | 13, _ => b16_106
  | 14, _ => b16_107
  | 15, _ => DC.bad_dead geo8 facts cap optIn d30 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.head _) (by decide +kernel) (by decide +kernel)
  | 16, _ => b16_109
  | 17, _ => b16_110
  | 18, _ => b16_111
  | 19, _ => DC.bad_dead geo8 facts cap optIn d30 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.head _) (by decide +kernel) (by decide +kernel)
  | 20, _ => b16_113
  | 21, _ => b16_114
  | 22, _ => b16_115
  | 23, _ => b16_116
  | 24, _ => b16_117
  | 25, _ => b16_118
  | 26, _ => b16_119
  | 27, _ => b16_120
  | 28, _ => b16_121
  | 29, _ => b16_122
  | 30, _ => b16_123
  | _ + 31, h => absurd h (by omega)
theorem bad16_4 : ∀ o, o < 31 → E.Bad 16 239 (30, 1, 448767435) (124 + o)
  | 0, _ => b16_124
  | 1, _ => DC.bad_dead geo8 facts cap optIn d30 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.head _) (by decide +kernel) (by decide +kernel)
  | 2, _ => b16_126
  | 3, _ => b16_127
  | 4, _ => b16_128
  | 5, _ => b16_129
  | 6, _ => b16_130
  | 7, _ => b16_131
  | 8, _ => b16_132
  | 9, _ => DC.bad_dead geo8 facts cap optIn d30 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.head _) (by decide +kernel) (by decide +kernel)
  | 10, _ => b16_134
  | 11, _ => b16_135
  | 12, _ => b16_136
  | 13, _ => b16_137
  | 14, _ => b16_138
  | 15, _ => b16_139
  | 16, _ => b16_140
  | 17, _ => b16_141
  | 18, _ => b16_142
  | 19, _ => b16_143
  | 20, _ => DC.bad_dead geo8 facts cap optIn d30 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.head _) (by decide +kernel) (by decide +kernel)
  | 21, _ => b16_145
  | 22, _ => b16_146
  | 23, _ => b16_147
  | 24, _ => b16_148
  | 25, _ => b16_149
  | 26, _ => b16_150
  | 27, _ => b16_151
  | 28, _ => b16_152
  | 29, _ => b16_153
  | 30, _ => b16_154
  | _ + 31, h => absurd h (by omega)
theorem bad16_5 : ∀ o, o < 31 → E.Bad 16 239 (30, 1, 448767435) (155 + o)
  | 0, _ => b16_155
  | 1, _ => b16_156
  | 2, _ => b16_157
  | 3, _ => b16_158
  | 4, _ => b16_159
  | 5, _ => b16_160
  | 6, _ => b16_161
  | 7, _ => b16_162
  | 8, _ => b16_163
  | 9, _ => b16_164
  | 10, _ => b16_165
  | 11, _ => b16_166
  | 12, _ => b16_167
  | 13, _ => b16_168
  | 14, _ => b16_169
  | 15, _ => b16_170
  | 16, _ => b16_171
  | 17, _ => b16_172
  | 18, _ => b16_173
  | 19, _ => b16_174
  | 20, _ => b16_175
  | 21, _ => b16_176
  | 22, _ => b16_177
  | 23, _ => b16_178
  | 24, _ => b16_179
  | 25, _ => b16_180
  | 26, _ => b16_181
  | 27, _ => b16_182
  | 28, _ => b16_183
  | 29, _ => b16_184
  | 30, _ => DC.bad_dead geo8 facts cap optIn d31 (.head _) (.head _) (by decide +kernel) (by decide +kernel)
  | _ + 31, h => absurd h (by omega)
theorem bad16_6 : ∀ o, o < 31 → E.Bad 16 239 (30, 1, 448767435) (186 + o)
  | 0, _ => b16_186
  | 1, _ => b16_187
  | 2, _ => b16_188
  | 3, _ => b16_189
  | 4, _ => b16_190
  | 5, _ => b16_191
  | 6, _ => b16_192
  | 7, _ => b16_193
  | 8, _ => DC.bad_dead geo8 facts cap optIn d31 (.tail _ (.head _)) (.head _) (by decide +kernel) (by decide +kernel)
  | 9, _ => b16_195
  | 10, _ => b16_196
  | 11, _ => b16_197
  | 12, _ => b16_198
  | 13, _ => b16_199
  | 14, _ => b16_200
  | 15, _ => b16_201
  | 16, _ => b16_202
  | 17, _ => b16_203
  | 18, _ => b16_204
  | 19, _ => b16_205
  | 20, _ => b16_206
  | 21, _ => b16_207
  | 22, _ => b16_208
  | 23, _ => b16_209
  | 24, _ => b16_210
  | 25, _ => b16_211
  | 26, _ => b16_212
  | 27, _ => b16_213
  | 28, _ => b16_214
  | 29, _ => b16_215
  | 30, _ => b16_216
  | _ + 31, h => absurd h (by omega)
theorem bad16_7 : ∀ o, o < 31 → E.Bad 16 239 (30, 1, 448767435) (217 + o)
  | 0, _ => b16_217
  | 1, _ => b16_218
  | 2, _ => b16_219
  | 3, _ => b16_220
  | 4, _ => b16_221
  | 5, _ => b16_222
  | 6, _ => b16_223
  | 7, _ => b16_224
  | 8, _ => b16_225
  | 9, _ => b16_226
  | 10, _ => b16_227
  | 11, _ => b16_228
  | 12, _ => b16_229
  | 13, _ => b16_230
  | 14, _ => b16_231
  | 15, _ => b16_232
  | 16, _ => b16_233
  | 17, _ => b16_234
  | 18, _ => b16_235
  | 19, _ => b16_236
  | 20, _ => DC.bad_dead geo8 facts cap optIn d31 (.tail _ (.tail _ (.head _))) (.head _) (by decide +kernel) (by decide +kernel)
  | 21, _ => b16_238
  | 22, _ => b16_239
  | 23, _ => b16_240
  | 24, _ => b16_241
  | 25, _ => b16_242
  | 26, _ => b16_243
  | 27, _ => b16_244
  | 28, _ => b16_245
  | 29, _ => b16_246
  | 30, _ => b16_247
  | _ + 31, h => absurd h (by omega)
theorem bad16_8 : ∀ o, o < 31 → E.Bad 16 239 (30, 1, 448767435) (248 + o)
  | 0, _ => b16_248
  | 1, _ => b16_249
  | 2, _ => b16_250
  | 3, _ => DC.bad_dead geo8 facts cap optIn d31 (.tail _ (.tail _ (.tail _ (.head _)))) (.head _) (by decide +kernel) (by decide +kernel)
  | 4, _ => DC.bad_dead geo8 facts cap optIn d31 (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.head _) (by decide +kernel) (by decide +kernel)
  | 5, _ => b16_253
  | 6, _ => b16_254
  | 7, _ => b16_255
  | 8, _ => b16_256
  | 9, _ => b16_257
  | 10, _ => b16_258
  | 11, _ => DC.bad_dead geo8 facts cap optIn d31 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.head _) (by decide +kernel) (by decide +kernel)
  | 12, _ => b16_260
  | 13, _ => b16_261
  | 14, _ => b16_262
  | 15, _ => DC.bad_dead geo8 facts cap optIn d31 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.head _) (by decide +kernel) (by decide +kernel)
  | 16, _ => b16_264
  | 17, _ => b16_265
  | 18, _ => b16_266
  | 19, _ => b16_267
  | 20, _ => b16_268
  | 21, _ => b16_269
  | 22, _ => b16_270
  | 23, _ => b16_271
  | 24, _ => b16_272
  | 25, _ => b16_273
  | 26, _ => b16_274
  | 27, _ => b16_275
  | 28, _ => DC.bad_dead geo8 facts cap optIn d31 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.head _) (by decide +kernel) (by decide +kernel)
  | 29, _ => b16_277
  | 30, _ => b16_278
  | _ + 31, h => absurd h (by omega)
theorem bad16_9 : ∀ o, o < 31 → E.Bad 16 239 (30, 1, 448767435) (279 + o)
  | 0, _ => b16_279
  | 1, _ => b16_280
  | 2, _ => b16_281
  | 3, _ => b16_282
  | 4, _ => b16_283
  | 5, _ => DC.bad_dead geo8 facts cap optIn d31 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.head _) (by decide +kernel) (by decide +kernel)
  | 6, _ => b16_285
  | 7, _ => b16_286
  | 8, _ => b16_287
  | 9, _ => b16_288
  | 10, _ => b16_289
  | 11, _ => b16_290
  | 12, _ => b16_291
  | 13, _ => b16_292
  | 14, _ => b16_293
  | 15, _ => b16_294
  | 16, _ => DC.bad_dead geo8 facts cap optIn d31 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.head _) (by decide +kernel) (by decide +kernel)
  | 17, _ => b16_296
  | 18, _ => b16_297
  | 19, _ => b16_298
  | 20, _ => b16_299
  | 21, _ => b16_300
  | 22, _ => b16_301
  | 23, _ => b16_302
  | 24, _ => b16_303
  | 25, _ => b16_304
  | 26, _ => b16_305
  | 27, _ => b16_306
  | 28, _ => b16_307
  | 29, _ => b16_308
  | 30, _ => b16_309
  | _ + 31, h => absurd h (by omega)
theorem bad16_10 : ∀ o, o < 5 → E.Bad 16 239 (30, 1, 448767435) (310 + o)
  | 0, _ => b16_310
  | 1, _ => b16_311
  | 2, _ => b16_312
  | 3, _ => DC.bad_dead geo8 facts cap optIn d32 (.head _) (.head _) (by decide +kernel) (by decide +kernel)
  | 4, _ => b16_314
  | _ + 5, h => absurd h (by omega)
theorem bad16 (o : Nat) (h : o < E.Q) : E.Bad 16 239 (30, 1, 448767435) o := by
  have h : o < 315 := h
  by_cases h0 : o < 31
  · have := bad16_0 (o - 0) (by omega); rwa [show 0 + (o - 0) = o by omega] at this
  by_cases h1 : o < 62
  · have := bad16_1 (o - 31) (by omega); rwa [show 31 + (o - 31) = o by omega] at this
  by_cases h2 : o < 93
  · have := bad16_2 (o - 62) (by omega); rwa [show 62 + (o - 62) = o by omega] at this
  by_cases h3 : o < 124
  · have := bad16_3 (o - 93) (by omega); rwa [show 93 + (o - 93) = o by omega] at this
  by_cases h4 : o < 155
  · have := bad16_4 (o - 124) (by omega); rwa [show 124 + (o - 124) = o by omega] at this
  by_cases h5 : o < 186
  · have := bad16_5 (o - 155) (by omega); rwa [show 155 + (o - 155) = o by omega] at this
  by_cases h6 : o < 217
  · have := bad16_6 (o - 186) (by omega); rwa [show 186 + (o - 186) = o by omega] at this
  by_cases h7 : o < 248
  · have := bad16_7 (o - 217) (by omega); rwa [show 217 + (o - 217) = o by omega] at this
  by_cases h8 : o < 279
  · have := bad16_8 (o - 248) (by omega); rwa [show 248 + (o - 248) = o by omega] at this
  by_cases h9 : o < 310
  · have := bad16_9 (o - 279) (by omega); rwa [show 279 + (o - 279) = o by omega] at this
  by_cases h10 : o < 315
  · have := bad16_10 (o - 310) (by omega); rwa [show 310 + (o - 310) = o by omega] at this
  omega
/-- lists of 16 types -/
theorem low16 (T : List (Ty 8)) (hT : MissL opt T) (hD : ∀ y, y ∈ T → E.In (code 8 (rel y))) (hl : T.length = 16) : 239 < pairs (fun x y => (Ty.co x y : Int)) T :=
  DC.stage geo8 facts cap clu cov diag (n := 16) (s0 := (30, 1, 448767435)) (by decide +kernel) (by decide) bad16 T hT hD hl
end BookCrossing.K8.Small1.E16
