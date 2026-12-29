import BookCrossing.K8.Small1.E17.Dead0
import BookCrossing.K8.Small1.E17.Dead1
import BookCrossing.K8.Small1.E17.Dead2
import BookCrossing.K8.Small1.E17.Dead3
import BookCrossing.K8.Small1.E17.Dead4
import BookCrossing.K8.Small1.E17.Dead5
import BookCrossing.K8.Small1.E17.Dead6
import BookCrossing.K8.Small1.E17.Dead7
import BookCrossing.K8.Small1.E17.Dead8
import BookCrossing.K8.Small1.E17.L17_0
import BookCrossing.K8.Small1.E17.L17_1
import BookCrossing.K8.Small1.E17.L17_2
import BookCrossing.K8.Small1.E17.L17_3
import BookCrossing.K8.Small1.E17.L17_4
import BookCrossing.K8.Small1.E17.L17_5
import BookCrossing.K8.Small1.E17.L17_6
import BookCrossing.K8.Small1.E17.L17_7
import BookCrossing.K8.Small1.E17.L17_8
import BookCrossing.K8.Small1.E17.L17_9
import BookCrossing.K8.Small1.E17.L17_10
import BookCrossing.K8.Small1.E17.L17_11
import BookCrossing.K8.Small1.E17.L17_12
import BookCrossing.K8.Small1.E17.L17_13
import BookCrossing.K8.Small1.E17.L17_14
import BookCrossing.K8.Small1.E17.L17_15
import BookCrossing.K8.Small1.E17.L17_16
import BookCrossing.K8.Small1.E17.L17_17
import BookCrossing.K8.Small1.E17.L17_18
import BookCrossing.K8.Small1.E17.L17_19
import BookCrossing.K8.Small1.E17.L17_20
import BookCrossing.K8.Small1.E17.L17_21
import BookCrossing.K8.Small1.E17.L17_22
import BookCrossing.K8.Small1.E17.L17_23
import BookCrossing.K8.Small1.E17.L17_24
import BookCrossing.K8.Small1.E17.L17_25
import BookCrossing.K8.Small1.E17.L17_26
import BookCrossing.K8.Small1.E17.L17_27
import BookCrossing.K8.Small1.E17.L17_28
import BookCrossing.K8.Small1.E17.L17_29
import BookCrossing.K8.Small1.E17.L17_30
import BookCrossing.K8.Small1.E17.L17_31
import BookCrossing.K8.Small1.E17.L17_32
import BookCrossing.K8.Small1.E17.L17_33
import BookCrossing.K8.Small1.E17.L17_34
import BookCrossing.K8.Small1.E17.L17_35
import BookCrossing.K8.Small1.E17.L17_36
import BookCrossing.K8.Small1.E17.L17_37
import BookCrossing.K8.Small1.E17.L17_38
import BookCrossing.K8.Small1.E17.L17_39
import BookCrossing.K8.Small1.E17.L17_40
import BookCrossing.K8.Small1.E17.L17_41
import BookCrossing.K8.Small1.E17.L17_42
import BookCrossing.K8.Small1.E17.L17_43
import BookCrossing.K8.Small1.E17.L17_44
import BookCrossing.K8.Small1.E17.L17_45
import BookCrossing.K8.Small1.E17.L17_46
import BookCrossing.K8.Small1.E17.L17_47
import BookCrossing.K8.Small1.E17.L17_48
import BookCrossing.K8.Small1.E17.L17_49
import BookCrossing.K8.Small1.E17.L17_50
import BookCrossing.K8.Small1.E17.L17_51
import BookCrossing.K8.Small1.E17.L17_52
import BookCrossing.K8.Small1.E17.Live17_0
import BookCrossing.K8.Small1.E17.Live17_1
import BookCrossing.K8.Small1.E17.Live17_2
import BookCrossing.K8.Small1.E17.Live17_3
import BookCrossing.K8.Small1.E17.Live17_4
import BookCrossing.K8.Small1.E17.Live17_5
import BookCrossing.K8.Small1.E17.Live17_6
import BookCrossing.K8.Small1.E17.Live17_7
import BookCrossing.K8.Small1.E17.Live17_8
import BookCrossing.K8.Small1.E17.Live17_9
import BookCrossing.K8.Small1.E17.Live17_10
import BookCrossing.K8.Small1.E17.Live17_11
import BookCrossing.K8.Small1.E17.Live17_12
import BookCrossing.K8.Small1.E17.Live17_13
import BookCrossing.K8.Small1.E17.Live17_14
import BookCrossing.K8.Small1.E17.Live17_15
import BookCrossing.K8.Small1.E17.Live17_16
import BookCrossing.K8.Small1.E17.Live17_17
import BookCrossing.K8.Small1.E17.Live17_18
import BookCrossing.K8.Small1.E17.Live17_19
import BookCrossing.K8.Small1.E17.Bad17_0
import BookCrossing.K8.Small1.E17.Bad17_1
import BookCrossing.K8.Small1.E17.Bad17_2
import BookCrossing.K8.Small1.E17.Bad17_3
import BookCrossing.K8.Small1.E17.Bad17_4
import BookCrossing.K8.Small1.E17.Bad17_5
import BookCrossing.K8.Small1.E17.Bad17_6
import BookCrossing.K8.Small1.E17.Bad17_7
/-! Lower bounds for lists of 17 types whose page functions belong to the set. -/
namespace BookCrossing.K8.Small1.E17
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
  | 3, _ => ⟨_, _, (.head _), d29⟩
  | 4, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))), d3⟩
  | 5, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))), d3⟩
  | 6, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))), d3⟩
  | 7, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))), d3⟩
  | 8, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))), d3⟩
  | 9, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))), d3⟩
  | 10, _ => ⟨_, _, (.head _), d4⟩
  | 11, _ => ⟨_, _, (.tail _ (.head _)), d29⟩
  | 12, _ => ⟨_, _, (.tail _ (.tail _ (.head _))), d29⟩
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
  | 0, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))), d5⟩
  | 1, _ => ⟨_, _, (.head _), d6⟩
  | 2, _ => ⟨_, _, (.tail _ (.head _)), d6⟩
  | 3, _ => ⟨_, _, (.tail _ (.tail _ (.head _))), d6⟩
  | 4, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.head _)))), d6⟩
  | 5, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))), d6⟩
  | 6, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))), d6⟩
  | 7, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))), d6⟩
  | 8, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))), d6⟩
  | 9, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))), d6⟩
  | 10, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))), d6⟩
  | 11, _ => ⟨_, _, (.head _), d7⟩
  | 12, _ => ⟨_, _, (.tail _ (.head _)), d7⟩
  | 13, _ => ⟨_, _, (.tail _ (.tail _ (.head _))), d7⟩
  | 14, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.head _)))), d7⟩
  | 15, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))), d7⟩
  | 16, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))), d7⟩
  | 17, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))), d7⟩
  | 18, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))), d7⟩
  | 19, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))), d7⟩
  | 20, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))), d7⟩
  | 21, _ => ⟨_, _, (.head _), d8⟩
  | 22, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.head _)))), d29⟩
  | 23, _ => ⟨_, _, (.tail _ (.head _)), d8⟩
  | 24, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))), d29⟩
  | 25, _ => ⟨_, _, (.tail _ (.tail _ (.head _))), d8⟩
  | 26, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.head _)))), d8⟩
  | 27, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))), d8⟩
  | 28, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))), d8⟩
  | 29, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))), d8⟩
  | 30, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))), d8⟩
  | _ + 31, h => absurd h (by omega)
theorem dg3 : ∀ o, o < 31 → DC.Dg E (93 + o)
  | 0, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))), d8⟩
  | 1, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))), d8⟩
  | 2, _ => ⟨_, _, (.head _), d9⟩
  | 3, _ => ⟨_, _, (.tail _ (.head _)), d9⟩
  | 4, _ => ⟨_, _, (.tail _ (.tail _ (.head _))), d9⟩
  | 5, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.head _)))), d9⟩
  | 6, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))), d9⟩
  | 7, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))), d29⟩
  | 8, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))), d29⟩
  | 9, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))), d9⟩
  | 10, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))), d9⟩
  | 11, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))), d9⟩
  | 12, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))), d9⟩
  | 13, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))), d9⟩
  | 14, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))), d29⟩
  | 15, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))), d29⟩
  | 16, _ => ⟨_, _, (.head _), d10⟩
  | 17, _ => ⟨_, _, (.tail _ (.head _)), d10⟩
  | 18, _ => ⟨_, _, (.tail _ (.tail _ (.head _))), d10⟩
  | 19, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))), d29⟩
  | 20, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.head _)))), d10⟩
  | 21, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))), d10⟩
  | 22, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))), d10⟩
  | 23, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))), d10⟩
  | 24, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))), d10⟩
  | 25, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))), d10⟩
  | 26, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))), d10⟩
  | 27, _ => ⟨_, _, (.head _), d11⟩
  | 28, _ => ⟨_, _, (.head _), d30⟩
  | 29, _ => ⟨_, _, (.tail _ (.head _)), d11⟩
  | 30, _ => ⟨_, _, (.tail _ (.tail _ (.head _))), d11⟩
  | _ + 31, h => absurd h (by omega)
theorem dg4 : ∀ o, o < 31 → DC.Dg E (124 + o)
  | 0, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.head _)))), d11⟩
  | 1, _ => ⟨_, _, (.tail _ (.head _)), d30⟩
  | 2, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))), d11⟩
  | 3, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))), d11⟩
  | 4, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))), d11⟩
  | 5, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))), d11⟩
  | 6, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))), d11⟩
  | 7, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))), d11⟩
  | 8, _ => ⟨_, _, (.head _), d12⟩
  | 9, _ => ⟨_, _, (.tail _ (.tail _ (.head _))), d30⟩
  | 10, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.head _)))), d30⟩
  | 11, _ => ⟨_, _, (.tail _ (.head _)), d12⟩
  | 12, _ => ⟨_, _, (.tail _ (.tail _ (.head _))), d12⟩
  | 13, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.head _)))), d12⟩
  | 14, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))), d12⟩
  | 15, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))), d12⟩
  | 16, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))), d12⟩
  | 17, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))), d12⟩
  | 18, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))), d12⟩
  | 19, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))), d12⟩
  | 20, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))), d30⟩
  | 21, _ => ⟨_, _, (.head _), d13⟩
  | 22, _ => ⟨_, _, (.tail _ (.head _)), d13⟩
  | 23, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))), d30⟩
  | 24, _ => ⟨_, _, (.tail _ (.tail _ (.head _))), d13⟩
  | 25, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.head _)))), d13⟩
  | 26, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))), d13⟩
  | 27, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))), d13⟩
  | 28, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))), d13⟩
  | 29, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))), d13⟩
  | 30, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))), d13⟩
  | _ + 31, h => absurd h (by omega)
theorem dg5 : ∀ o, o < 31 → DC.Dg E (155 + o)
  | 0, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))), d13⟩
  | 1, _ => ⟨_, _, (.head _), d14⟩
  | 2, _ => ⟨_, _, (.tail _ (.head _)), d14⟩
  | 3, _ => ⟨_, _, (.tail _ (.tail _ (.head _))), d14⟩
  | 4, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.head _)))), d14⟩
  | 5, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))), d14⟩
  | 6, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))), d14⟩
  | 7, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))), d14⟩
  | 8, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))), d14⟩
  | 9, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))), d14⟩
  | 10, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))), d14⟩
  | 11, _ => ⟨_, _, (.head _), d15⟩
  | 12, _ => ⟨_, _, (.tail _ (.head _)), d15⟩
  | 13, _ => ⟨_, _, (.tail _ (.tail _ (.head _))), d15⟩
  | 14, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.head _)))), d15⟩
  | 15, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))), d15⟩
  | 16, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))), d15⟩
  | 17, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))), d15⟩
  | 18, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))), d15⟩
  | 19, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))), d15⟩
  | 20, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))), d15⟩
  | 21, _ => ⟨_, _, (.head _), d16⟩
  | 22, _ => ⟨_, _, (.tail _ (.head _)), d16⟩
  | 23, _ => ⟨_, _, (.tail _ (.tail _ (.head _))), d16⟩
  | 24, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.head _)))), d16⟩
  | 25, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))), d16⟩
  | 26, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))), d16⟩
  | 27, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))), d16⟩
  | 28, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))), d16⟩
  | 29, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))), d16⟩
  | 30, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))), d30⟩
  | _ + 31, h => absurd h (by omega)
theorem dg6 : ∀ o, o < 31 → DC.Dg E (186 + o)
  | 0, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))), d16⟩
  | 1, _ => ⟨_, _, (.head _), d17⟩
  | 2, _ => ⟨_, _, (.tail _ (.head _)), d17⟩
  | 3, _ => ⟨_, _, (.tail _ (.tail _ (.head _))), d17⟩
  | 4, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.head _)))), d17⟩
  | 5, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))), d17⟩
  | 6, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))), d17⟩
  | 7, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))), d30⟩
  | 8, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))), d30⟩
  | 9, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))), d17⟩
  | 10, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))), d17⟩
  | 11, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))), d17⟩
  | 12, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))), d17⟩
  | 13, _ => ⟨_, _, (.head _), d18⟩
  | 14, _ => ⟨_, _, (.tail _ (.head _)), d18⟩
  | 15, _ => ⟨_, _, (.tail _ (.tail _ (.head _))), d18⟩
  | 16, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.head _)))), d18⟩
  | 17, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))), d18⟩
  | 18, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))), d18⟩
  | 19, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))), d18⟩
  | 20, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))), d18⟩
  | 21, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))), d18⟩
  | 22, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))), d18⟩
  | 23, _ => ⟨_, _, (.head _), d19⟩
  | 24, _ => ⟨_, _, (.tail _ (.head _)), d19⟩
  | 25, _ => ⟨_, _, (.tail _ (.tail _ (.head _))), d19⟩
  | 26, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.head _)))), d19⟩
  | 27, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))), d19⟩
  | 28, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))), d19⟩
  | 29, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))), d19⟩
  | 30, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))), d19⟩
  | _ + 31, h => absurd h (by omega)
theorem dg7 : ∀ o, o < 31 → DC.Dg E (217 + o)
  | 0, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))), d19⟩
  | 1, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))), d19⟩
  | 2, _ => ⟨_, _, (.head _), d20⟩
  | 3, _ => ⟨_, _, (.tail _ (.head _)), d20⟩
  | 4, _ => ⟨_, _, (.tail _ (.tail _ (.head _))), d20⟩
  | 5, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.head _)))), d20⟩
  | 6, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))), d20⟩
  | 7, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))), d20⟩
  | 8, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))), d20⟩
  | 9, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))), d20⟩
  | 10, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))), d20⟩
  | 11, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))), d20⟩
  | 12, _ => ⟨_, _, (.head _), d21⟩
  | 13, _ => ⟨_, _, (.tail _ (.head _)), d21⟩
  | 14, _ => ⟨_, _, (.tail _ (.tail _ (.head _))), d21⟩
  | 15, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.head _)))), d21⟩
  | 16, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))), d21⟩
  | 17, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))), d21⟩
  | 18, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))), d30⟩
  | 19, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))), d21⟩
  | 20, _ => ⟨_, _, (.head _), d31⟩
  | 21, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))), d21⟩
  | 22, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))), d21⟩
  | 23, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))), d21⟩
  | 24, _ => ⟨_, _, (.head _), d22⟩
  | 25, _ => ⟨_, _, (.tail _ (.head _)), d22⟩
  | 26, _ => ⟨_, _, (.tail _ (.tail _ (.head _))), d22⟩
  | 27, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.head _)))), d22⟩
  | 28, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))), d22⟩
  | 29, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))), d22⟩
  | 30, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))), d22⟩
  | _ + 31, h => absurd h (by omega)
theorem dg8 : ∀ o, o < 31 → DC.Dg E (248 + o)
  | 0, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))), d22⟩
  | 1, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))), d22⟩
  | 2, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))), d22⟩
  | 3, _ => ⟨_, _, (.tail _ (.head _)), d31⟩
  | 4, _ => ⟨_, _, (.tail _ (.tail _ (.head _))), d31⟩
  | 5, _ => ⟨_, _, (.head _), d23⟩
  | 6, _ => ⟨_, _, (.tail _ (.head _)), d23⟩
  | 7, _ => ⟨_, _, (.tail _ (.tail _ (.head _))), d23⟩
  | 8, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.head _)))), d23⟩
  | 9, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))), d23⟩
  | 10, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.head _)))), d31⟩
  | 11, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))), d31⟩
  | 12, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))), d23⟩
  | 13, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))), d23⟩
  | 14, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))), d23⟩
  | 15, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))), d31⟩
  | 16, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))), d23⟩
  | 17, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))), d23⟩
  | 18, _ => ⟨_, _, (.head _), d24⟩
  | 19, _ => ⟨_, _, (.tail _ (.head _)), d24⟩
  | 20, _ => ⟨_, _, (.tail _ (.tail _ (.head _))), d24⟩
  | 21, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.head _)))), d24⟩
  | 22, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))), d24⟩
  | 23, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))), d24⟩
  | 24, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))), d31⟩
  | 25, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))), d24⟩
  | 26, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))), d24⟩
  | 27, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))), d24⟩
  | 28, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))), d31⟩
  | 29, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))), d24⟩
  | 30, _ => ⟨_, _, (.head _), d25⟩
  | _ + 31, h => absurd h (by omega)
theorem dg9 : ∀ o, o < 31 → DC.Dg E (279 + o)
  | 0, _ => ⟨_, _, (.tail _ (.head _)), d25⟩
  | 1, _ => ⟨_, _, (.tail _ (.tail _ (.head _))), d25⟩
  | 2, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.head _)))), d25⟩
  | 3, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))), d25⟩
  | 4, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))), d25⟩
  | 5, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))), d31⟩
  | 6, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))), d31⟩
  | 7, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))), d25⟩
  | 8, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))), d25⟩
  | 9, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))), d25⟩
  | 10, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))), d25⟩
  | 11, _ => ⟨_, _, (.head _), d26⟩
  | 12, _ => ⟨_, _, (.tail _ (.head _)), d26⟩
  | 13, _ => ⟨_, _, (.tail _ (.tail _ (.head _))), d26⟩
  | 14, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.head _)))), d26⟩
  | 15, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))), d26⟩
  | 16, _ => ⟨_, _, (.head _), d32⟩
  | 17, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))), d26⟩
  | 18, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))), d26⟩
  | 19, _ => ⟨_, _, (.tail _ (.head _)), d32⟩
  | 20, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))), d26⟩
  | 21, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))), d26⟩
  | 22, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))), d26⟩
  | 23, _ => ⟨_, _, (.head _), d27⟩
  | 24, _ => ⟨_, _, (.tail _ (.head _)), d27⟩
  | 25, _ => ⟨_, _, (.tail _ (.tail _ (.head _))), d27⟩
  | 26, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.head _)))), d27⟩
  | 27, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))), d27⟩
  | 28, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))), d27⟩
  | 29, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))), d27⟩
  | 30, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))), d27⟩
  | _ + 31, h => absurd h (by omega)
theorem dg10 : ∀ o, o < 5 → DC.Dg E (310 + o)
  | 0, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))), d27⟩
  | 1, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))), d27⟩
  | 2, _ => ⟨_, _, (.head _), d28⟩
  | 3, _ => ⟨_, _, (.tail _ (.tail _ (.head _))), d32⟩
  | 4, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.head _)))), d32⟩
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
theorem bad17_0 : ∀ o, o < 31 → E.Bad 17 274 (32, 1, 452545033) (0 + o)
  | 0, _ => b17_0
  | 1, _ => b17_1
  | 2, _ => b17_2
  | 3, _ => b17_3
  | 4, _ => b17_4
  | 5, _ => b17_5
  | 6, _ => b17_6
  | 7, _ => b17_7
  | 8, _ => b17_8
  | 9, _ => b17_9
  | 10, _ => b17_10
  | 11, _ => b17_11
  | 12, _ => b17_12
  | 13, _ => b17_13
  | 14, _ => b17_14
  | 15, _ => b17_15
  | 16, _ => b17_16
  | 17, _ => b17_17
  | 18, _ => b17_18
  | 19, _ => b17_19
  | 20, _ => b17_20
  | 21, _ => b17_21
  | 22, _ => b17_22
  | 23, _ => b17_23
  | 24, _ => b17_24
  | 25, _ => b17_25
  | 26, _ => b17_26
  | 27, _ => b17_27
  | 28, _ => b17_28
  | 29, _ => b17_29
  | 30, _ => b17_30
  | _ + 31, h => absurd h (by omega)
theorem bad17_1 : ∀ o, o < 31 → E.Bad 17 274 (32, 1, 452545033) (31 + o)
  | 0, _ => b17_31
  | 1, _ => b17_32
  | 2, _ => b17_33
  | 3, _ => DC.bad_dead geo8 facts cap optIn d29 (.head _) (.head _) (by decide +kernel) (by decide +kernel)
  | 4, _ => b17_35
  | 5, _ => b17_36
  | 6, _ => b17_37
  | 7, _ => b17_38
  | 8, _ => b17_39
  | 9, _ => b17_40
  | 10, _ => b17_41
  | 11, _ => DC.bad_dead geo8 facts cap optIn d29 (.tail _ (.head _)) (.head _) (by decide +kernel) (by decide +kernel)
  | 12, _ => DC.bad_dead geo8 facts cap optIn d29 (.tail _ (.tail _ (.head _))) (.head _) (by decide +kernel) (by decide +kernel)
  | 13, _ => b17_44
  | 14, _ => b17_45
  | 15, _ => b17_46
  | 16, _ => b17_47
  | 17, _ => b17_48
  | 18, _ => b17_49
  | 19, _ => b17_50
  | 20, _ => b17_51
  | 21, _ => b17_52
  | 22, _ => b17_53
  | 23, _ => b17_54
  | 24, _ => b17_55
  | 25, _ => b17_56
  | 26, _ => b17_57
  | 27, _ => b17_58
  | 28, _ => b17_59
  | 29, _ => b17_60
  | 30, _ => b17_61
  | _ + 31, h => absurd h (by omega)
theorem bad17_2 : ∀ o, o < 31 → E.Bad 17 274 (32, 1, 452545033) (62 + o)
  | 0, _ => b17_62
  | 1, _ => b17_63
  | 2, _ => b17_64
  | 3, _ => b17_65
  | 4, _ => b17_66
  | 5, _ => b17_67
  | 6, _ => b17_68
  | 7, _ => b17_69
  | 8, _ => b17_70
  | 9, _ => b17_71
  | 10, _ => b17_72
  | 11, _ => b17_73
  | 12, _ => b17_74
  | 13, _ => b17_75
  | 14, _ => b17_76
  | 15, _ => b17_77
  | 16, _ => b17_78
  | 17, _ => b17_79
  | 18, _ => b17_80
  | 19, _ => b17_81
  | 20, _ => b17_82
  | 21, _ => b17_83
  | 22, _ => DC.bad_dead geo8 facts cap optIn d29 (.tail _ (.tail _ (.tail _ (.head _)))) (.head _) (by decide +kernel) (by decide +kernel)
  | 23, _ => b17_85
  | 24, _ => DC.bad_dead geo8 facts cap optIn d29 (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.head _) (by decide +kernel) (by decide +kernel)
  | 25, _ => b17_87
  | 26, _ => b17_88
  | 27, _ => b17_89
  | 28, _ => b17_90
  | 29, _ => b17_91
  | 30, _ => b17_92
  | _ + 31, h => absurd h (by omega)
theorem bad17_3 : ∀ o, o < 31 → E.Bad 17 274 (32, 1, 452545033) (93 + o)
  | 0, _ => b17_93
  | 1, _ => b17_94
  | 2, _ => b17_95
  | 3, _ => b17_96
  | 4, _ => b17_97
  | 5, _ => b17_98
  | 6, _ => b17_99
  | 7, _ => DC.bad_dead geo8 facts cap optIn d29 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.head _) (by decide +kernel) (by decide +kernel)
  | 8, _ => DC.bad_dead geo8 facts cap optIn d29 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.head _) (by decide +kernel) (by decide +kernel)
  | 9, _ => b17_102
  | 10, _ => b17_103
  | 11, _ => b17_104
  | 12, _ => b17_105
  | 13, _ => b17_106
  | 14, _ => DC.bad_dead geo8 facts cap optIn d29 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.head _) (by decide +kernel) (by decide +kernel)
  | 15, _ => DC.bad_dead geo8 facts cap optIn d29 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.head _) (by decide +kernel) (by decide +kernel)
  | 16, _ => b17_109
  | 17, _ => b17_110
  | 18, _ => b17_111
  | 19, _ => DC.bad_dead geo8 facts cap optIn d29 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.head _) (by decide +kernel) (by decide +kernel)
  | 20, _ => b17_113
  | 21, _ => b17_114
  | 22, _ => b17_115
  | 23, _ => b17_116
  | 24, _ => b17_117
  | 25, _ => b17_118
  | 26, _ => b17_119
  | 27, _ => b17_120
  | 28, _ => DC.bad_dead geo8 facts cap optIn d30 (.head _) (.head _) (by decide +kernel) (by decide +kernel)
  | 29, _ => b17_122
  | 30, _ => b17_123
  | _ + 31, h => absurd h (by omega)
theorem bad17_4 : ∀ o, o < 31 → E.Bad 17 274 (32, 1, 452545033) (124 + o)
  | 0, _ => b17_124
  | 1, _ => DC.bad_dead geo8 facts cap optIn d30 (.tail _ (.head _)) (.head _) (by decide +kernel) (by decide +kernel)
  | 2, _ => b17_126
  | 3, _ => b17_127
  | 4, _ => b17_128
  | 5, _ => b17_129
  | 6, _ => b17_130
  | 7, _ => b17_131
  | 8, _ => b17_132
  | 9, _ => DC.bad_dead geo8 facts cap optIn d30 (.tail _ (.tail _ (.head _))) (.head _) (by decide +kernel) (by decide +kernel)
  | 10, _ => DC.bad_dead geo8 facts cap optIn d30 (.tail _ (.tail _ (.tail _ (.head _)))) (.head _) (by decide +kernel) (by decide +kernel)
  | 11, _ => b17_135
  | 12, _ => b17_136
  | 13, _ => b17_137
  | 14, _ => b17_138
  | 15, _ => b17_139
  | 16, _ => b17_140
  | 17, _ => b17_141
  | 18, _ => b17_142
  | 19, _ => b17_143
  | 20, _ => DC.bad_dead geo8 facts cap optIn d30 (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.head _) (by decide +kernel) (by decide +kernel)
  | 21, _ => b17_145
  | 22, _ => b17_146
  | 23, _ => DC.bad_dead geo8 facts cap optIn d30 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.head _) (by decide +kernel) (by decide +kernel)
  | 24, _ => b17_148
  | 25, _ => b17_149
  | 26, _ => b17_150
  | 27, _ => b17_151
  | 28, _ => b17_152
  | 29, _ => b17_153
  | 30, _ => b17_154
  | _ + 31, h => absurd h (by omega)
theorem bad17_5 : ∀ o, o < 31 → E.Bad 17 274 (32, 1, 452545033) (155 + o)
  | 0, _ => b17_155
  | 1, _ => b17_156
  | 2, _ => b17_157
  | 3, _ => b17_158
  | 4, _ => b17_159
  | 5, _ => b17_160
  | 6, _ => b17_161
  | 7, _ => b17_162
  | 8, _ => b17_163
  | 9, _ => b17_164
  | 10, _ => b17_165
  | 11, _ => b17_166
  | 12, _ => b17_167
  | 13, _ => b17_168
  | 14, _ => b17_169
  | 15, _ => b17_170
  | 16, _ => b17_171
  | 17, _ => b17_172
  | 18, _ => b17_173
  | 19, _ => b17_174
  | 20, _ => b17_175
  | 21, _ => b17_176
  | 22, _ => b17_177
  | 23, _ => b17_178
  | 24, _ => b17_179
  | 25, _ => b17_180
  | 26, _ => b17_181
  | 27, _ => b17_182
  | 28, _ => b17_183
  | 29, _ => b17_184
  | 30, _ => DC.bad_dead geo8 facts cap optIn d30 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.head _) (by decide +kernel) (by decide +kernel)
  | _ + 31, h => absurd h (by omega)
theorem bad17_6 : ∀ o, o < 31 → E.Bad 17 274 (32, 1, 452545033) (186 + o)
  | 0, _ => b17_186
  | 1, _ => b17_187
  | 2, _ => b17_188
  | 3, _ => b17_189
  | 4, _ => b17_190
  | 5, _ => b17_191
  | 6, _ => b17_192
  | 7, _ => DC.bad_dead geo8 facts cap optIn d30 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.head _) (by decide +kernel) (by decide +kernel)
  | 8, _ => DC.bad_dead geo8 facts cap optIn d30 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.head _) (by decide +kernel) (by decide +kernel)
  | 9, _ => b17_195
  | 10, _ => b17_196
  | 11, _ => b17_197
  | 12, _ => b17_198
  | 13, _ => b17_199
  | 14, _ => b17_200
  | 15, _ => b17_201
  | 16, _ => b17_202
  | 17, _ => b17_203
  | 18, _ => b17_204
  | 19, _ => b17_205
  | 20, _ => b17_206
  | 21, _ => b17_207
  | 22, _ => b17_208
  | 23, _ => b17_209
  | 24, _ => b17_210
  | 25, _ => b17_211
  | 26, _ => b17_212
  | 27, _ => b17_213
  | 28, _ => b17_214
  | 29, _ => b17_215
  | 30, _ => b17_216
  | _ + 31, h => absurd h (by omega)
theorem bad17_7 : ∀ o, o < 31 → E.Bad 17 274 (32, 1, 452545033) (217 + o)
  | 0, _ => b17_217
  | 1, _ => b17_218
  | 2, _ => b17_219
  | 3, _ => b17_220
  | 4, _ => b17_221
  | 5, _ => b17_222
  | 6, _ => b17_223
  | 7, _ => b17_224
  | 8, _ => b17_225
  | 9, _ => b17_226
  | 10, _ => b17_227
  | 11, _ => b17_228
  | 12, _ => b17_229
  | 13, _ => b17_230
  | 14, _ => b17_231
  | 15, _ => b17_232
  | 16, _ => b17_233
  | 17, _ => b17_234
  | 18, _ => DC.bad_dead geo8 facts cap optIn d30 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.head _) (by decide +kernel) (by decide +kernel)
  | 19, _ => b17_236
  | 20, _ => DC.bad_dead geo8 facts cap optIn d31 (.head _) (.head _) (by decide +kernel) (by decide +kernel)
  | 21, _ => b17_238
  | 22, _ => b17_239
  | 23, _ => b17_240
  | 24, _ => b17_241
  | 25, _ => b17_242
  | 26, _ => b17_243
  | 27, _ => b17_244
  | 28, _ => b17_245
  | 29, _ => b17_246
  | 30, _ => b17_247
  | _ + 31, h => absurd h (by omega)
theorem bad17_8 : ∀ o, o < 31 → E.Bad 17 274 (32, 1, 452545033) (248 + o)
  | 0, _ => b17_248
  | 1, _ => b17_249
  | 2, _ => b17_250
  | 3, _ => DC.bad_dead geo8 facts cap optIn d31 (.tail _ (.head _)) (.head _) (by decide +kernel) (by decide +kernel)
  | 4, _ => DC.bad_dead geo8 facts cap optIn d31 (.tail _ (.tail _ (.head _))) (.head _) (by decide +kernel) (by decide +kernel)
  | 5, _ => b17_253
  | 6, _ => b17_254
  | 7, _ => b17_255
  | 8, _ => b17_256
  | 9, _ => b17_257
  | 10, _ => DC.bad_dead geo8 facts cap optIn d31 (.tail _ (.tail _ (.tail _ (.head _)))) (.head _) (by decide +kernel) (by decide +kernel)
  | 11, _ => DC.bad_dead geo8 facts cap optIn d31 (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.head _) (by decide +kernel) (by decide +kernel)
  | 12, _ => b17_260
  | 13, _ => b17_261
  | 14, _ => b17_262
  | 15, _ => DC.bad_dead geo8 facts cap optIn d31 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.head _) (by decide +kernel) (by decide +kernel)
  | 16, _ => b17_264
  | 17, _ => b17_265
  | 18, _ => b17_266
  | 19, _ => b17_267
  | 20, _ => b17_268
  | 21, _ => b17_269
  | 22, _ => b17_270
  | 23, _ => b17_271
  | 24, _ => DC.bad_dead geo8 facts cap optIn d31 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.head _) (by decide +kernel) (by decide +kernel)
  | 25, _ => b17_273
  | 26, _ => b17_274
  | 27, _ => b17_275
  | 28, _ => DC.bad_dead geo8 facts cap optIn d31 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.head _) (by decide +kernel) (by decide +kernel)
  | 29, _ => b17_277
  | 30, _ => b17_278
  | _ + 31, h => absurd h (by omega)
theorem bad17_9 : ∀ o, o < 31 → E.Bad 17 274 (32, 1, 452545033) (279 + o)
  | 0, _ => b17_279
  | 1, _ => b17_280
  | 2, _ => b17_281
  | 3, _ => b17_282
  | 4, _ => b17_283
  | 5, _ => DC.bad_dead geo8 facts cap optIn d31 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.head _) (by decide +kernel) (by decide +kernel)
  | 6, _ => DC.bad_dead geo8 facts cap optIn d31 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.head _) (by decide +kernel) (by decide +kernel)
  | 7, _ => b17_286
  | 8, _ => b17_287
  | 9, _ => b17_288
  | 10, _ => b17_289
  | 11, _ => b17_290
  | 12, _ => b17_291
  | 13, _ => b17_292
  | 14, _ => b17_293
  | 15, _ => b17_294
  | 16, _ => DC.bad_dead geo8 facts cap optIn d32 (.head _) (.head _) (by decide +kernel) (by decide +kernel)
  | 17, _ => b17_296
  | 18, _ => b17_297
  | 19, _ => DC.bad_dead geo8 facts cap optIn d32 (.tail _ (.head _)) (.head _) (by decide +kernel) (by decide +kernel)
  | 20, _ => b17_299
  | 21, _ => b17_300
  | 22, _ => b17_301
  | 23, _ => b17_302
  | 24, _ => b17_303
  | 25, _ => b17_304
  | 26, _ => b17_305
  | 27, _ => b17_306
  | 28, _ => b17_307
  | 29, _ => b17_308
  | 30, _ => b17_309
  | _ + 31, h => absurd h (by omega)
theorem bad17_10 : ∀ o, o < 5 → E.Bad 17 274 (32, 1, 452545033) (310 + o)
  | 0, _ => b17_310
  | 1, _ => b17_311
  | 2, _ => b17_312
  | 3, _ => DC.bad_dead geo8 facts cap optIn d32 (.tail _ (.tail _ (.head _))) (.head _) (by decide +kernel) (by decide +kernel)
  | 4, _ => DC.bad_dead geo8 facts cap optIn d32 (.tail _ (.tail _ (.tail _ (.head _)))) (.head _) (by decide +kernel) (by decide +kernel)
  | _ + 5, h => absurd h (by omega)
theorem bad17 (o : Nat) (h : o < E.Q) : E.Bad 17 274 (32, 1, 452545033) o := by
  have h : o < 315 := h
  by_cases h0 : o < 31
  · have := bad17_0 (o - 0) (by omega); rwa [show 0 + (o - 0) = o by omega] at this
  by_cases h1 : o < 62
  · have := bad17_1 (o - 31) (by omega); rwa [show 31 + (o - 31) = o by omega] at this
  by_cases h2 : o < 93
  · have := bad17_2 (o - 62) (by omega); rwa [show 62 + (o - 62) = o by omega] at this
  by_cases h3 : o < 124
  · have := bad17_3 (o - 93) (by omega); rwa [show 93 + (o - 93) = o by omega] at this
  by_cases h4 : o < 155
  · have := bad17_4 (o - 124) (by omega); rwa [show 124 + (o - 124) = o by omega] at this
  by_cases h5 : o < 186
  · have := bad17_5 (o - 155) (by omega); rwa [show 155 + (o - 155) = o by omega] at this
  by_cases h6 : o < 217
  · have := bad17_6 (o - 186) (by omega); rwa [show 186 + (o - 186) = o by omega] at this
  by_cases h7 : o < 248
  · have := bad17_7 (o - 217) (by omega); rwa [show 217 + (o - 217) = o by omega] at this
  by_cases h8 : o < 279
  · have := bad17_8 (o - 248) (by omega); rwa [show 248 + (o - 248) = o by omega] at this
  by_cases h9 : o < 310
  · have := bad17_9 (o - 279) (by omega); rwa [show 279 + (o - 279) = o by omega] at this
  by_cases h10 : o < 315
  · have := bad17_10 (o - 310) (by omega); rwa [show 310 + (o - 310) = o by omega] at this
  omega
/-- lists of 17 types -/
theorem low17 (T : List (Ty 8)) (hT : MissL opt T) (hD : ∀ y, y ∈ T → E.In (code 8 (rel y))) (hl : T.length = 17) : 274 < pairs (fun x y => (Ty.co x y : Int)) T :=
  DC.stage geo8 facts cap clu cov diag (n := 17) (s0 := (32, 1, 452545033)) (by decide +kernel) (by decide) bad17 T hT hD hl
end BookCrossing.K8.Small1.E17
