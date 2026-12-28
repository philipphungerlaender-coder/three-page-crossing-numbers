import BookCrossing.K8.Small.E35.Dead0
import BookCrossing.K8.Small.E35.Dead1
import BookCrossing.K8.Small.E35.Dead2
import BookCrossing.K8.Small.E35.Dead3
import BookCrossing.K8.Small.E35.Dead4
import BookCrossing.K8.Small.E35.Dead5
import BookCrossing.K8.Small.E35.L35_0
import BookCrossing.K8.Small.E35.L35_1
import BookCrossing.K8.Small.E35.L35_2
import BookCrossing.K8.Small.E35.L35_3
import BookCrossing.K8.Small.E35.L35_4
import BookCrossing.K8.Small.E35.L35_5
import BookCrossing.K8.Small.E35.L35_6
import BookCrossing.K8.Small.E35.L35_7
import BookCrossing.K8.Small.E35.L35_8
import BookCrossing.K8.Small.E35.L35_9
import BookCrossing.K8.Small.E35.L35_10
import BookCrossing.K8.Small.E35.L35_11
import BookCrossing.K8.Small.E35.L35_12
import BookCrossing.K8.Small.E35.L35_13
import BookCrossing.K8.Small.E35.L35_14
import BookCrossing.K8.Small.E35.L35_15
import BookCrossing.K8.Small.E35.L35_16
import BookCrossing.K8.Small.E35.L35_17
import BookCrossing.K8.Small.E35.L35_18
import BookCrossing.K8.Small.E35.L35_19
import BookCrossing.K8.Small.E35.L35_20
import BookCrossing.K8.Small.E35.L35_21
import BookCrossing.K8.Small.E35.L35_22
import BookCrossing.K8.Small.E35.L35_23
import BookCrossing.K8.Small.E35.L35_24
import BookCrossing.K8.Small.E35.L35_25
import BookCrossing.K8.Small.E35.L35_26
import BookCrossing.K8.Small.E35.L35_27
import BookCrossing.K8.Small.E35.L35_28
import BookCrossing.K8.Small.E35.L35_29
import BookCrossing.K8.Small.E35.L35_30
import BookCrossing.K8.Small.E35.L35_31
import BookCrossing.K8.Small.E35.L35_32
import BookCrossing.K8.Small.E35.L35_33
import BookCrossing.K8.Small.E35.L35_34
import BookCrossing.K8.Small.E35.L35_35
import BookCrossing.K8.Small.E35.L35_36
import BookCrossing.K8.Small.E35.Live35_0
import BookCrossing.K8.Small.E35.Live35_1
import BookCrossing.K8.Small.E35.Live35_2
import BookCrossing.K8.Small.E35.Live35_3
import BookCrossing.K8.Small.E35.Live35_4
import BookCrossing.K8.Small.E35.Live35_5
import BookCrossing.K8.Small.E35.Live35_6
import BookCrossing.K8.Small.E35.Live35_7
import BookCrossing.K8.Small.E35.Live35_8
import BookCrossing.K8.Small.E35.Live35_9
import BookCrossing.K8.Small.E35.Live35_10
import BookCrossing.K8.Small.E35.Live35_11
import BookCrossing.K8.Small.E35.Live35_12
import BookCrossing.K8.Small.E35.Bad35_0
import BookCrossing.K8.Small.E35.Bad35_1
import BookCrossing.K8.Small.E35.Bad35_2
import BookCrossing.K8.Small.E35.Bad35_3
/-! Lower bounds for lists of 33, 34, 35 types whose page functions belong to the set. -/
namespace BookCrossing.K8.Small.E35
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
  | 8, _ => ⟨_, _, (.head _), d7⟩
  | 9, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))), d0⟩
  | 10, _ => ⟨_, _, (.tail _ (.head _)), d7⟩
  | 11, _ => ⟨_, _, (.tail _ (.tail _ (.head _))), d7⟩
  | 12, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))), d0⟩
  | 13, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.head _)))), d7⟩
  | 14, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))), d7⟩
  | 15, _ => ⟨_, _, (.head _), d1⟩
  | 16, _ => ⟨_, _, (.tail _ (.head _)), d1⟩
  | 17, _ => ⟨_, _, (.tail _ (.tail _ (.head _))), d1⟩
  | 18, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.head _)))), d1⟩
  | 19, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))), d7⟩
  | 20, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))), d7⟩
  | 21, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))), d7⟩
  | 22, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))), d1⟩
  | 23, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))), d1⟩
  | 24, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))), d7⟩
  | 25, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))), d1⟩
  | 26, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))), d7⟩
  | 27, _ => ⟨_, _, (.head _), d8⟩
  | 28, _ => ⟨_, _, (.tail _ (.head _)), d8⟩
  | 29, _ => ⟨_, _, (.tail _ (.tail _ (.head _))), d8⟩
  | 30, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))), d1⟩
  | _ + 31, h => absurd h (by omega)
theorem dg1 : ∀ o, o < 31 → DC.Dg E (31 + o)
  | 0, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.head _)))), d8⟩
  | 1, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))), d8⟩
  | 2, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))), d1⟩
  | 3, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))), d8⟩
  | 4, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))), d8⟩
  | 5, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))), d8⟩
  | 6, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))), d8⟩
  | 7, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))), d8⟩
  | 8, _ => ⟨_, _, (.head _), d9⟩
  | 9, _ => ⟨_, _, (.tail _ (.head _)), d9⟩
  | 10, _ => ⟨_, _, (.tail _ (.tail _ (.head _))), d9⟩
  | 11, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))), d1⟩
  | 12, _ => ⟨_, _, (.head _), d2⟩
  | 13, _ => ⟨_, _, (.tail _ (.head _)), d2⟩
  | 14, _ => ⟨_, _, (.tail _ (.tail _ (.head _))), d2⟩
  | 15, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.head _)))), d9⟩
  | 16, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))), d9⟩
  | 17, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))), d9⟩
  | 18, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.head _)))), d2⟩
  | 19, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))), d2⟩
  | 20, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))), d9⟩
  | 21, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))), d2⟩
  | 22, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))), d9⟩
  | 23, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))), d9⟩
  | 24, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))), d9⟩
  | 25, _ => ⟨_, _, (.head _), d10⟩
  | 26, _ => ⟨_, _, (.tail _ (.head _)), d10⟩
  | 27, _ => ⟨_, _, (.tail _ (.tail _ (.head _))), d10⟩
  | 28, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.head _)))), d10⟩
  | 29, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))), d10⟩
  | 30, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))), d10⟩
  | _ + 31, h => absurd h (by omega)
theorem dg2 : ∀ o, o < 31 → DC.Dg E (62 + o)
  | 0, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))), d10⟩
  | 1, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))), d10⟩
  | 2, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))), d10⟩
  | 3, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))), d10⟩
  | 4, _ => ⟨_, _, (.head _), d11⟩
  | 5, _ => ⟨_, _, (.tail _ (.head _)), d11⟩
  | 6, _ => ⟨_, _, (.tail _ (.tail _ (.head _))), d11⟩
  | 7, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.head _)))), d11⟩
  | 8, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))), d11⟩
  | 9, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))), d11⟩
  | 10, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))), d11⟩
  | 11, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))), d11⟩
  | 12, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))), d11⟩
  | 13, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))), d11⟩
  | 14, _ => ⟨_, _, (.head _), d12⟩
  | 15, _ => ⟨_, _, (.tail _ (.head _)), d12⟩
  | 16, _ => ⟨_, _, (.tail _ (.tail _ (.head _))), d12⟩
  | 17, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))), d2⟩
  | 18, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.head _)))), d12⟩
  | 19, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))), d12⟩
  | 20, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))), d12⟩
  | 21, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))), d12⟩
  | 22, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))), d12⟩
  | 23, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))), d12⟩
  | 24, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))), d2⟩
  | 25, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))), d12⟩
  | 26, _ => ⟨_, _, (.head _), d13⟩
  | 27, _ => ⟨_, _, (.tail _ (.head _)), d13⟩
  | 28, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))), d2⟩
  | 29, _ => ⟨_, _, (.tail _ (.tail _ (.head _))), d13⟩
  | 30, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.head _)))), d13⟩
  | _ + 31, h => absurd h (by omega)
theorem dg3 : ∀ o, o < 31 → DC.Dg E (93 + o)
  | 0, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))), d13⟩
  | 1, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))), d13⟩
  | 2, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))), d13⟩
  | 3, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))), d13⟩
  | 4, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))), d13⟩
  | 5, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))), d13⟩
  | 6, _ => ⟨_, _, (.head _), d14⟩
  | 7, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))), d2⟩
  | 8, _ => ⟨_, _, (.tail _ (.head _)), d14⟩
  | 9, _ => ⟨_, _, (.tail _ (.tail _ (.head _))), d14⟩
  | 10, _ => ⟨_, _, (.head _), d3⟩
  | 11, _ => ⟨_, _, (.tail _ (.head _)), d3⟩
  | 12, _ => ⟨_, _, (.tail _ (.tail _ (.head _))), d3⟩
  | 13, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.head _)))), d3⟩
  | 14, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))), d3⟩
  | 15, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))), d3⟩
  | 16, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))), d3⟩
  | 17, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))), d3⟩
  | 18, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.head _)))), d14⟩
  | 19, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))), d3⟩
  | 20, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))), d14⟩
  | 21, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))), d14⟩
  | 22, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))), d3⟩
  | 23, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))), d14⟩
  | 24, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))), d14⟩
  | 25, _ => ⟨_, _, (.head _), d4⟩
  | 26, _ => ⟨_, _, (.tail _ (.head _)), d4⟩
  | 27, _ => ⟨_, _, (.tail _ (.tail _ (.head _))), d4⟩
  | 28, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.head _)))), d4⟩
  | 29, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))), d14⟩
  | 30, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))), d14⟩
  | _ + 31, h => absurd h (by omega)
theorem dg4 : ∀ o, o < 31 → DC.Dg E (124 + o)
  | 0, _ => ⟨_, _, (.head _), d15⟩
  | 1, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))), d4⟩
  | 2, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))), d4⟩
  | 3, _ => ⟨_, _, (.tail _ (.head _)), d15⟩
  | 4, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))), d4⟩
  | 5, _ => ⟨_, _, (.tail _ (.tail _ (.head _))), d15⟩
  | 6, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.head _)))), d15⟩
  | 7, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))), d15⟩
  | 8, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))), d15⟩
  | 9, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))), d4⟩
  | 10, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))), d15⟩
  | 11, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))), d15⟩
  | 12, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))), d4⟩
  | 13, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))), d15⟩
  | 14, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))), d15⟩
  | 15, _ => ⟨_, _, (.head _), d16⟩
  | 16, _ => ⟨_, _, (.tail _ (.head _)), d16⟩
  | 17, _ => ⟨_, _, (.tail _ (.tail _ (.head _))), d16⟩
  | 18, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.head _)))), d16⟩
  | 19, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))), d16⟩
  | 20, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))), d16⟩
  | 21, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))), d4⟩
  | 22, _ => ⟨_, _, (.head _), d5⟩
  | 23, _ => ⟨_, _, (.tail _ (.head _)), d5⟩
  | 24, _ => ⟨_, _, (.tail _ (.tail _ (.head _))), d5⟩
  | 25, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))), d16⟩
  | 26, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))), d16⟩
  | 27, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))), d16⟩
  | 28, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.head _)))), d5⟩
  | 29, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))), d5⟩
  | 30, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))), d16⟩
  | _ + 31, h => absurd h (by omega)
theorem dg5 : ∀ o, o < 31 → DC.Dg E (155 + o)
  | 0, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))), d5⟩
  | 1, _ => ⟨_, _, (.head _), d17⟩
  | 2, _ => ⟨_, _, (.tail _ (.head _)), d17⟩
  | 3, _ => ⟨_, _, (.tail _ (.tail _ (.head _))), d17⟩
  | 4, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.head _)))), d17⟩
  | 5, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))), d17⟩
  | 6, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))), d17⟩
  | 7, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))), d17⟩
  | 8, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))), d17⟩
  | 9, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))), d17⟩
  | 10, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))), d17⟩
  | 11, _ => ⟨_, _, (.head _), d18⟩
  | 12, _ => ⟨_, _, (.tail _ (.head _)), d18⟩
  | 13, _ => ⟨_, _, (.tail _ (.tail _ (.head _))), d18⟩
  | 14, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.head _)))), d18⟩
  | 15, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))), d18⟩
  | 16, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))), d18⟩
  | 17, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))), d18⟩
  | 18, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))), d18⟩
  | 19, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))), d18⟩
  | 20, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))), d18⟩
  | 21, _ => ⟨_, _, (.head _), d19⟩
  | 22, _ => ⟨_, _, (.tail _ (.head _)), d19⟩
  | 23, _ => ⟨_, _, (.tail _ (.tail _ (.head _))), d19⟩
  | 24, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.head _)))), d19⟩
  | 25, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))), d19⟩
  | 26, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))), d19⟩
  | 27, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))), d5⟩
  | 28, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))), d19⟩
  | 29, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))), d19⟩
  | 30, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))), d19⟩
  | _ + 31, h => absurd h (by omega)
theorem dg6 : ∀ o, o < 31 → DC.Dg E (186 + o)
  | 0, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))), d19⟩
  | 1, _ => ⟨_, _, (.head _), d20⟩
  | 2, _ => ⟨_, _, (.tail _ (.head _)), d20⟩
  | 3, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))), d5⟩
  | 4, _ => ⟨_, _, (.tail _ (.tail _ (.head _))), d20⟩
  | 5, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.head _)))), d20⟩
  | 6, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))), d20⟩
  | 7, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))), d5⟩
  | 8, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))), d20⟩
  | 9, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))), d20⟩
  | 10, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))), d20⟩
  | 11, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))), d20⟩
  | 12, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))), d20⟩
  | 13, _ => ⟨_, _, (.head _), d21⟩
  | 14, _ => ⟨_, _, (.tail _ (.head _)), d21⟩
  | 15, _ => ⟨_, _, (.tail _ (.tail _ (.head _))), d21⟩
  | 16, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.head _)))), d21⟩
  | 17, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))), d5⟩
  | 18, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))), d21⟩
  | 19, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))), d21⟩
  | 20, _ => ⟨_, _, (.head _), d6⟩
  | 21, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))), d21⟩
  | 22, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))), d21⟩
  | 23, _ => ⟨_, _, (.tail _ (.head _)), d6⟩
  | 24, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))), d21⟩
  | 25, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))), d21⟩
  | 26, _ => ⟨_, _, (.head _), d22⟩
  | 27, _ => ⟨_, _, (.tail _ (.tail _ (.head _))), d6⟩
  | 28, _ => ⟨_, _, (.tail _ (.head _)), d22⟩
  | 29, _ => ⟨_, _, (.tail _ (.tail _ (.head _))), d22⟩
  | 30, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.head _)))), d6⟩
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
theorem bad33_0 : ∀ o, o < 31 → E.Bad 33 1153 (64, 1, 501298373) (0 + o)
  | 0, _ => DC.bad_dead geo8 facts cap optIn d0 (.head _) (.head _) (by decide +kernel) (by decide +kernel)
  | 1, _ => DC.bad_dead geo8 facts cap optIn d0 (.tail _ (.head _)) (.head _) (by decide +kernel) (by decide +kernel)
  | 2, _ => DC.bad_dead geo8 facts cap optIn d0 (.tail _ (.tail _ (.head _))) (.head _) (by decide +kernel) (by decide +kernel)
  | 3, _ => DC.bad_dead geo8 facts cap optIn d0 (.tail _ (.tail _ (.tail _ (.head _)))) (.head _) (by decide +kernel) (by decide +kernel)
  | 4, _ => DC.bad_dead geo8 facts cap optIn d0 (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.head _) (by decide +kernel) (by decide +kernel)
  | 5, _ => DC.bad_dead geo8 facts cap optIn d0 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.head _) (by decide +kernel) (by decide +kernel)
  | 6, _ => DC.bad_dead geo8 facts cap optIn d0 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.head _) (by decide +kernel) (by decide +kernel)
  | 7, _ => DC.bad_dead geo8 facts cap optIn d0 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.head _) (by decide +kernel) (by decide +kernel)
  | 8, _ => DC.bad_dead geo8 facts cap optIn d7 (.head _) (.head _) (by decide +kernel) (by decide +kernel)
  | 9, _ => DC.bad_dead geo8 facts cap optIn d0 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.head _) (by decide +kernel) (by decide +kernel)
  | 10, _ => DC.bad_dead geo8 facts cap optIn d7 (.tail _ (.head _)) (.head _) (by decide +kernel) (by decide +kernel)
  | 11, _ => DC.bad_dead geo8 facts cap optIn d7 (.tail _ (.tail _ (.head _))) (.head _) (by decide +kernel) (by decide +kernel)
  | 12, _ => DC.bad_dead geo8 facts cap optIn d0 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.head _) (by decide +kernel) (by decide +kernel)
  | 13, _ => DC.bad_dead geo8 facts cap optIn d7 (.tail _ (.tail _ (.tail _ (.head _)))) (.head _) (by decide +kernel) (by decide +kernel)
  | 14, _ => DC.bad_dead geo8 facts cap optIn d7 (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.head _) (by decide +kernel) (by decide +kernel)
  | 15, _ => DC.bad_dead geo8 facts cap optIn d1 (.head _) (.head _) (by decide +kernel) (by decide +kernel)
  | 16, _ => DC.bad_dead geo8 facts cap optIn d1 (.tail _ (.head _)) (.head _) (by decide +kernel) (by decide +kernel)
  | 17, _ => DC.bad_dead geo8 facts cap optIn d1 (.tail _ (.tail _ (.head _))) (.head _) (by decide +kernel) (by decide +kernel)
  | 18, _ => DC.bad_dead geo8 facts cap optIn d1 (.tail _ (.tail _ (.tail _ (.head _)))) (.head _) (by decide +kernel) (by decide +kernel)
  | 19, _ => DC.bad_dead geo8 facts cap optIn d7 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.head _) (by decide +kernel) (by decide +kernel)
  | 20, _ => DC.bad_dead geo8 facts cap optIn d7 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.head _) (by decide +kernel) (by decide +kernel)
  | 21, _ => DC.bad_dead geo8 facts cap optIn d7 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.head _) (by decide +kernel) (by decide +kernel)
  | 22, _ => DC.bad_dead geo8 facts cap optIn d1 (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.head _) (by decide +kernel) (by decide +kernel)
  | 23, _ => DC.bad_dead geo8 facts cap optIn d1 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.head _) (by decide +kernel) (by decide +kernel)
  | 24, _ => DC.bad_dead geo8 facts cap optIn d7 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.head _) (by decide +kernel) (by decide +kernel)
  | 25, _ => DC.bad_dead geo8 facts cap optIn d1 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.head _) (by decide +kernel) (by decide +kernel)
  | 26, _ => DC.bad_dead geo8 facts cap optIn d7 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.head _) (by decide +kernel) (by decide +kernel)
  | 27, _ => DC.bad_dead geo8 facts cap optIn d8 (.head _) (.head _) (by decide +kernel) (by decide +kernel)
  | 28, _ => DC.bad_dead geo8 facts cap optIn d8 (.tail _ (.head _)) (.head _) (by decide +kernel) (by decide +kernel)
  | 29, _ => DC.bad_dead geo8 facts cap optIn d8 (.tail _ (.tail _ (.head _))) (.head _) (by decide +kernel) (by decide +kernel)
  | 30, _ => DC.bad_dead geo8 facts cap optIn d1 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.head _) (by decide +kernel) (by decide +kernel)
  | _ + 31, h => absurd h (by omega)
theorem bad33_1 : ∀ o, o < 31 → E.Bad 33 1153 (64, 1, 501298373) (31 + o)
  | 0, _ => DC.bad_dead geo8 facts cap optIn d8 (.tail _ (.tail _ (.tail _ (.head _)))) (.head _) (by decide +kernel) (by decide +kernel)
  | 1, _ => DC.bad_dead geo8 facts cap optIn d8 (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.head _) (by decide +kernel) (by decide +kernel)
  | 2, _ => DC.bad_dead geo8 facts cap optIn d1 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.head _) (by decide +kernel) (by decide +kernel)
  | 3, _ => DC.bad_dead geo8 facts cap optIn d8 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.head _) (by decide +kernel) (by decide +kernel)
  | 4, _ => DC.bad_dead geo8 facts cap optIn d8 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.head _) (by decide +kernel) (by decide +kernel)
  | 5, _ => DC.bad_dead geo8 facts cap optIn d8 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.head _) (by decide +kernel) (by decide +kernel)
  | 6, _ => DC.bad_dead geo8 facts cap optIn d8 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.head _) (by decide +kernel) (by decide +kernel)
  | 7, _ => DC.bad_dead geo8 facts cap optIn d8 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.head _) (by decide +kernel) (by decide +kernel)
  | 8, _ => DC.bad_dead geo8 facts cap optIn d9 (.head _) (.head _) (by decide +kernel) (by decide +kernel)
  | 9, _ => DC.bad_dead geo8 facts cap optIn d9 (.tail _ (.head _)) (.head _) (by decide +kernel) (by decide +kernel)
  | 10, _ => DC.bad_dead geo8 facts cap optIn d9 (.tail _ (.tail _ (.head _))) (.head _) (by decide +kernel) (by decide +kernel)
  | 11, _ => DC.bad_dead geo8 facts cap optIn d1 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.head _) (by decide +kernel) (by decide +kernel)
  | 12, _ => DC.bad_dead geo8 facts cap optIn d2 (.head _) (.head _) (by decide +kernel) (by decide +kernel)
  | 13, _ => DC.bad_dead geo8 facts cap optIn d2 (.tail _ (.head _)) (.head _) (by decide +kernel) (by decide +kernel)
  | 14, _ => DC.bad_dead geo8 facts cap optIn d2 (.tail _ (.tail _ (.head _))) (.head _) (by decide +kernel) (by decide +kernel)
  | 15, _ => DC.bad_dead geo8 facts cap optIn d9 (.tail _ (.tail _ (.tail _ (.head _)))) (.head _) (by decide +kernel) (by decide +kernel)
  | 16, _ => DC.bad_dead geo8 facts cap optIn d9 (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.head _) (by decide +kernel) (by decide +kernel)
  | 17, _ => DC.bad_dead geo8 facts cap optIn d9 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.head _) (by decide +kernel) (by decide +kernel)
  | 18, _ => DC.bad_dead geo8 facts cap optIn d2 (.tail _ (.tail _ (.tail _ (.head _)))) (.head _) (by decide +kernel) (by decide +kernel)
  | 19, _ => DC.bad_dead geo8 facts cap optIn d2 (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.head _) (by decide +kernel) (by decide +kernel)
  | 20, _ => DC.bad_dead geo8 facts cap optIn d9 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.head _) (by decide +kernel) (by decide +kernel)
  | 21, _ => DC.bad_dead geo8 facts cap optIn d2 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.head _) (by decide +kernel) (by decide +kernel)
  | 22, _ => DC.bad_dead geo8 facts cap optIn d9 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.head _) (by decide +kernel) (by decide +kernel)
  | 23, _ => DC.bad_dead geo8 facts cap optIn d9 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.head _) (by decide +kernel) (by decide +kernel)
  | 24, _ => DC.bad_dead geo8 facts cap optIn d9 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.head _) (by decide +kernel) (by decide +kernel)
  | 25, _ => DC.bad_dead geo8 facts cap optIn d10 (.head _) (.head _) (by decide +kernel) (by decide +kernel)
  | 26, _ => DC.bad_dead geo8 facts cap optIn d10 (.tail _ (.head _)) (.head _) (by decide +kernel) (by decide +kernel)
  | 27, _ => DC.bad_dead geo8 facts cap optIn d10 (.tail _ (.tail _ (.head _))) (.head _) (by decide +kernel) (by decide +kernel)
  | 28, _ => DC.bad_dead geo8 facts cap optIn d10 (.tail _ (.tail _ (.tail _ (.head _)))) (.head _) (by decide +kernel) (by decide +kernel)
  | 29, _ => DC.bad_dead geo8 facts cap optIn d10 (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.head _) (by decide +kernel) (by decide +kernel)
  | 30, _ => DC.bad_dead geo8 facts cap optIn d10 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.head _) (by decide +kernel) (by decide +kernel)
  | _ + 31, h => absurd h (by omega)
theorem bad33_2 : ∀ o, o < 31 → E.Bad 33 1153 (64, 1, 501298373) (62 + o)
  | 0, _ => DC.bad_dead geo8 facts cap optIn d10 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.head _) (by decide +kernel) (by decide +kernel)
  | 1, _ => DC.bad_dead geo8 facts cap optIn d10 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.head _) (by decide +kernel) (by decide +kernel)
  | 2, _ => DC.bad_dead geo8 facts cap optIn d10 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.head _) (by decide +kernel) (by decide +kernel)
  | 3, _ => DC.bad_dead geo8 facts cap optIn d10 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.head _) (by decide +kernel) (by decide +kernel)
  | 4, _ => DC.bad_dead geo8 facts cap optIn d11 (.head _) (.head _) (by decide +kernel) (by decide +kernel)
  | 5, _ => DC.bad_dead geo8 facts cap optIn d11 (.tail _ (.head _)) (.head _) (by decide +kernel) (by decide +kernel)
  | 6, _ => DC.bad_dead geo8 facts cap optIn d11 (.tail _ (.tail _ (.head _))) (.head _) (by decide +kernel) (by decide +kernel)
  | 7, _ => DC.bad_dead geo8 facts cap optIn d11 (.tail _ (.tail _ (.tail _ (.head _)))) (.head _) (by decide +kernel) (by decide +kernel)
  | 8, _ => DC.bad_dead geo8 facts cap optIn d11 (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.head _) (by decide +kernel) (by decide +kernel)
  | 9, _ => DC.bad_dead geo8 facts cap optIn d11 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.head _) (by decide +kernel) (by decide +kernel)
  | 10, _ => DC.bad_dead geo8 facts cap optIn d11 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.head _) (by decide +kernel) (by decide +kernel)
  | 11, _ => DC.bad_dead geo8 facts cap optIn d11 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.head _) (by decide +kernel) (by decide +kernel)
  | 12, _ => DC.bad_dead geo8 facts cap optIn d11 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.head _) (by decide +kernel) (by decide +kernel)
  | 13, _ => DC.bad_dead geo8 facts cap optIn d11 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.head _) (by decide +kernel) (by decide +kernel)
  | 14, _ => DC.bad_dead geo8 facts cap optIn d12 (.head _) (.head _) (by decide +kernel) (by decide +kernel)
  | 15, _ => DC.bad_dead geo8 facts cap optIn d12 (.tail _ (.head _)) (.head _) (by decide +kernel) (by decide +kernel)
  | 16, _ => DC.bad_dead geo8 facts cap optIn d12 (.tail _ (.tail _ (.head _))) (.head _) (by decide +kernel) (by decide +kernel)
  | 17, _ => DC.bad_dead geo8 facts cap optIn d2 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.head _) (by decide +kernel) (by decide +kernel)
  | 18, _ => DC.bad_dead geo8 facts cap optIn d12 (.tail _ (.tail _ (.tail _ (.head _)))) (.head _) (by decide +kernel) (by decide +kernel)
  | 19, _ => DC.bad_dead geo8 facts cap optIn d12 (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.head _) (by decide +kernel) (by decide +kernel)
  | 20, _ => DC.bad_dead geo8 facts cap optIn d12 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.head _) (by decide +kernel) (by decide +kernel)
  | 21, _ => DC.bad_dead geo8 facts cap optIn d12 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.head _) (by decide +kernel) (by decide +kernel)
  | 22, _ => DC.bad_dead geo8 facts cap optIn d12 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.head _) (by decide +kernel) (by decide +kernel)
  | 23, _ => DC.bad_dead geo8 facts cap optIn d12 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.head _) (by decide +kernel) (by decide +kernel)
  | 24, _ => DC.bad_dead geo8 facts cap optIn d2 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.head _) (by decide +kernel) (by decide +kernel)
  | 25, _ => DC.bad_dead geo8 facts cap optIn d12 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.head _) (by decide +kernel) (by decide +kernel)
  | 26, _ => DC.bad_dead geo8 facts cap optIn d13 (.head _) (.head _) (by decide +kernel) (by decide +kernel)
  | 27, _ => DC.bad_dead geo8 facts cap optIn d13 (.tail _ (.head _)) (.head _) (by decide +kernel) (by decide +kernel)
  | 28, _ => DC.bad_dead geo8 facts cap optIn d2 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.head _) (by decide +kernel) (by decide +kernel)
  | 29, _ => DC.bad_dead geo8 facts cap optIn d13 (.tail _ (.tail _ (.head _))) (.head _) (by decide +kernel) (by decide +kernel)
  | 30, _ => DC.bad_dead geo8 facts cap optIn d13 (.tail _ (.tail _ (.tail _ (.head _)))) (.head _) (by decide +kernel) (by decide +kernel)
  | _ + 31, h => absurd h (by omega)
theorem bad33_3 : ∀ o, o < 31 → E.Bad 33 1153 (64, 1, 501298373) (93 + o)
  | 0, _ => DC.bad_dead geo8 facts cap optIn d13 (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.head _) (by decide +kernel) (by decide +kernel)
  | 1, _ => DC.bad_dead geo8 facts cap optIn d13 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.head _) (by decide +kernel) (by decide +kernel)
  | 2, _ => DC.bad_dead geo8 facts cap optIn d13 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.head _) (by decide +kernel) (by decide +kernel)
  | 3, _ => DC.bad_dead geo8 facts cap optIn d13 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.head _) (by decide +kernel) (by decide +kernel)
  | 4, _ => DC.bad_dead geo8 facts cap optIn d13 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.head _) (by decide +kernel) (by decide +kernel)
  | 5, _ => DC.bad_dead geo8 facts cap optIn d13 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.head _) (by decide +kernel) (by decide +kernel)
  | 6, _ => DC.bad_dead geo8 facts cap optIn d14 (.head _) (.head _) (by decide +kernel) (by decide +kernel)
  | 7, _ => DC.bad_dead geo8 facts cap optIn d2 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.head _) (by decide +kernel) (by decide +kernel)
  | 8, _ => DC.bad_dead geo8 facts cap optIn d14 (.tail _ (.head _)) (.head _) (by decide +kernel) (by decide +kernel)
  | 9, _ => DC.bad_dead geo8 facts cap optIn d14 (.tail _ (.tail _ (.head _))) (.head _) (by decide +kernel) (by decide +kernel)
  | 10, _ => DC.bad_dead geo8 facts cap optIn d3 (.head _) (.head _) (by decide +kernel) (by decide +kernel)
  | 11, _ => DC.bad_dead geo8 facts cap optIn d3 (.tail _ (.head _)) (.head _) (by decide +kernel) (by decide +kernel)
  | 12, _ => DC.bad_dead geo8 facts cap optIn d3 (.tail _ (.tail _ (.head _))) (.head _) (by decide +kernel) (by decide +kernel)
  | 13, _ => DC.bad_dead geo8 facts cap optIn d3 (.tail _ (.tail _ (.tail _ (.head _)))) (.head _) (by decide +kernel) (by decide +kernel)
  | 14, _ => DC.bad_dead geo8 facts cap optIn d3 (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.head _) (by decide +kernel) (by decide +kernel)
  | 15, _ => DC.bad_dead geo8 facts cap optIn d3 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.head _) (by decide +kernel) (by decide +kernel)
  | 16, _ => DC.bad_dead geo8 facts cap optIn d3 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.head _) (by decide +kernel) (by decide +kernel)
  | 17, _ => DC.bad_dead geo8 facts cap optIn d3 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.head _) (by decide +kernel) (by decide +kernel)
  | 18, _ => DC.bad_dead geo8 facts cap optIn d14 (.tail _ (.tail _ (.tail _ (.head _)))) (.head _) (by decide +kernel) (by decide +kernel)
  | 19, _ => DC.bad_dead geo8 facts cap optIn d3 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.head _) (by decide +kernel) (by decide +kernel)
  | 20, _ => DC.bad_dead geo8 facts cap optIn d14 (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.head _) (by decide +kernel) (by decide +kernel)
  | 21, _ => DC.bad_dead geo8 facts cap optIn d14 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.head _) (by decide +kernel) (by decide +kernel)
  | 22, _ => DC.bad_dead geo8 facts cap optIn d3 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.head _) (by decide +kernel) (by decide +kernel)
  | 23, _ => DC.bad_dead geo8 facts cap optIn d14 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.head _) (by decide +kernel) (by decide +kernel)
  | 24, _ => DC.bad_dead geo8 facts cap optIn d14 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.head _) (by decide +kernel) (by decide +kernel)
  | 25, _ => DC.bad_dead geo8 facts cap optIn d4 (.head _) (.head _) (by decide +kernel) (by decide +kernel)
  | 26, _ => DC.bad_dead geo8 facts cap optIn d4 (.tail _ (.head _)) (.head _) (by decide +kernel) (by decide +kernel)
  | 27, _ => DC.bad_dead geo8 facts cap optIn d4 (.tail _ (.tail _ (.head _))) (.head _) (by decide +kernel) (by decide +kernel)
  | 28, _ => DC.bad_dead geo8 facts cap optIn d4 (.tail _ (.tail _ (.tail _ (.head _)))) (.head _) (by decide +kernel) (by decide +kernel)
  | 29, _ => DC.bad_dead geo8 facts cap optIn d14 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.head _) (by decide +kernel) (by decide +kernel)
  | 30, _ => DC.bad_dead geo8 facts cap optIn d14 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.head _) (by decide +kernel) (by decide +kernel)
  | _ + 31, h => absurd h (by omega)
theorem bad33_4 : ∀ o, o < 31 → E.Bad 33 1153 (64, 1, 501298373) (124 + o)
  | 0, _ => DC.bad_dead geo8 facts cap optIn d15 (.head _) (.head _) (by decide +kernel) (by decide +kernel)
  | 1, _ => DC.bad_dead geo8 facts cap optIn d4 (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.head _) (by decide +kernel) (by decide +kernel)
  | 2, _ => DC.bad_dead geo8 facts cap optIn d4 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.head _) (by decide +kernel) (by decide +kernel)
  | 3, _ => DC.bad_dead geo8 facts cap optIn d15 (.tail _ (.head _)) (.head _) (by decide +kernel) (by decide +kernel)
  | 4, _ => DC.bad_dead geo8 facts cap optIn d4 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.head _) (by decide +kernel) (by decide +kernel)
  | 5, _ => DC.bad_dead geo8 facts cap optIn d15 (.tail _ (.tail _ (.head _))) (.head _) (by decide +kernel) (by decide +kernel)
  | 6, _ => DC.bad_dead geo8 facts cap optIn d15 (.tail _ (.tail _ (.tail _ (.head _)))) (.head _) (by decide +kernel) (by decide +kernel)
  | 7, _ => DC.bad_dead geo8 facts cap optIn d15 (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.head _) (by decide +kernel) (by decide +kernel)
  | 8, _ => DC.bad_dead geo8 facts cap optIn d15 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.head _) (by decide +kernel) (by decide +kernel)
  | 9, _ => DC.bad_dead geo8 facts cap optIn d4 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.head _) (by decide +kernel) (by decide +kernel)
  | 10, _ => DC.bad_dead geo8 facts cap optIn d15 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.head _) (by decide +kernel) (by decide +kernel)
  | 11, _ => DC.bad_dead geo8 facts cap optIn d15 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.head _) (by decide +kernel) (by decide +kernel)
  | 12, _ => DC.bad_dead geo8 facts cap optIn d4 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.head _) (by decide +kernel) (by decide +kernel)
  | 13, _ => DC.bad_dead geo8 facts cap optIn d15 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.head _) (by decide +kernel) (by decide +kernel)
  | 14, _ => DC.bad_dead geo8 facts cap optIn d15 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.head _) (by decide +kernel) (by decide +kernel)
  | 15, _ => DC.bad_dead geo8 facts cap optIn d16 (.head _) (.head _) (by decide +kernel) (by decide +kernel)
  | 16, _ => DC.bad_dead geo8 facts cap optIn d16 (.tail _ (.head _)) (.head _) (by decide +kernel) (by decide +kernel)
  | 17, _ => DC.bad_dead geo8 facts cap optIn d16 (.tail _ (.tail _ (.head _))) (.head _) (by decide +kernel) (by decide +kernel)
  | 18, _ => DC.bad_dead geo8 facts cap optIn d16 (.tail _ (.tail _ (.tail _ (.head _)))) (.head _) (by decide +kernel) (by decide +kernel)
  | 19, _ => DC.bad_dead geo8 facts cap optIn d16 (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.head _) (by decide +kernel) (by decide +kernel)
  | 20, _ => DC.bad_dead geo8 facts cap optIn d16 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.head _) (by decide +kernel) (by decide +kernel)
  | 21, _ => DC.bad_dead geo8 facts cap optIn d4 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.head _) (by decide +kernel) (by decide +kernel)
  | 22, _ => DC.bad_dead geo8 facts cap optIn d5 (.head _) (.head _) (by decide +kernel) (by decide +kernel)
  | 23, _ => DC.bad_dead geo8 facts cap optIn d5 (.tail _ (.head _)) (.head _) (by decide +kernel) (by decide +kernel)
  | 24, _ => DC.bad_dead geo8 facts cap optIn d5 (.tail _ (.tail _ (.head _))) (.head _) (by decide +kernel) (by decide +kernel)
  | 25, _ => DC.bad_dead geo8 facts cap optIn d16 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.head _) (by decide +kernel) (by decide +kernel)
  | 26, _ => DC.bad_dead geo8 facts cap optIn d16 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.head _) (by decide +kernel) (by decide +kernel)
  | 27, _ => DC.bad_dead geo8 facts cap optIn d16 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.head _) (by decide +kernel) (by decide +kernel)
  | 28, _ => DC.bad_dead geo8 facts cap optIn d5 (.tail _ (.tail _ (.tail _ (.head _)))) (.head _) (by decide +kernel) (by decide +kernel)
  | 29, _ => DC.bad_dead geo8 facts cap optIn d5 (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.head _) (by decide +kernel) (by decide +kernel)
  | 30, _ => DC.bad_dead geo8 facts cap optIn d16 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.head _) (by decide +kernel) (by decide +kernel)
  | _ + 31, h => absurd h (by omega)
theorem bad33_5 : ∀ o, o < 31 → E.Bad 33 1153 (64, 1, 501298373) (155 + o)
  | 0, _ => DC.bad_dead geo8 facts cap optIn d5 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.head _) (by decide +kernel) (by decide +kernel)
  | 1, _ => DC.bad_dead geo8 facts cap optIn d17 (.head _) (.head _) (by decide +kernel) (by decide +kernel)
  | 2, _ => DC.bad_dead geo8 facts cap optIn d17 (.tail _ (.head _)) (.head _) (by decide +kernel) (by decide +kernel)
  | 3, _ => DC.bad_dead geo8 facts cap optIn d17 (.tail _ (.tail _ (.head _))) (.head _) (by decide +kernel) (by decide +kernel)
  | 4, _ => DC.bad_dead geo8 facts cap optIn d17 (.tail _ (.tail _ (.tail _ (.head _)))) (.head _) (by decide +kernel) (by decide +kernel)
  | 5, _ => DC.bad_dead geo8 facts cap optIn d17 (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.head _) (by decide +kernel) (by decide +kernel)
  | 6, _ => DC.bad_dead geo8 facts cap optIn d17 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.head _) (by decide +kernel) (by decide +kernel)
  | 7, _ => DC.bad_dead geo8 facts cap optIn d17 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.head _) (by decide +kernel) (by decide +kernel)
  | 8, _ => DC.bad_dead geo8 facts cap optIn d17 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.head _) (by decide +kernel) (by decide +kernel)
  | 9, _ => DC.bad_dead geo8 facts cap optIn d17 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.head _) (by decide +kernel) (by decide +kernel)
  | 10, _ => DC.bad_dead geo8 facts cap optIn d17 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.head _) (by decide +kernel) (by decide +kernel)
  | 11, _ => DC.bad_dead geo8 facts cap optIn d18 (.head _) (.head _) (by decide +kernel) (by decide +kernel)
  | 12, _ => DC.bad_dead geo8 facts cap optIn d18 (.tail _ (.head _)) (.head _) (by decide +kernel) (by decide +kernel)
  | 13, _ => DC.bad_dead geo8 facts cap optIn d18 (.tail _ (.tail _ (.head _))) (.head _) (by decide +kernel) (by decide +kernel)
  | 14, _ => DC.bad_dead geo8 facts cap optIn d18 (.tail _ (.tail _ (.tail _ (.head _)))) (.head _) (by decide +kernel) (by decide +kernel)
  | 15, _ => DC.bad_dead geo8 facts cap optIn d18 (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.head _) (by decide +kernel) (by decide +kernel)
  | 16, _ => DC.bad_dead geo8 facts cap optIn d18 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.head _) (by decide +kernel) (by decide +kernel)
  | 17, _ => DC.bad_dead geo8 facts cap optIn d18 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.head _) (by decide +kernel) (by decide +kernel)
  | 18, _ => DC.bad_dead geo8 facts cap optIn d18 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.head _) (by decide +kernel) (by decide +kernel)
  | 19, _ => DC.bad_dead geo8 facts cap optIn d18 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.head _) (by decide +kernel) (by decide +kernel)
  | 20, _ => DC.bad_dead geo8 facts cap optIn d18 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.head _) (by decide +kernel) (by decide +kernel)
  | 21, _ => DC.bad_dead geo8 facts cap optIn d19 (.head _) (.head _) (by decide +kernel) (by decide +kernel)
  | 22, _ => DC.bad_dead geo8 facts cap optIn d19 (.tail _ (.head _)) (.head _) (by decide +kernel) (by decide +kernel)
  | 23, _ => DC.bad_dead geo8 facts cap optIn d19 (.tail _ (.tail _ (.head _))) (.head _) (by decide +kernel) (by decide +kernel)
  | 24, _ => DC.bad_dead geo8 facts cap optIn d19 (.tail _ (.tail _ (.tail _ (.head _)))) (.head _) (by decide +kernel) (by decide +kernel)
  | 25, _ => DC.bad_dead geo8 facts cap optIn d19 (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.head _) (by decide +kernel) (by decide +kernel)
  | 26, _ => DC.bad_dead geo8 facts cap optIn d19 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.head _) (by decide +kernel) (by decide +kernel)
  | 27, _ => DC.bad_dead geo8 facts cap optIn d5 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.head _) (by decide +kernel) (by decide +kernel)
  | 28, _ => DC.bad_dead geo8 facts cap optIn d19 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.head _) (by decide +kernel) (by decide +kernel)
  | 29, _ => DC.bad_dead geo8 facts cap optIn d19 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.head _) (by decide +kernel) (by decide +kernel)
  | 30, _ => DC.bad_dead geo8 facts cap optIn d19 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.head _) (by decide +kernel) (by decide +kernel)
  | _ + 31, h => absurd h (by omega)
theorem bad33_6 : ∀ o, o < 31 → E.Bad 33 1153 (64, 1, 501298373) (186 + o)
  | 0, _ => DC.bad_dead geo8 facts cap optIn d19 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.head _) (by decide +kernel) (by decide +kernel)
  | 1, _ => DC.bad_dead geo8 facts cap optIn d20 (.head _) (.head _) (by decide +kernel) (by decide +kernel)
  | 2, _ => DC.bad_dead geo8 facts cap optIn d20 (.tail _ (.head _)) (.head _) (by decide +kernel) (by decide +kernel)
  | 3, _ => DC.bad_dead geo8 facts cap optIn d5 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.head _) (by decide +kernel) (by decide +kernel)
  | 4, _ => DC.bad_dead geo8 facts cap optIn d20 (.tail _ (.tail _ (.head _))) (.head _) (by decide +kernel) (by decide +kernel)
  | 5, _ => DC.bad_dead geo8 facts cap optIn d20 (.tail _ (.tail _ (.tail _ (.head _)))) (.head _) (by decide +kernel) (by decide +kernel)
  | 6, _ => DC.bad_dead geo8 facts cap optIn d20 (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.head _) (by decide +kernel) (by decide +kernel)
  | 7, _ => DC.bad_dead geo8 facts cap optIn d5 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.head _) (by decide +kernel) (by decide +kernel)
  | 8, _ => DC.bad_dead geo8 facts cap optIn d20 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.head _) (by decide +kernel) (by decide +kernel)
  | 9, _ => DC.bad_dead geo8 facts cap optIn d20 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.head _) (by decide +kernel) (by decide +kernel)
  | 10, _ => DC.bad_dead geo8 facts cap optIn d20 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.head _) (by decide +kernel) (by decide +kernel)
  | 11, _ => DC.bad_dead geo8 facts cap optIn d20 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.head _) (by decide +kernel) (by decide +kernel)
  | 12, _ => DC.bad_dead geo8 facts cap optIn d20 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.head _) (by decide +kernel) (by decide +kernel)
  | 13, _ => DC.bad_dead geo8 facts cap optIn d21 (.head _) (.head _) (by decide +kernel) (by decide +kernel)
  | 14, _ => DC.bad_dead geo8 facts cap optIn d21 (.tail _ (.head _)) (.head _) (by decide +kernel) (by decide +kernel)
  | 15, _ => DC.bad_dead geo8 facts cap optIn d21 (.tail _ (.tail _ (.head _))) (.head _) (by decide +kernel) (by decide +kernel)
  | 16, _ => DC.bad_dead geo8 facts cap optIn d21 (.tail _ (.tail _ (.tail _ (.head _)))) (.head _) (by decide +kernel) (by decide +kernel)
  | 17, _ => DC.bad_dead geo8 facts cap optIn d5 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.head _) (by decide +kernel) (by decide +kernel)
  | 18, _ => DC.bad_dead geo8 facts cap optIn d21 (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.head _) (by decide +kernel) (by decide +kernel)
  | 19, _ => DC.bad_dead geo8 facts cap optIn d21 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.head _) (by decide +kernel) (by decide +kernel)
  | 20, _ => DC.bad_dead geo8 facts cap optIn d6 (.head _) (.head _) (by decide +kernel) (by decide +kernel)
  | 21, _ => DC.bad_dead geo8 facts cap optIn d21 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.head _) (by decide +kernel) (by decide +kernel)
  | 22, _ => DC.bad_dead geo8 facts cap optIn d21 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.head _) (by decide +kernel) (by decide +kernel)
  | 23, _ => DC.bad_dead geo8 facts cap optIn d6 (.tail _ (.head _)) (.head _) (by decide +kernel) (by decide +kernel)
  | 24, _ => DC.bad_dead geo8 facts cap optIn d21 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.head _) (by decide +kernel) (by decide +kernel)
  | 25, _ => DC.bad_dead geo8 facts cap optIn d21 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.head _) (by decide +kernel) (by decide +kernel)
  | 26, _ => DC.bad_dead geo8 facts cap optIn d22 (.head _) (.head _) (by decide +kernel) (by decide +kernel)
  | 27, _ => DC.bad_dead geo8 facts cap optIn d6 (.tail _ (.tail _ (.head _))) (.head _) (by decide +kernel) (by decide +kernel)
  | 28, _ => DC.bad_dead geo8 facts cap optIn d22 (.tail _ (.head _)) (.head _) (by decide +kernel) (by decide +kernel)
  | 29, _ => DC.bad_dead geo8 facts cap optIn d22 (.tail _ (.tail _ (.head _))) (.head _) (by decide +kernel) (by decide +kernel)
  | 30, _ => DC.bad_dead geo8 facts cap optIn d6 (.tail _ (.tail _ (.tail _ (.head _)))) (.head _) (by decide +kernel) (by decide +kernel)
  | _ + 31, h => absurd h (by omega)
theorem bad33 (o : Nat) (h : o < E.Q) : E.Bad 33 1153 (64, 1, 501298373) o := by
  have h : o < 217 := h
  by_cases h0 : o < 31
  · have := bad33_0 (o - 0) (by omega); rwa [show 0 + (o - 0) = o by omega] at this
  by_cases h1 : o < 62
  · have := bad33_1 (o - 31) (by omega); rwa [show 31 + (o - 31) = o by omega] at this
  by_cases h2 : o < 93
  · have := bad33_2 (o - 62) (by omega); rwa [show 62 + (o - 62) = o by omega] at this
  by_cases h3 : o < 124
  · have := bad33_3 (o - 93) (by omega); rwa [show 93 + (o - 93) = o by omega] at this
  by_cases h4 : o < 155
  · have := bad33_4 (o - 124) (by omega); rwa [show 124 + (o - 124) = o by omega] at this
  by_cases h5 : o < 186
  · have := bad33_5 (o - 155) (by omega); rwa [show 155 + (o - 155) = o by omega] at this
  by_cases h6 : o < 217
  · have := bad33_6 (o - 186) (by omega); rwa [show 186 + (o - 186) = o by omega] at this
  omega
/-- lists of 33 types -/
theorem low33 (T : List (Ty 8)) (hT : MissL opt T) (hD : ∀ y, y ∈ T → E.In (code 8 (rel y))) (hl : T.length = 33) : 1153 < pairs (fun x y => (Ty.co x y : Int)) T :=
  DC.stage geo8 facts cap clu cov diag (n := 33) (s0 := (64, 1, 501298373)) (by decide +kernel) (by decide) bad33 T hT hD hl
theorem bad34_0 : ∀ o, o < 31 → E.Bad 34 1228 (66, 1, 502473723) (0 + o)
  | 0, _ => DC.bad_dead geo8 facts cap optIn d0 (.head _) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 1, _ => DC.bad_dead geo8 facts cap optIn d0 (.tail _ (.head _)) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 2, _ => DC.bad_dead geo8 facts cap optIn d0 (.tail _ (.tail _ (.head _))) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 3, _ => DC.bad_dead geo8 facts cap optIn d0 (.tail _ (.tail _ (.tail _ (.head _)))) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 4, _ => DC.bad_dead geo8 facts cap optIn d0 (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 5, _ => DC.bad_dead geo8 facts cap optIn d0 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 6, _ => DC.bad_dead geo8 facts cap optIn d0 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 7, _ => DC.bad_dead geo8 facts cap optIn d0 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 8, _ => DC.bad_dead geo8 facts cap optIn d7 (.head _) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 9, _ => DC.bad_dead geo8 facts cap optIn d0 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 10, _ => DC.bad_dead geo8 facts cap optIn d7 (.tail _ (.head _)) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 11, _ => DC.bad_dead geo8 facts cap optIn d7 (.tail _ (.tail _ (.head _))) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 12, _ => DC.bad_dead geo8 facts cap optIn d0 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 13, _ => DC.bad_dead geo8 facts cap optIn d7 (.tail _ (.tail _ (.tail _ (.head _)))) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 14, _ => DC.bad_dead geo8 facts cap optIn d7 (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 15, _ => DC.bad_dead geo8 facts cap optIn d1 (.head _) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 16, _ => DC.bad_dead geo8 facts cap optIn d1 (.tail _ (.head _)) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 17, _ => DC.bad_dead geo8 facts cap optIn d1 (.tail _ (.tail _ (.head _))) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 18, _ => DC.bad_dead geo8 facts cap optIn d1 (.tail _ (.tail _ (.tail _ (.head _)))) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 19, _ => DC.bad_dead geo8 facts cap optIn d7 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 20, _ => DC.bad_dead geo8 facts cap optIn d7 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 21, _ => DC.bad_dead geo8 facts cap optIn d7 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 22, _ => DC.bad_dead geo8 facts cap optIn d1 (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 23, _ => DC.bad_dead geo8 facts cap optIn d1 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 24, _ => DC.bad_dead geo8 facts cap optIn d7 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 25, _ => DC.bad_dead geo8 facts cap optIn d1 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 26, _ => DC.bad_dead geo8 facts cap optIn d7 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 27, _ => DC.bad_dead geo8 facts cap optIn d8 (.head _) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 28, _ => DC.bad_dead geo8 facts cap optIn d8 (.tail _ (.head _)) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 29, _ => DC.bad_dead geo8 facts cap optIn d8 (.tail _ (.tail _ (.head _))) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 30, _ => DC.bad_dead geo8 facts cap optIn d1 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | _ + 31, h => absurd h (by omega)
theorem bad34_1 : ∀ o, o < 31 → E.Bad 34 1228 (66, 1, 502473723) (31 + o)
  | 0, _ => DC.bad_dead geo8 facts cap optIn d8 (.tail _ (.tail _ (.tail _ (.head _)))) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 1, _ => DC.bad_dead geo8 facts cap optIn d8 (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 2, _ => DC.bad_dead geo8 facts cap optIn d1 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 3, _ => DC.bad_dead geo8 facts cap optIn d8 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 4, _ => DC.bad_dead geo8 facts cap optIn d8 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 5, _ => DC.bad_dead geo8 facts cap optIn d8 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 6, _ => DC.bad_dead geo8 facts cap optIn d8 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 7, _ => DC.bad_dead geo8 facts cap optIn d8 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 8, _ => DC.bad_dead geo8 facts cap optIn d9 (.head _) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 9, _ => DC.bad_dead geo8 facts cap optIn d9 (.tail _ (.head _)) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 10, _ => DC.bad_dead geo8 facts cap optIn d9 (.tail _ (.tail _ (.head _))) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 11, _ => DC.bad_dead geo8 facts cap optIn d1 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 12, _ => DC.bad_dead geo8 facts cap optIn d2 (.head _) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 13, _ => DC.bad_dead geo8 facts cap optIn d2 (.tail _ (.head _)) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 14, _ => DC.bad_dead geo8 facts cap optIn d2 (.tail _ (.tail _ (.head _))) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 15, _ => DC.bad_dead geo8 facts cap optIn d9 (.tail _ (.tail _ (.tail _ (.head _)))) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 16, _ => DC.bad_dead geo8 facts cap optIn d9 (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 17, _ => DC.bad_dead geo8 facts cap optIn d9 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 18, _ => DC.bad_dead geo8 facts cap optIn d2 (.tail _ (.tail _ (.tail _ (.head _)))) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 19, _ => DC.bad_dead geo8 facts cap optIn d2 (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 20, _ => DC.bad_dead geo8 facts cap optIn d9 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 21, _ => DC.bad_dead geo8 facts cap optIn d2 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 22, _ => DC.bad_dead geo8 facts cap optIn d9 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 23, _ => DC.bad_dead geo8 facts cap optIn d9 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 24, _ => DC.bad_dead geo8 facts cap optIn d9 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 25, _ => DC.bad_dead geo8 facts cap optIn d10 (.head _) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 26, _ => DC.bad_dead geo8 facts cap optIn d10 (.tail _ (.head _)) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 27, _ => DC.bad_dead geo8 facts cap optIn d10 (.tail _ (.tail _ (.head _))) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 28, _ => DC.bad_dead geo8 facts cap optIn d10 (.tail _ (.tail _ (.tail _ (.head _)))) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 29, _ => DC.bad_dead geo8 facts cap optIn d10 (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 30, _ => DC.bad_dead geo8 facts cap optIn d10 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | _ + 31, h => absurd h (by omega)
theorem bad34_2 : ∀ o, o < 31 → E.Bad 34 1228 (66, 1, 502473723) (62 + o)
  | 0, _ => DC.bad_dead geo8 facts cap optIn d10 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 1, _ => DC.bad_dead geo8 facts cap optIn d10 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 2, _ => DC.bad_dead geo8 facts cap optIn d10 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 3, _ => DC.bad_dead geo8 facts cap optIn d10 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 4, _ => DC.bad_dead geo8 facts cap optIn d11 (.head _) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 5, _ => DC.bad_dead geo8 facts cap optIn d11 (.tail _ (.head _)) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 6, _ => DC.bad_dead geo8 facts cap optIn d11 (.tail _ (.tail _ (.head _))) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 7, _ => DC.bad_dead geo8 facts cap optIn d11 (.tail _ (.tail _ (.tail _ (.head _)))) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 8, _ => DC.bad_dead geo8 facts cap optIn d11 (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 9, _ => DC.bad_dead geo8 facts cap optIn d11 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 10, _ => DC.bad_dead geo8 facts cap optIn d11 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 11, _ => DC.bad_dead geo8 facts cap optIn d11 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 12, _ => DC.bad_dead geo8 facts cap optIn d11 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 13, _ => DC.bad_dead geo8 facts cap optIn d11 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 14, _ => DC.bad_dead geo8 facts cap optIn d12 (.head _) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 15, _ => DC.bad_dead geo8 facts cap optIn d12 (.tail _ (.head _)) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 16, _ => DC.bad_dead geo8 facts cap optIn d12 (.tail _ (.tail _ (.head _))) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 17, _ => DC.bad_dead geo8 facts cap optIn d2 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 18, _ => DC.bad_dead geo8 facts cap optIn d12 (.tail _ (.tail _ (.tail _ (.head _)))) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 19, _ => DC.bad_dead geo8 facts cap optIn d12 (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 20, _ => DC.bad_dead geo8 facts cap optIn d12 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 21, _ => DC.bad_dead geo8 facts cap optIn d12 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 22, _ => DC.bad_dead geo8 facts cap optIn d12 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 23, _ => DC.bad_dead geo8 facts cap optIn d12 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 24, _ => DC.bad_dead geo8 facts cap optIn d2 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 25, _ => DC.bad_dead geo8 facts cap optIn d12 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 26, _ => DC.bad_dead geo8 facts cap optIn d13 (.head _) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 27, _ => DC.bad_dead geo8 facts cap optIn d13 (.tail _ (.head _)) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 28, _ => DC.bad_dead geo8 facts cap optIn d2 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 29, _ => DC.bad_dead geo8 facts cap optIn d13 (.tail _ (.tail _ (.head _))) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 30, _ => DC.bad_dead geo8 facts cap optIn d13 (.tail _ (.tail _ (.tail _ (.head _)))) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | _ + 31, h => absurd h (by omega)
theorem bad34_3 : ∀ o, o < 31 → E.Bad 34 1228 (66, 1, 502473723) (93 + o)
  | 0, _ => DC.bad_dead geo8 facts cap optIn d13 (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 1, _ => DC.bad_dead geo8 facts cap optIn d13 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 2, _ => DC.bad_dead geo8 facts cap optIn d13 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 3, _ => DC.bad_dead geo8 facts cap optIn d13 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 4, _ => DC.bad_dead geo8 facts cap optIn d13 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 5, _ => DC.bad_dead geo8 facts cap optIn d13 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 6, _ => DC.bad_dead geo8 facts cap optIn d14 (.head _) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 7, _ => DC.bad_dead geo8 facts cap optIn d2 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 8, _ => DC.bad_dead geo8 facts cap optIn d14 (.tail _ (.head _)) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 9, _ => DC.bad_dead geo8 facts cap optIn d14 (.tail _ (.tail _ (.head _))) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 10, _ => DC.bad_dead geo8 facts cap optIn d3 (.head _) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 11, _ => DC.bad_dead geo8 facts cap optIn d3 (.tail _ (.head _)) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 12, _ => DC.bad_dead geo8 facts cap optIn d3 (.tail _ (.tail _ (.head _))) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 13, _ => DC.bad_dead geo8 facts cap optIn d3 (.tail _ (.tail _ (.tail _ (.head _)))) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 14, _ => DC.bad_dead geo8 facts cap optIn d3 (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 15, _ => DC.bad_dead geo8 facts cap optIn d3 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 16, _ => DC.bad_dead geo8 facts cap optIn d3 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 17, _ => DC.bad_dead geo8 facts cap optIn d3 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 18, _ => DC.bad_dead geo8 facts cap optIn d14 (.tail _ (.tail _ (.tail _ (.head _)))) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 19, _ => DC.bad_dead geo8 facts cap optIn d3 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 20, _ => DC.bad_dead geo8 facts cap optIn d14 (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 21, _ => DC.bad_dead geo8 facts cap optIn d14 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 22, _ => DC.bad_dead geo8 facts cap optIn d3 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 23, _ => DC.bad_dead geo8 facts cap optIn d14 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 24, _ => DC.bad_dead geo8 facts cap optIn d14 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 25, _ => DC.bad_dead geo8 facts cap optIn d4 (.head _) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 26, _ => DC.bad_dead geo8 facts cap optIn d4 (.tail _ (.head _)) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 27, _ => DC.bad_dead geo8 facts cap optIn d4 (.tail _ (.tail _ (.head _))) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 28, _ => DC.bad_dead geo8 facts cap optIn d4 (.tail _ (.tail _ (.tail _ (.head _)))) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 29, _ => DC.bad_dead geo8 facts cap optIn d14 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 30, _ => DC.bad_dead geo8 facts cap optIn d14 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | _ + 31, h => absurd h (by omega)
theorem bad34_4 : ∀ o, o < 31 → E.Bad 34 1228 (66, 1, 502473723) (124 + o)
  | 0, _ => DC.bad_dead geo8 facts cap optIn d15 (.head _) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 1, _ => DC.bad_dead geo8 facts cap optIn d4 (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 2, _ => DC.bad_dead geo8 facts cap optIn d4 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 3, _ => DC.bad_dead geo8 facts cap optIn d15 (.tail _ (.head _)) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 4, _ => DC.bad_dead geo8 facts cap optIn d4 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 5, _ => DC.bad_dead geo8 facts cap optIn d15 (.tail _ (.tail _ (.head _))) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 6, _ => DC.bad_dead geo8 facts cap optIn d15 (.tail _ (.tail _ (.tail _ (.head _)))) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 7, _ => DC.bad_dead geo8 facts cap optIn d15 (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 8, _ => DC.bad_dead geo8 facts cap optIn d15 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 9, _ => DC.bad_dead geo8 facts cap optIn d4 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 10, _ => DC.bad_dead geo8 facts cap optIn d15 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 11, _ => DC.bad_dead geo8 facts cap optIn d15 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 12, _ => DC.bad_dead geo8 facts cap optIn d4 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 13, _ => DC.bad_dead geo8 facts cap optIn d15 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 14, _ => DC.bad_dead geo8 facts cap optIn d15 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 15, _ => DC.bad_dead geo8 facts cap optIn d16 (.head _) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 16, _ => DC.bad_dead geo8 facts cap optIn d16 (.tail _ (.head _)) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 17, _ => DC.bad_dead geo8 facts cap optIn d16 (.tail _ (.tail _ (.head _))) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 18, _ => DC.bad_dead geo8 facts cap optIn d16 (.tail _ (.tail _ (.tail _ (.head _)))) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 19, _ => DC.bad_dead geo8 facts cap optIn d16 (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 20, _ => DC.bad_dead geo8 facts cap optIn d16 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 21, _ => DC.bad_dead geo8 facts cap optIn d4 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 22, _ => DC.bad_dead geo8 facts cap optIn d5 (.head _) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 23, _ => DC.bad_dead geo8 facts cap optIn d5 (.tail _ (.head _)) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 24, _ => DC.bad_dead geo8 facts cap optIn d5 (.tail _ (.tail _ (.head _))) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 25, _ => DC.bad_dead geo8 facts cap optIn d16 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 26, _ => DC.bad_dead geo8 facts cap optIn d16 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 27, _ => DC.bad_dead geo8 facts cap optIn d16 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 28, _ => DC.bad_dead geo8 facts cap optIn d5 (.tail _ (.tail _ (.tail _ (.head _)))) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 29, _ => DC.bad_dead geo8 facts cap optIn d5 (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 30, _ => DC.bad_dead geo8 facts cap optIn d16 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | _ + 31, h => absurd h (by omega)
theorem bad34_5 : ∀ o, o < 31 → E.Bad 34 1228 (66, 1, 502473723) (155 + o)
  | 0, _ => DC.bad_dead geo8 facts cap optIn d5 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 1, _ => DC.bad_dead geo8 facts cap optIn d17 (.head _) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 2, _ => DC.bad_dead geo8 facts cap optIn d17 (.tail _ (.head _)) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 3, _ => DC.bad_dead geo8 facts cap optIn d17 (.tail _ (.tail _ (.head _))) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 4, _ => DC.bad_dead geo8 facts cap optIn d17 (.tail _ (.tail _ (.tail _ (.head _)))) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 5, _ => DC.bad_dead geo8 facts cap optIn d17 (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 6, _ => DC.bad_dead geo8 facts cap optIn d17 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 7, _ => DC.bad_dead geo8 facts cap optIn d17 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 8, _ => DC.bad_dead geo8 facts cap optIn d17 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 9, _ => DC.bad_dead geo8 facts cap optIn d17 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 10, _ => DC.bad_dead geo8 facts cap optIn d17 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 11, _ => DC.bad_dead geo8 facts cap optIn d18 (.head _) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 12, _ => DC.bad_dead geo8 facts cap optIn d18 (.tail _ (.head _)) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 13, _ => DC.bad_dead geo8 facts cap optIn d18 (.tail _ (.tail _ (.head _))) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 14, _ => DC.bad_dead geo8 facts cap optIn d18 (.tail _ (.tail _ (.tail _ (.head _)))) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 15, _ => DC.bad_dead geo8 facts cap optIn d18 (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 16, _ => DC.bad_dead geo8 facts cap optIn d18 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 17, _ => DC.bad_dead geo8 facts cap optIn d18 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 18, _ => DC.bad_dead geo8 facts cap optIn d18 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 19, _ => DC.bad_dead geo8 facts cap optIn d18 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 20, _ => DC.bad_dead geo8 facts cap optIn d18 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 21, _ => DC.bad_dead geo8 facts cap optIn d19 (.head _) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 22, _ => DC.bad_dead geo8 facts cap optIn d19 (.tail _ (.head _)) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 23, _ => DC.bad_dead geo8 facts cap optIn d19 (.tail _ (.tail _ (.head _))) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 24, _ => DC.bad_dead geo8 facts cap optIn d19 (.tail _ (.tail _ (.tail _ (.head _)))) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 25, _ => DC.bad_dead geo8 facts cap optIn d19 (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 26, _ => DC.bad_dead geo8 facts cap optIn d19 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 27, _ => DC.bad_dead geo8 facts cap optIn d5 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 28, _ => DC.bad_dead geo8 facts cap optIn d19 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 29, _ => DC.bad_dead geo8 facts cap optIn d19 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 30, _ => DC.bad_dead geo8 facts cap optIn d19 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | _ + 31, h => absurd h (by omega)
theorem bad34_6 : ∀ o, o < 31 → E.Bad 34 1228 (66, 1, 502473723) (186 + o)
  | 0, _ => DC.bad_dead geo8 facts cap optIn d19 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 1, _ => DC.bad_dead geo8 facts cap optIn d20 (.head _) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 2, _ => DC.bad_dead geo8 facts cap optIn d20 (.tail _ (.head _)) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 3, _ => DC.bad_dead geo8 facts cap optIn d5 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 4, _ => DC.bad_dead geo8 facts cap optIn d20 (.tail _ (.tail _ (.head _))) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 5, _ => DC.bad_dead geo8 facts cap optIn d20 (.tail _ (.tail _ (.tail _ (.head _)))) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 6, _ => DC.bad_dead geo8 facts cap optIn d20 (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 7, _ => DC.bad_dead geo8 facts cap optIn d5 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 8, _ => DC.bad_dead geo8 facts cap optIn d20 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 9, _ => DC.bad_dead geo8 facts cap optIn d20 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 10, _ => DC.bad_dead geo8 facts cap optIn d20 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 11, _ => DC.bad_dead geo8 facts cap optIn d20 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 12, _ => DC.bad_dead geo8 facts cap optIn d20 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 13, _ => DC.bad_dead geo8 facts cap optIn d21 (.head _) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 14, _ => DC.bad_dead geo8 facts cap optIn d21 (.tail _ (.head _)) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 15, _ => DC.bad_dead geo8 facts cap optIn d21 (.tail _ (.tail _ (.head _))) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 16, _ => DC.bad_dead geo8 facts cap optIn d21 (.tail _ (.tail _ (.tail _ (.head _)))) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 17, _ => DC.bad_dead geo8 facts cap optIn d5 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 18, _ => DC.bad_dead geo8 facts cap optIn d21 (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 19, _ => DC.bad_dead geo8 facts cap optIn d21 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 20, _ => DC.bad_dead geo8 facts cap optIn d6 (.head _) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 21, _ => DC.bad_dead geo8 facts cap optIn d21 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 22, _ => DC.bad_dead geo8 facts cap optIn d21 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 23, _ => DC.bad_dead geo8 facts cap optIn d6 (.tail _ (.head _)) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 24, _ => DC.bad_dead geo8 facts cap optIn d21 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 25, _ => DC.bad_dead geo8 facts cap optIn d21 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 26, _ => DC.bad_dead geo8 facts cap optIn d22 (.head _) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 27, _ => DC.bad_dead geo8 facts cap optIn d6 (.tail _ (.tail _ (.head _))) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 28, _ => DC.bad_dead geo8 facts cap optIn d22 (.tail _ (.head _)) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 29, _ => DC.bad_dead geo8 facts cap optIn d22 (.tail _ (.tail _ (.head _))) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 30, _ => DC.bad_dead geo8 facts cap optIn d6 (.tail _ (.tail _ (.tail _ (.head _)))) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | _ + 31, h => absurd h (by omega)
theorem bad34 (o : Nat) (h : o < E.Q) : E.Bad 34 1228 (66, 1, 502473723) o := by
  have h : o < 217 := h
  by_cases h0 : o < 31
  · have := bad34_0 (o - 0) (by omega); rwa [show 0 + (o - 0) = o by omega] at this
  by_cases h1 : o < 62
  · have := bad34_1 (o - 31) (by omega); rwa [show 31 + (o - 31) = o by omega] at this
  by_cases h2 : o < 93
  · have := bad34_2 (o - 62) (by omega); rwa [show 62 + (o - 62) = o by omega] at this
  by_cases h3 : o < 124
  · have := bad34_3 (o - 93) (by omega); rwa [show 93 + (o - 93) = o by omega] at this
  by_cases h4 : o < 155
  · have := bad34_4 (o - 124) (by omega); rwa [show 124 + (o - 124) = o by omega] at this
  by_cases h5 : o < 186
  · have := bad34_5 (o - 155) (by omega); rwa [show 155 + (o - 155) = o by omega] at this
  by_cases h6 : o < 217
  · have := bad34_6 (o - 186) (by omega); rwa [show 186 + (o - 186) = o by omega] at this
  omega
/-- lists of 34 types -/
theorem low34 (T : List (Ty 8)) (hT : MissL opt T) (hD : ∀ y, y ∈ T → E.In (code 8 (rel y))) (hl : T.length = 34) : 1228 < pairs (fun x y => (Ty.co x y : Int)) T :=
  DC.stage geo8 facts cap clu cov diag (n := 34) (s0 := (66, 1, 502473723)) (by decide +kernel) (by decide) bad34 T hT hD hl
theorem bad35_0 : ∀ o, o < 31 → E.Bad 35 1306 (68, 1, 503501081) (0 + o)
  | 0, _ => DC.bad_dead geo8 facts cap optIn d0 (.head _) (.tail _ (.tail _ (.head _))) (by decide +kernel) (by decide +kernel)
  | 1, _ => DC.bad_dead geo8 facts cap optIn d0 (.tail _ (.head _)) (.tail _ (.tail _ (.head _))) (by decide +kernel) (by decide +kernel)
  | 2, _ => DC.bad_dead geo8 facts cap optIn d0 (.tail _ (.tail _ (.head _))) (.tail _ (.tail _ (.head _))) (by decide +kernel) (by decide +kernel)
  | 3, _ => DC.bad_dead geo8 facts cap optIn d0 (.tail _ (.tail _ (.tail _ (.head _)))) (.tail _ (.tail _ (.head _))) (by decide +kernel) (by decide +kernel)
  | 4, _ => DC.bad_dead geo8 facts cap optIn d0 (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.tail _ (.tail _ (.head _))) (by decide +kernel) (by decide +kernel)
  | 5, _ => DC.bad_dead geo8 facts cap optIn d0 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.tail _ (.tail _ (.head _))) (by decide +kernel) (by decide +kernel)
  | 6, _ => DC.bad_dead geo8 facts cap optIn d0 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.tail _ (.tail _ (.head _))) (by decide +kernel) (by decide +kernel)
  | 7, _ => DC.bad_dead geo8 facts cap optIn d0 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.tail _ (.tail _ (.head _))) (by decide +kernel) (by decide +kernel)
  | 8, _ => b35_8
  | 9, _ => DC.bad_dead geo8 facts cap optIn d0 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.tail _ (.tail _ (.head _))) (by decide +kernel) (by decide +kernel)
  | 10, _ => b35_10
  | 11, _ => b35_11
  | 12, _ => DC.bad_dead geo8 facts cap optIn d0 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.tail _ (.tail _ (.head _))) (by decide +kernel) (by decide +kernel)
  | 13, _ => b35_13
  | 14, _ => b35_14
  | 15, _ => DC.bad_dead geo8 facts cap optIn d1 (.head _) (.tail _ (.tail _ (.head _))) (by decide +kernel) (by decide +kernel)
  | 16, _ => DC.bad_dead geo8 facts cap optIn d1 (.tail _ (.head _)) (.tail _ (.tail _ (.head _))) (by decide +kernel) (by decide +kernel)
  | 17, _ => DC.bad_dead geo8 facts cap optIn d1 (.tail _ (.tail _ (.head _))) (.tail _ (.tail _ (.head _))) (by decide +kernel) (by decide +kernel)
  | 18, _ => DC.bad_dead geo8 facts cap optIn d1 (.tail _ (.tail _ (.tail _ (.head _)))) (.tail _ (.tail _ (.head _))) (by decide +kernel) (by decide +kernel)
  | 19, _ => b35_19
  | 20, _ => b35_20
  | 21, _ => b35_21
  | 22, _ => DC.bad_dead geo8 facts cap optIn d1 (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.tail _ (.tail _ (.head _))) (by decide +kernel) (by decide +kernel)
  | 23, _ => DC.bad_dead geo8 facts cap optIn d1 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.tail _ (.tail _ (.head _))) (by decide +kernel) (by decide +kernel)
  | 24, _ => b35_24
  | 25, _ => DC.bad_dead geo8 facts cap optIn d1 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.tail _ (.tail _ (.head _))) (by decide +kernel) (by decide +kernel)
  | 26, _ => b35_26
  | 27, _ => b35_27
  | 28, _ => b35_28
  | 29, _ => b35_29
  | 30, _ => DC.bad_dead geo8 facts cap optIn d1 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.tail _ (.tail _ (.head _))) (by decide +kernel) (by decide +kernel)
  | _ + 31, h => absurd h (by omega)
theorem bad35_1 : ∀ o, o < 31 → E.Bad 35 1306 (68, 1, 503501081) (31 + o)
  | 0, _ => b35_31
  | 1, _ => b35_32
  | 2, _ => DC.bad_dead geo8 facts cap optIn d1 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.tail _ (.tail _ (.head _))) (by decide +kernel) (by decide +kernel)
  | 3, _ => b35_34
  | 4, _ => b35_35
  | 5, _ => b35_36
  | 6, _ => b35_37
  | 7, _ => b35_38
  | 8, _ => b35_39
  | 9, _ => b35_40
  | 10, _ => b35_41
  | 11, _ => DC.bad_dead geo8 facts cap optIn d1 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.tail _ (.tail _ (.head _))) (by decide +kernel) (by decide +kernel)
  | 12, _ => DC.bad_dead geo8 facts cap optIn d2 (.head _) (.tail _ (.tail _ (.head _))) (by decide +kernel) (by decide +kernel)
  | 13, _ => DC.bad_dead geo8 facts cap optIn d2 (.tail _ (.head _)) (.tail _ (.tail _ (.head _))) (by decide +kernel) (by decide +kernel)
  | 14, _ => DC.bad_dead geo8 facts cap optIn d2 (.tail _ (.tail _ (.head _))) (.tail _ (.tail _ (.head _))) (by decide +kernel) (by decide +kernel)
  | 15, _ => b35_46
  | 16, _ => b35_47
  | 17, _ => b35_48
  | 18, _ => DC.bad_dead geo8 facts cap optIn d2 (.tail _ (.tail _ (.tail _ (.head _)))) (.tail _ (.tail _ (.head _))) (by decide +kernel) (by decide +kernel)
  | 19, _ => DC.bad_dead geo8 facts cap optIn d2 (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.tail _ (.tail _ (.head _))) (by decide +kernel) (by decide +kernel)
  | 20, _ => b35_51
  | 21, _ => DC.bad_dead geo8 facts cap optIn d2 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.tail _ (.tail _ (.head _))) (by decide +kernel) (by decide +kernel)
  | 22, _ => b35_53
  | 23, _ => b35_54
  | 24, _ => b35_55
  | 25, _ => b35_56
  | 26, _ => b35_57
  | 27, _ => b35_58
  | 28, _ => b35_59
  | 29, _ => b35_60
  | 30, _ => b35_61
  | _ + 31, h => absurd h (by omega)
theorem bad35_2 : ∀ o, o < 31 → E.Bad 35 1306 (68, 1, 503501081) (62 + o)
  | 0, _ => b35_62
  | 1, _ => b35_63
  | 2, _ => b35_64
  | 3, _ => b35_65
  | 4, _ => b35_66
  | 5, _ => b35_67
  | 6, _ => b35_68
  | 7, _ => b35_69
  | 8, _ => b35_70
  | 9, _ => b35_71
  | 10, _ => b35_72
  | 11, _ => b35_73
  | 12, _ => b35_74
  | 13, _ => b35_75
  | 14, _ => b35_76
  | 15, _ => b35_77
  | 16, _ => b35_78
  | 17, _ => DC.bad_dead geo8 facts cap optIn d2 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.tail _ (.tail _ (.head _))) (by decide +kernel) (by decide +kernel)
  | 18, _ => b35_80
  | 19, _ => b35_81
  | 20, _ => b35_82
  | 21, _ => b35_83
  | 22, _ => b35_84
  | 23, _ => b35_85
  | 24, _ => DC.bad_dead geo8 facts cap optIn d2 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.tail _ (.tail _ (.head _))) (by decide +kernel) (by decide +kernel)
  | 25, _ => b35_87
  | 26, _ => b35_88
  | 27, _ => b35_89
  | 28, _ => DC.bad_dead geo8 facts cap optIn d2 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.tail _ (.tail _ (.head _))) (by decide +kernel) (by decide +kernel)
  | 29, _ => b35_91
  | 30, _ => b35_92
  | _ + 31, h => absurd h (by omega)
theorem bad35_3 : ∀ o, o < 31 → E.Bad 35 1306 (68, 1, 503501081) (93 + o)
  | 0, _ => b35_93
  | 1, _ => b35_94
  | 2, _ => b35_95
  | 3, _ => b35_96
  | 4, _ => b35_97
  | 5, _ => b35_98
  | 6, _ => b35_99
  | 7, _ => DC.bad_dead geo8 facts cap optIn d2 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.tail _ (.tail _ (.head _))) (by decide +kernel) (by decide +kernel)
  | 8, _ => b35_101
  | 9, _ => b35_102
  | 10, _ => DC.bad_dead geo8 facts cap optIn d3 (.head _) (.tail _ (.tail _ (.head _))) (by decide +kernel) (by decide +kernel)
  | 11, _ => DC.bad_dead geo8 facts cap optIn d3 (.tail _ (.head _)) (.tail _ (.tail _ (.head _))) (by decide +kernel) (by decide +kernel)
  | 12, _ => DC.bad_dead geo8 facts cap optIn d3 (.tail _ (.tail _ (.head _))) (.tail _ (.tail _ (.head _))) (by decide +kernel) (by decide +kernel)
  | 13, _ => DC.bad_dead geo8 facts cap optIn d3 (.tail _ (.tail _ (.tail _ (.head _)))) (.tail _ (.tail _ (.head _))) (by decide +kernel) (by decide +kernel)
  | 14, _ => DC.bad_dead geo8 facts cap optIn d3 (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.tail _ (.tail _ (.head _))) (by decide +kernel) (by decide +kernel)
  | 15, _ => DC.bad_dead geo8 facts cap optIn d3 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.tail _ (.tail _ (.head _))) (by decide +kernel) (by decide +kernel)
  | 16, _ => DC.bad_dead geo8 facts cap optIn d3 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.tail _ (.tail _ (.head _))) (by decide +kernel) (by decide +kernel)
  | 17, _ => DC.bad_dead geo8 facts cap optIn d3 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.tail _ (.tail _ (.head _))) (by decide +kernel) (by decide +kernel)
  | 18, _ => b35_111
  | 19, _ => DC.bad_dead geo8 facts cap optIn d3 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.tail _ (.tail _ (.head _))) (by decide +kernel) (by decide +kernel)
  | 20, _ => b35_113
  | 21, _ => b35_114
  | 22, _ => DC.bad_dead geo8 facts cap optIn d3 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.tail _ (.tail _ (.head _))) (by decide +kernel) (by decide +kernel)
  | 23, _ => b35_116
  | 24, _ => b35_117
  | 25, _ => DC.bad_dead geo8 facts cap optIn d4 (.head _) (.tail _ (.tail _ (.head _))) (by decide +kernel) (by decide +kernel)
  | 26, _ => DC.bad_dead geo8 facts cap optIn d4 (.tail _ (.head _)) (.tail _ (.tail _ (.head _))) (by decide +kernel) (by decide +kernel)
  | 27, _ => DC.bad_dead geo8 facts cap optIn d4 (.tail _ (.tail _ (.head _))) (.tail _ (.tail _ (.head _))) (by decide +kernel) (by decide +kernel)
  | 28, _ => DC.bad_dead geo8 facts cap optIn d4 (.tail _ (.tail _ (.tail _ (.head _)))) (.tail _ (.tail _ (.head _))) (by decide +kernel) (by decide +kernel)
  | 29, _ => b35_122
  | 30, _ => b35_123
  | _ + 31, h => absurd h (by omega)
theorem bad35_4 : ∀ o, o < 31 → E.Bad 35 1306 (68, 1, 503501081) (124 + o)
  | 0, _ => b35_124
  | 1, _ => DC.bad_dead geo8 facts cap optIn d4 (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.tail _ (.tail _ (.head _))) (by decide +kernel) (by decide +kernel)
  | 2, _ => DC.bad_dead geo8 facts cap optIn d4 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.tail _ (.tail _ (.head _))) (by decide +kernel) (by decide +kernel)
  | 3, _ => b35_127
  | 4, _ => DC.bad_dead geo8 facts cap optIn d4 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.tail _ (.tail _ (.head _))) (by decide +kernel) (by decide +kernel)
  | 5, _ => b35_129
  | 6, _ => b35_130
  | 7, _ => b35_131
  | 8, _ => b35_132
  | 9, _ => DC.bad_dead geo8 facts cap optIn d4 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.tail _ (.tail _ (.head _))) (by decide +kernel) (by decide +kernel)
  | 10, _ => b35_134
  | 11, _ => b35_135
  | 12, _ => DC.bad_dead geo8 facts cap optIn d4 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.tail _ (.tail _ (.head _))) (by decide +kernel) (by decide +kernel)
  | 13, _ => b35_137
  | 14, _ => b35_138
  | 15, _ => b35_139
  | 16, _ => b35_140
  | 17, _ => b35_141
  | 18, _ => b35_142
  | 19, _ => b35_143
  | 20, _ => b35_144
  | 21, _ => DC.bad_dead geo8 facts cap optIn d4 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.tail _ (.tail _ (.head _))) (by decide +kernel) (by decide +kernel)
  | 22, _ => DC.bad_dead geo8 facts cap optIn d5 (.head _) (.tail _ (.tail _ (.head _))) (by decide +kernel) (by decide +kernel)
  | 23, _ => DC.bad_dead geo8 facts cap optIn d5 (.tail _ (.head _)) (.tail _ (.tail _ (.head _))) (by decide +kernel) (by decide +kernel)
  | 24, _ => DC.bad_dead geo8 facts cap optIn d5 (.tail _ (.tail _ (.head _))) (.tail _ (.tail _ (.head _))) (by decide +kernel) (by decide +kernel)
  | 25, _ => b35_149
  | 26, _ => b35_150
  | 27, _ => b35_151
  | 28, _ => DC.bad_dead geo8 facts cap optIn d5 (.tail _ (.tail _ (.tail _ (.head _)))) (.tail _ (.tail _ (.head _))) (by decide +kernel) (by decide +kernel)
  | 29, _ => DC.bad_dead geo8 facts cap optIn d5 (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.tail _ (.tail _ (.head _))) (by decide +kernel) (by decide +kernel)
  | 30, _ => b35_154
  | _ + 31, h => absurd h (by omega)
theorem bad35_5 : ∀ o, o < 31 → E.Bad 35 1306 (68, 1, 503501081) (155 + o)
  | 0, _ => DC.bad_dead geo8 facts cap optIn d5 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.tail _ (.tail _ (.head _))) (by decide +kernel) (by decide +kernel)
  | 1, _ => b35_156
  | 2, _ => b35_157
  | 3, _ => b35_158
  | 4, _ => b35_159
  | 5, _ => b35_160
  | 6, _ => b35_161
  | 7, _ => b35_162
  | 8, _ => b35_163
  | 9, _ => b35_164
  | 10, _ => b35_165
  | 11, _ => b35_166
  | 12, _ => b35_167
  | 13, _ => b35_168
  | 14, _ => b35_169
  | 15, _ => b35_170
  | 16, _ => b35_171
  | 17, _ => b35_172
  | 18, _ => b35_173
  | 19, _ => b35_174
  | 20, _ => b35_175
  | 21, _ => b35_176
  | 22, _ => b35_177
  | 23, _ => b35_178
  | 24, _ => b35_179
  | 25, _ => b35_180
  | 26, _ => b35_181
  | 27, _ => DC.bad_dead geo8 facts cap optIn d5 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.tail _ (.tail _ (.head _))) (by decide +kernel) (by decide +kernel)
  | 28, _ => b35_183
  | 29, _ => b35_184
  | 30, _ => b35_185
  | _ + 31, h => absurd h (by omega)
theorem bad35_6 : ∀ o, o < 31 → E.Bad 35 1306 (68, 1, 503501081) (186 + o)
  | 0, _ => b35_186
  | 1, _ => b35_187
  | 2, _ => b35_188
  | 3, _ => DC.bad_dead geo8 facts cap optIn d5 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.tail _ (.tail _ (.head _))) (by decide +kernel) (by decide +kernel)
  | 4, _ => b35_190
  | 5, _ => b35_191
  | 6, _ => b35_192
  | 7, _ => DC.bad_dead geo8 facts cap optIn d5 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.tail _ (.tail _ (.head _))) (by decide +kernel) (by decide +kernel)
  | 8, _ => b35_194
  | 9, _ => b35_195
  | 10, _ => b35_196
  | 11, _ => b35_197
  | 12, _ => b35_198
  | 13, _ => b35_199
  | 14, _ => b35_200
  | 15, _ => b35_201
  | 16, _ => b35_202
  | 17, _ => DC.bad_dead geo8 facts cap optIn d5 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.tail _ (.tail _ (.head _))) (by decide +kernel) (by decide +kernel)
  | 18, _ => b35_204
  | 19, _ => b35_205
  | 20, _ => DC.bad_dead geo8 facts cap optIn d6 (.head _) (.tail _ (.tail _ (.head _))) (by decide +kernel) (by decide +kernel)
  | 21, _ => b35_207
  | 22, _ => b35_208
  | 23, _ => DC.bad_dead geo8 facts cap optIn d6 (.tail _ (.head _)) (.tail _ (.tail _ (.head _))) (by decide +kernel) (by decide +kernel)
  | 24, _ => b35_210
  | 25, _ => b35_211
  | 26, _ => b35_212
  | 27, _ => DC.bad_dead geo8 facts cap optIn d6 (.tail _ (.tail _ (.head _))) (.tail _ (.tail _ (.head _))) (by decide +kernel) (by decide +kernel)
  | 28, _ => b35_214
  | 29, _ => b35_215
  | 30, _ => DC.bad_dead geo8 facts cap optIn d6 (.tail _ (.tail _ (.tail _ (.head _)))) (.tail _ (.tail _ (.head _))) (by decide +kernel) (by decide +kernel)
  | _ + 31, h => absurd h (by omega)
theorem bad35 (o : Nat) (h : o < E.Q) : E.Bad 35 1306 (68, 1, 503501081) o := by
  have h : o < 217 := h
  by_cases h0 : o < 31
  · have := bad35_0 (o - 0) (by omega); rwa [show 0 + (o - 0) = o by omega] at this
  by_cases h1 : o < 62
  · have := bad35_1 (o - 31) (by omega); rwa [show 31 + (o - 31) = o by omega] at this
  by_cases h2 : o < 93
  · have := bad35_2 (o - 62) (by omega); rwa [show 62 + (o - 62) = o by omega] at this
  by_cases h3 : o < 124
  · have := bad35_3 (o - 93) (by omega); rwa [show 93 + (o - 93) = o by omega] at this
  by_cases h4 : o < 155
  · have := bad35_4 (o - 124) (by omega); rwa [show 124 + (o - 124) = o by omega] at this
  by_cases h5 : o < 186
  · have := bad35_5 (o - 155) (by omega); rwa [show 155 + (o - 155) = o by omega] at this
  by_cases h6 : o < 217
  · have := bad35_6 (o - 186) (by omega); rwa [show 186 + (o - 186) = o by omega] at this
  omega
/-- lists of 35 types -/
theorem low35 (T : List (Ty 8)) (hT : MissL opt T) (hD : ∀ y, y ∈ T → E.In (code 8 (rel y))) (hl : T.length = 35) : 1306 < pairs (fun x y => (Ty.co x y : Int)) T :=
  DC.stage geo8 facts cap clu cov diag (n := 35) (s0 := (68, 1, 503501081)) (by decide +kernel) (by decide) bad35 T hT hD hl
end BookCrossing.K8.Small.E35
