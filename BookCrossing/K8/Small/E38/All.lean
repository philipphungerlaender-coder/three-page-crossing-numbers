import BookCrossing.K8.Small.E38.Dead0
import BookCrossing.K8.Small.E38.Dead1
import BookCrossing.K8.Small.E38.Dead2
import BookCrossing.K8.Small.E38.Dead3
import BookCrossing.K8.Small.E38.Dead4
import BookCrossing.K8.Small.E38.Dead5
import BookCrossing.K8.Small.E38.L38_0
import BookCrossing.K8.Small.E38.L38_1
import BookCrossing.K8.Small.E38.L38_2
import BookCrossing.K8.Small.E38.L38_3
import BookCrossing.K8.Small.E38.L38_4
import BookCrossing.K8.Small.E38.L38_5
import BookCrossing.K8.Small.E38.L38_6
import BookCrossing.K8.Small.E38.L38_7
import BookCrossing.K8.Small.E38.L38_8
import BookCrossing.K8.Small.E38.L38_9
import BookCrossing.K8.Small.E38.L38_10
import BookCrossing.K8.Small.E38.L38_11
import BookCrossing.K8.Small.E38.L38_12
import BookCrossing.K8.Small.E38.L38_13
import BookCrossing.K8.Small.E38.L38_14
import BookCrossing.K8.Small.E38.L38_15
import BookCrossing.K8.Small.E38.L38_16
import BookCrossing.K8.Small.E38.L38_17
import BookCrossing.K8.Small.E38.Live38_0
import BookCrossing.K8.Small.E38.Live38_1
import BookCrossing.K8.Small.E38.Live38_2
import BookCrossing.K8.Small.E38.Live38_3
import BookCrossing.K8.Small.E38.Live38_4
import BookCrossing.K8.Small.E38.Live38_5
import BookCrossing.K8.Small.E38.Live38_6
import BookCrossing.K8.Small.E38.Live38_7
import BookCrossing.K8.Small.E38.Live38_8
import BookCrossing.K8.Small.E38.Live38_9
import BookCrossing.K8.Small.E38.Bad38_0
import BookCrossing.K8.Small.E38.Bad38_1
import BookCrossing.K8.Small.E38.Bad38_2
import BookCrossing.K8.Small.E38.Bad38_3
/-! Lower bounds for lists of 36, 37, 38 types whose page functions belong to the set. -/
namespace BookCrossing.K8.Small.E38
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
  | 8, _ => ⟨_, _, (.head _), d8⟩
  | 9, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))), d0⟩
  | 10, _ => ⟨_, _, (.tail _ (.head _)), d8⟩
  | 11, _ => ⟨_, _, (.tail _ (.tail _ (.head _))), d8⟩
  | 12, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))), d0⟩
  | 13, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.head _)))), d8⟩
  | 14, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))), d8⟩
  | 15, _ => ⟨_, _, (.head _), d1⟩
  | 16, _ => ⟨_, _, (.tail _ (.head _)), d1⟩
  | 17, _ => ⟨_, _, (.tail _ (.tail _ (.head _))), d1⟩
  | 18, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.head _)))), d1⟩
  | 19, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))), d1⟩
  | 20, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))), d1⟩
  | 21, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))), d8⟩
  | 22, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))), d1⟩
  | 23, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))), d1⟩
  | 24, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))), d8⟩
  | 25, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))), d1⟩
  | 26, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))), d8⟩
  | 27, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))), d8⟩
  | 28, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))), d8⟩
  | 29, _ => ⟨_, _, (.head _), d9⟩
  | 30, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))), d1⟩
  | _ + 31, h => absurd h (by omega)
theorem dg1 : ∀ o, o < 31 → DC.Dg E (31 + o)
  | 0, _ => ⟨_, _, (.tail _ (.head _)), d9⟩
  | 1, _ => ⟨_, _, (.head _), d2⟩
  | 2, _ => ⟨_, _, (.tail _ (.head _)), d2⟩
  | 3, _ => ⟨_, _, (.tail _ (.tail _ (.head _))), d9⟩
  | 4, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.head _)))), d9⟩
  | 5, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))), d9⟩
  | 6, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))), d9⟩
  | 7, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))), d9⟩
  | 8, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))), d9⟩
  | 9, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))), d9⟩
  | 10, _ => ⟨_, _, (.tail _ (.tail _ (.head _))), d2⟩
  | 11, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.head _)))), d2⟩
  | 12, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))), d2⟩
  | 13, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))), d2⟩
  | 14, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))), d2⟩
  | 15, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))), d9⟩
  | 16, _ => ⟨_, _, (.head _), d10⟩
  | 17, _ => ⟨_, _, (.tail _ (.head _)), d10⟩
  | 18, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))), d2⟩
  | 19, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))), d2⟩
  | 20, _ => ⟨_, _, (.tail _ (.tail _ (.head _))), d10⟩
  | 21, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))), d2⟩
  | 22, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.head _)))), d10⟩
  | 23, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))), d10⟩
  | 24, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))), d10⟩
  | 25, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))), d10⟩
  | 26, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))), d10⟩
  | 27, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))), d10⟩
  | 28, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))), d10⟩
  | 29, _ => ⟨_, _, (.head _), d11⟩
  | 30, _ => ⟨_, _, (.tail _ (.head _)), d11⟩
  | _ + 31, h => absurd h (by omega)
theorem dg2 : ∀ o, o < 31 → DC.Dg E (62 + o)
  | 0, _ => ⟨_, _, (.tail _ (.tail _ (.head _))), d11⟩
  | 1, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.head _)))), d11⟩
  | 2, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))), d11⟩
  | 3, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))), d11⟩
  | 4, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))), d11⟩
  | 5, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))), d11⟩
  | 6, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))), d11⟩
  | 7, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))), d11⟩
  | 8, _ => ⟨_, _, (.head _), d12⟩
  | 9, _ => ⟨_, _, (.tail _ (.head _)), d12⟩
  | 10, _ => ⟨_, _, (.tail _ (.tail _ (.head _))), d12⟩
  | 11, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.head _)))), d12⟩
  | 12, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))), d12⟩
  | 13, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))), d12⟩
  | 14, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))), d12⟩
  | 15, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))), d12⟩
  | 16, _ => ⟨_, _, (.head _), d3⟩
  | 17, _ => ⟨_, _, (.tail _ (.head _)), d3⟩
  | 18, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))), d12⟩
  | 19, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))), d12⟩
  | 20, _ => ⟨_, _, (.head _), d13⟩
  | 21, _ => ⟨_, _, (.tail _ (.head _)), d13⟩
  | 22, _ => ⟨_, _, (.tail _ (.tail _ (.head _))), d13⟩
  | 23, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.head _)))), d13⟩
  | 24, _ => ⟨_, _, (.tail _ (.tail _ (.head _))), d3⟩
  | 25, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))), d13⟩
  | 26, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))), d13⟩
  | 27, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))), d13⟩
  | 28, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.head _)))), d3⟩
  | 29, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))), d13⟩
  | 30, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))), d13⟩
  | _ + 31, h => absurd h (by omega)
theorem dg3 : ∀ o, o < 31 → DC.Dg E (93 + o)
  | 0, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))), d13⟩
  | 1, _ => ⟨_, _, (.head _), d14⟩
  | 2, _ => ⟨_, _, (.tail _ (.head _)), d14⟩
  | 3, _ => ⟨_, _, (.tail _ (.tail _ (.head _))), d14⟩
  | 4, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.head _)))), d14⟩
  | 5, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))), d3⟩
  | 6, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))), d14⟩
  | 7, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))), d3⟩
  | 8, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))), d14⟩
  | 9, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))), d14⟩
  | 10, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))), d3⟩
  | 11, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))), d3⟩
  | 12, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))), d3⟩
  | 13, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))), d3⟩
  | 14, _ => ⟨_, _, (.head _), d4⟩
  | 15, _ => ⟨_, _, (.tail _ (.head _)), d4⟩
  | 16, _ => ⟨_, _, (.tail _ (.tail _ (.head _))), d4⟩
  | 17, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.head _)))), d4⟩
  | 18, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))), d14⟩
  | 19, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))), d4⟩
  | 20, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))), d14⟩
  | 21, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))), d14⟩
  | 22, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))), d4⟩
  | 23, _ => ⟨_, _, (.head _), d15⟩
  | 24, _ => ⟨_, _, (.tail _ (.head _)), d15⟩
  | 25, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))), d4⟩
  | 26, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))), d4⟩
  | 27, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))), d4⟩
  | 28, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))), d4⟩
  | 29, _ => ⟨_, _, (.head _), d5⟩
  | 30, _ => ⟨_, _, (.tail _ (.head _)), d5⟩
  | _ + 31, h => absurd h (by omega)
theorem dg4 : ∀ o, o < 31 → DC.Dg E (124 + o)
  | 0, _ => ⟨_, _, (.tail _ (.tail _ (.head _))), d15⟩
  | 1, _ => ⟨_, _, (.tail _ (.tail _ (.head _))), d5⟩
  | 2, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.head _)))), d5⟩
  | 3, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.head _)))), d15⟩
  | 4, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))), d5⟩
  | 5, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))), d15⟩
  | 6, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))), d15⟩
  | 7, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))), d15⟩
  | 8, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))), d15⟩
  | 9, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))), d5⟩
  | 10, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))), d15⟩
  | 11, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))), d5⟩
  | 12, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))), d5⟩
  | 13, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))), d15⟩
  | 14, _ => ⟨_, _, (.head _), d16⟩
  | 15, _ => ⟨_, _, (.tail _ (.head _)), d16⟩
  | 16, _ => ⟨_, _, (.tail _ (.tail _ (.head _))), d16⟩
  | 17, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.head _)))), d16⟩
  | 18, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))), d16⟩
  | 19, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))), d16⟩
  | 20, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))), d5⟩
  | 21, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))), d5⟩
  | 22, _ => ⟨_, _, (.head _), d6⟩
  | 23, _ => ⟨_, _, (.tail _ (.head _)), d6⟩
  | 24, _ => ⟨_, _, (.tail _ (.tail _ (.head _))), d6⟩
  | 25, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))), d16⟩
  | 26, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))), d16⟩
  | 27, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))), d16⟩
  | 28, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.head _)))), d6⟩
  | 29, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))), d6⟩
  | 30, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))), d16⟩
  | _ + 31, h => absurd h (by omega)
theorem dg5 : ∀ o, o < 31 → DC.Dg E (155 + o)
  | 0, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))), d6⟩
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
  | 26, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))), d6⟩
  | 27, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))), d6⟩
  | 28, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))), d19⟩
  | 29, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))), d19⟩
  | 30, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))), d19⟩
  | _ + 31, h => absurd h (by omega)
theorem dg6 : ∀ o, o < 31 → DC.Dg E (186 + o)
  | 0, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))), d19⟩
  | 1, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))), d19⟩
  | 2, _ => ⟨_, _, (.head _), d20⟩
  | 3, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))), d6⟩
  | 4, _ => ⟨_, _, (.tail _ (.head _)), d20⟩
  | 5, _ => ⟨_, _, (.tail _ (.tail _ (.head _))), d20⟩
  | 6, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.head _)))), d20⟩
  | 7, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))), d6⟩
  | 8, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))), d20⟩
  | 9, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))), d20⟩
  | 10, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))), d20⟩
  | 11, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))), d20⟩
  | 12, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))), d20⟩
  | 13, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))), d20⟩
  | 14, _ => ⟨_, _, (.head _), d21⟩
  | 15, _ => ⟨_, _, (.head _), d7⟩
  | 16, _ => ⟨_, _, (.tail _ (.head _)), d21⟩
  | 17, _ => ⟨_, _, (.tail _ (.head _)), d7⟩
  | 18, _ => ⟨_, _, (.tail _ (.tail _ (.head _))), d21⟩
  | 19, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.head _)))), d21⟩
  | 20, _ => ⟨_, _, (.tail _ (.tail _ (.head _))), d7⟩
  | 21, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))), d21⟩
  | 22, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))), d21⟩
  | 23, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.head _)))), d7⟩
  | 24, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))), d21⟩
  | 25, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))), d21⟩
  | 26, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))), d21⟩
  | 27, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))), d7⟩
  | 28, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))), d21⟩
  | 29, _ => ⟨_, _, (.head _), d22⟩
  | 30, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))), d7⟩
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
theorem bad36_0 : ∀ o, o < 31 → E.Bad 36 1384 (70, 1, 505997538) (0 + o)
  | 0, _ => DC.bad_dead geo8 facts cap optIn d0 (.head _) (.head _) (by decide +kernel) (by decide +kernel)
  | 1, _ => DC.bad_dead geo8 facts cap optIn d0 (.tail _ (.head _)) (.head _) (by decide +kernel) (by decide +kernel)
  | 2, _ => DC.bad_dead geo8 facts cap optIn d0 (.tail _ (.tail _ (.head _))) (.head _) (by decide +kernel) (by decide +kernel)
  | 3, _ => DC.bad_dead geo8 facts cap optIn d0 (.tail _ (.tail _ (.tail _ (.head _)))) (.head _) (by decide +kernel) (by decide +kernel)
  | 4, _ => DC.bad_dead geo8 facts cap optIn d0 (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.head _) (by decide +kernel) (by decide +kernel)
  | 5, _ => DC.bad_dead geo8 facts cap optIn d0 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.head _) (by decide +kernel) (by decide +kernel)
  | 6, _ => DC.bad_dead geo8 facts cap optIn d0 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.head _) (by decide +kernel) (by decide +kernel)
  | 7, _ => DC.bad_dead geo8 facts cap optIn d0 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.head _) (by decide +kernel) (by decide +kernel)
  | 8, _ => DC.bad_dead geo8 facts cap optIn d8 (.head _) (.head _) (by decide +kernel) (by decide +kernel)
  | 9, _ => DC.bad_dead geo8 facts cap optIn d0 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.head _) (by decide +kernel) (by decide +kernel)
  | 10, _ => DC.bad_dead geo8 facts cap optIn d8 (.tail _ (.head _)) (.head _) (by decide +kernel) (by decide +kernel)
  | 11, _ => DC.bad_dead geo8 facts cap optIn d8 (.tail _ (.tail _ (.head _))) (.head _) (by decide +kernel) (by decide +kernel)
  | 12, _ => DC.bad_dead geo8 facts cap optIn d0 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.head _) (by decide +kernel) (by decide +kernel)
  | 13, _ => DC.bad_dead geo8 facts cap optIn d8 (.tail _ (.tail _ (.tail _ (.head _)))) (.head _) (by decide +kernel) (by decide +kernel)
  | 14, _ => DC.bad_dead geo8 facts cap optIn d8 (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.head _) (by decide +kernel) (by decide +kernel)
  | 15, _ => DC.bad_dead geo8 facts cap optIn d1 (.head _) (.head _) (by decide +kernel) (by decide +kernel)
  | 16, _ => DC.bad_dead geo8 facts cap optIn d1 (.tail _ (.head _)) (.head _) (by decide +kernel) (by decide +kernel)
  | 17, _ => DC.bad_dead geo8 facts cap optIn d1 (.tail _ (.tail _ (.head _))) (.head _) (by decide +kernel) (by decide +kernel)
  | 18, _ => DC.bad_dead geo8 facts cap optIn d1 (.tail _ (.tail _ (.tail _ (.head _)))) (.head _) (by decide +kernel) (by decide +kernel)
  | 19, _ => DC.bad_dead geo8 facts cap optIn d1 (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.head _) (by decide +kernel) (by decide +kernel)
  | 20, _ => DC.bad_dead geo8 facts cap optIn d1 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.head _) (by decide +kernel) (by decide +kernel)
  | 21, _ => DC.bad_dead geo8 facts cap optIn d8 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.head _) (by decide +kernel) (by decide +kernel)
  | 22, _ => DC.bad_dead geo8 facts cap optIn d1 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.head _) (by decide +kernel) (by decide +kernel)
  | 23, _ => DC.bad_dead geo8 facts cap optIn d1 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.head _) (by decide +kernel) (by decide +kernel)
  | 24, _ => DC.bad_dead geo8 facts cap optIn d8 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.head _) (by decide +kernel) (by decide +kernel)
  | 25, _ => DC.bad_dead geo8 facts cap optIn d1 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.head _) (by decide +kernel) (by decide +kernel)
  | 26, _ => DC.bad_dead geo8 facts cap optIn d8 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.head _) (by decide +kernel) (by decide +kernel)
  | 27, _ => DC.bad_dead geo8 facts cap optIn d8 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.head _) (by decide +kernel) (by decide +kernel)
  | 28, _ => DC.bad_dead geo8 facts cap optIn d8 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.head _) (by decide +kernel) (by decide +kernel)
  | 29, _ => DC.bad_dead geo8 facts cap optIn d9 (.head _) (.head _) (by decide +kernel) (by decide +kernel)
  | 30, _ => DC.bad_dead geo8 facts cap optIn d1 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.head _) (by decide +kernel) (by decide +kernel)
  | _ + 31, h => absurd h (by omega)
theorem bad36_1 : ∀ o, o < 31 → E.Bad 36 1384 (70, 1, 505997538) (31 + o)
  | 0, _ => DC.bad_dead geo8 facts cap optIn d9 (.tail _ (.head _)) (.head _) (by decide +kernel) (by decide +kernel)
  | 1, _ => DC.bad_dead geo8 facts cap optIn d2 (.head _) (.head _) (by decide +kernel) (by decide +kernel)
  | 2, _ => DC.bad_dead geo8 facts cap optIn d2 (.tail _ (.head _)) (.head _) (by decide +kernel) (by decide +kernel)
  | 3, _ => DC.bad_dead geo8 facts cap optIn d9 (.tail _ (.tail _ (.head _))) (.head _) (by decide +kernel) (by decide +kernel)
  | 4, _ => DC.bad_dead geo8 facts cap optIn d9 (.tail _ (.tail _ (.tail _ (.head _)))) (.head _) (by decide +kernel) (by decide +kernel)
  | 5, _ => DC.bad_dead geo8 facts cap optIn d9 (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.head _) (by decide +kernel) (by decide +kernel)
  | 6, _ => DC.bad_dead geo8 facts cap optIn d9 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.head _) (by decide +kernel) (by decide +kernel)
  | 7, _ => DC.bad_dead geo8 facts cap optIn d9 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.head _) (by decide +kernel) (by decide +kernel)
  | 8, _ => DC.bad_dead geo8 facts cap optIn d9 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.head _) (by decide +kernel) (by decide +kernel)
  | 9, _ => DC.bad_dead geo8 facts cap optIn d9 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.head _) (by decide +kernel) (by decide +kernel)
  | 10, _ => DC.bad_dead geo8 facts cap optIn d2 (.tail _ (.tail _ (.head _))) (.head _) (by decide +kernel) (by decide +kernel)
  | 11, _ => DC.bad_dead geo8 facts cap optIn d2 (.tail _ (.tail _ (.tail _ (.head _)))) (.head _) (by decide +kernel) (by decide +kernel)
  | 12, _ => DC.bad_dead geo8 facts cap optIn d2 (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.head _) (by decide +kernel) (by decide +kernel)
  | 13, _ => DC.bad_dead geo8 facts cap optIn d2 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.head _) (by decide +kernel) (by decide +kernel)
  | 14, _ => DC.bad_dead geo8 facts cap optIn d2 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.head _) (by decide +kernel) (by decide +kernel)
  | 15, _ => DC.bad_dead geo8 facts cap optIn d9 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.head _) (by decide +kernel) (by decide +kernel)
  | 16, _ => DC.bad_dead geo8 facts cap optIn d10 (.head _) (.head _) (by decide +kernel) (by decide +kernel)
  | 17, _ => DC.bad_dead geo8 facts cap optIn d10 (.tail _ (.head _)) (.head _) (by decide +kernel) (by decide +kernel)
  | 18, _ => DC.bad_dead geo8 facts cap optIn d2 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.head _) (by decide +kernel) (by decide +kernel)
  | 19, _ => DC.bad_dead geo8 facts cap optIn d2 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.head _) (by decide +kernel) (by decide +kernel)
  | 20, _ => DC.bad_dead geo8 facts cap optIn d10 (.tail _ (.tail _ (.head _))) (.head _) (by decide +kernel) (by decide +kernel)
  | 21, _ => DC.bad_dead geo8 facts cap optIn d2 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.head _) (by decide +kernel) (by decide +kernel)
  | 22, _ => DC.bad_dead geo8 facts cap optIn d10 (.tail _ (.tail _ (.tail _ (.head _)))) (.head _) (by decide +kernel) (by decide +kernel)
  | 23, _ => DC.bad_dead geo8 facts cap optIn d10 (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.head _) (by decide +kernel) (by decide +kernel)
  | 24, _ => DC.bad_dead geo8 facts cap optIn d10 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.head _) (by decide +kernel) (by decide +kernel)
  | 25, _ => DC.bad_dead geo8 facts cap optIn d10 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.head _) (by decide +kernel) (by decide +kernel)
  | 26, _ => DC.bad_dead geo8 facts cap optIn d10 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.head _) (by decide +kernel) (by decide +kernel)
  | 27, _ => DC.bad_dead geo8 facts cap optIn d10 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.head _) (by decide +kernel) (by decide +kernel)
  | 28, _ => DC.bad_dead geo8 facts cap optIn d10 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.head _) (by decide +kernel) (by decide +kernel)
  | 29, _ => DC.bad_dead geo8 facts cap optIn d11 (.head _) (.head _) (by decide +kernel) (by decide +kernel)
  | 30, _ => DC.bad_dead geo8 facts cap optIn d11 (.tail _ (.head _)) (.head _) (by decide +kernel) (by decide +kernel)
  | _ + 31, h => absurd h (by omega)
theorem bad36_2 : ∀ o, o < 31 → E.Bad 36 1384 (70, 1, 505997538) (62 + o)
  | 0, _ => DC.bad_dead geo8 facts cap optIn d11 (.tail _ (.tail _ (.head _))) (.head _) (by decide +kernel) (by decide +kernel)
  | 1, _ => DC.bad_dead geo8 facts cap optIn d11 (.tail _ (.tail _ (.tail _ (.head _)))) (.head _) (by decide +kernel) (by decide +kernel)
  | 2, _ => DC.bad_dead geo8 facts cap optIn d11 (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.head _) (by decide +kernel) (by decide +kernel)
  | 3, _ => DC.bad_dead geo8 facts cap optIn d11 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.head _) (by decide +kernel) (by decide +kernel)
  | 4, _ => DC.bad_dead geo8 facts cap optIn d11 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.head _) (by decide +kernel) (by decide +kernel)
  | 5, _ => DC.bad_dead geo8 facts cap optIn d11 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.head _) (by decide +kernel) (by decide +kernel)
  | 6, _ => DC.bad_dead geo8 facts cap optIn d11 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.head _) (by decide +kernel) (by decide +kernel)
  | 7, _ => DC.bad_dead geo8 facts cap optIn d11 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.head _) (by decide +kernel) (by decide +kernel)
  | 8, _ => DC.bad_dead geo8 facts cap optIn d12 (.head _) (.head _) (by decide +kernel) (by decide +kernel)
  | 9, _ => DC.bad_dead geo8 facts cap optIn d12 (.tail _ (.head _)) (.head _) (by decide +kernel) (by decide +kernel)
  | 10, _ => DC.bad_dead geo8 facts cap optIn d12 (.tail _ (.tail _ (.head _))) (.head _) (by decide +kernel) (by decide +kernel)
  | 11, _ => DC.bad_dead geo8 facts cap optIn d12 (.tail _ (.tail _ (.tail _ (.head _)))) (.head _) (by decide +kernel) (by decide +kernel)
  | 12, _ => DC.bad_dead geo8 facts cap optIn d12 (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.head _) (by decide +kernel) (by decide +kernel)
  | 13, _ => DC.bad_dead geo8 facts cap optIn d12 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.head _) (by decide +kernel) (by decide +kernel)
  | 14, _ => DC.bad_dead geo8 facts cap optIn d12 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.head _) (by decide +kernel) (by decide +kernel)
  | 15, _ => DC.bad_dead geo8 facts cap optIn d12 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.head _) (by decide +kernel) (by decide +kernel)
  | 16, _ => DC.bad_dead geo8 facts cap optIn d3 (.head _) (.head _) (by decide +kernel) (by decide +kernel)
  | 17, _ => DC.bad_dead geo8 facts cap optIn d3 (.tail _ (.head _)) (.head _) (by decide +kernel) (by decide +kernel)
  | 18, _ => DC.bad_dead geo8 facts cap optIn d12 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.head _) (by decide +kernel) (by decide +kernel)
  | 19, _ => DC.bad_dead geo8 facts cap optIn d12 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.head _) (by decide +kernel) (by decide +kernel)
  | 20, _ => DC.bad_dead geo8 facts cap optIn d13 (.head _) (.head _) (by decide +kernel) (by decide +kernel)
  | 21, _ => DC.bad_dead geo8 facts cap optIn d13 (.tail _ (.head _)) (.head _) (by decide +kernel) (by decide +kernel)
  | 22, _ => DC.bad_dead geo8 facts cap optIn d13 (.tail _ (.tail _ (.head _))) (.head _) (by decide +kernel) (by decide +kernel)
  | 23, _ => DC.bad_dead geo8 facts cap optIn d13 (.tail _ (.tail _ (.tail _ (.head _)))) (.head _) (by decide +kernel) (by decide +kernel)
  | 24, _ => DC.bad_dead geo8 facts cap optIn d3 (.tail _ (.tail _ (.head _))) (.head _) (by decide +kernel) (by decide +kernel)
  | 25, _ => DC.bad_dead geo8 facts cap optIn d13 (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.head _) (by decide +kernel) (by decide +kernel)
  | 26, _ => DC.bad_dead geo8 facts cap optIn d13 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.head _) (by decide +kernel) (by decide +kernel)
  | 27, _ => DC.bad_dead geo8 facts cap optIn d13 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.head _) (by decide +kernel) (by decide +kernel)
  | 28, _ => DC.bad_dead geo8 facts cap optIn d3 (.tail _ (.tail _ (.tail _ (.head _)))) (.head _) (by decide +kernel) (by decide +kernel)
  | 29, _ => DC.bad_dead geo8 facts cap optIn d13 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.head _) (by decide +kernel) (by decide +kernel)
  | 30, _ => DC.bad_dead geo8 facts cap optIn d13 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.head _) (by decide +kernel) (by decide +kernel)
  | _ + 31, h => absurd h (by omega)
theorem bad36_3 : ∀ o, o < 31 → E.Bad 36 1384 (70, 1, 505997538) (93 + o)
  | 0, _ => DC.bad_dead geo8 facts cap optIn d13 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.head _) (by decide +kernel) (by decide +kernel)
  | 1, _ => DC.bad_dead geo8 facts cap optIn d14 (.head _) (.head _) (by decide +kernel) (by decide +kernel)
  | 2, _ => DC.bad_dead geo8 facts cap optIn d14 (.tail _ (.head _)) (.head _) (by decide +kernel) (by decide +kernel)
  | 3, _ => DC.bad_dead geo8 facts cap optIn d14 (.tail _ (.tail _ (.head _))) (.head _) (by decide +kernel) (by decide +kernel)
  | 4, _ => DC.bad_dead geo8 facts cap optIn d14 (.tail _ (.tail _ (.tail _ (.head _)))) (.head _) (by decide +kernel) (by decide +kernel)
  | 5, _ => DC.bad_dead geo8 facts cap optIn d3 (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.head _) (by decide +kernel) (by decide +kernel)
  | 6, _ => DC.bad_dead geo8 facts cap optIn d14 (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.head _) (by decide +kernel) (by decide +kernel)
  | 7, _ => DC.bad_dead geo8 facts cap optIn d3 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.head _) (by decide +kernel) (by decide +kernel)
  | 8, _ => DC.bad_dead geo8 facts cap optIn d14 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.head _) (by decide +kernel) (by decide +kernel)
  | 9, _ => DC.bad_dead geo8 facts cap optIn d14 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.head _) (by decide +kernel) (by decide +kernel)
  | 10, _ => DC.bad_dead geo8 facts cap optIn d3 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.head _) (by decide +kernel) (by decide +kernel)
  | 11, _ => DC.bad_dead geo8 facts cap optIn d3 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.head _) (by decide +kernel) (by decide +kernel)
  | 12, _ => DC.bad_dead geo8 facts cap optIn d3 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.head _) (by decide +kernel) (by decide +kernel)
  | 13, _ => DC.bad_dead geo8 facts cap optIn d3 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.head _) (by decide +kernel) (by decide +kernel)
  | 14, _ => DC.bad_dead geo8 facts cap optIn d4 (.head _) (.head _) (by decide +kernel) (by decide +kernel)
  | 15, _ => DC.bad_dead geo8 facts cap optIn d4 (.tail _ (.head _)) (.head _) (by decide +kernel) (by decide +kernel)
  | 16, _ => DC.bad_dead geo8 facts cap optIn d4 (.tail _ (.tail _ (.head _))) (.head _) (by decide +kernel) (by decide +kernel)
  | 17, _ => DC.bad_dead geo8 facts cap optIn d4 (.tail _ (.tail _ (.tail _ (.head _)))) (.head _) (by decide +kernel) (by decide +kernel)
  | 18, _ => DC.bad_dead geo8 facts cap optIn d14 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.head _) (by decide +kernel) (by decide +kernel)
  | 19, _ => DC.bad_dead geo8 facts cap optIn d4 (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.head _) (by decide +kernel) (by decide +kernel)
  | 20, _ => DC.bad_dead geo8 facts cap optIn d14 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.head _) (by decide +kernel) (by decide +kernel)
  | 21, _ => DC.bad_dead geo8 facts cap optIn d14 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.head _) (by decide +kernel) (by decide +kernel)
  | 22, _ => DC.bad_dead geo8 facts cap optIn d4 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.head _) (by decide +kernel) (by decide +kernel)
  | 23, _ => DC.bad_dead geo8 facts cap optIn d15 (.head _) (.head _) (by decide +kernel) (by decide +kernel)
  | 24, _ => DC.bad_dead geo8 facts cap optIn d15 (.tail _ (.head _)) (.head _) (by decide +kernel) (by decide +kernel)
  | 25, _ => DC.bad_dead geo8 facts cap optIn d4 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.head _) (by decide +kernel) (by decide +kernel)
  | 26, _ => DC.bad_dead geo8 facts cap optIn d4 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.head _) (by decide +kernel) (by decide +kernel)
  | 27, _ => DC.bad_dead geo8 facts cap optIn d4 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.head _) (by decide +kernel) (by decide +kernel)
  | 28, _ => DC.bad_dead geo8 facts cap optIn d4 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.head _) (by decide +kernel) (by decide +kernel)
  | 29, _ => DC.bad_dead geo8 facts cap optIn d5 (.head _) (.head _) (by decide +kernel) (by decide +kernel)
  | 30, _ => DC.bad_dead geo8 facts cap optIn d5 (.tail _ (.head _)) (.head _) (by decide +kernel) (by decide +kernel)
  | _ + 31, h => absurd h (by omega)
theorem bad36_4 : ∀ o, o < 31 → E.Bad 36 1384 (70, 1, 505997538) (124 + o)
  | 0, _ => DC.bad_dead geo8 facts cap optIn d15 (.tail _ (.tail _ (.head _))) (.head _) (by decide +kernel) (by decide +kernel)
  | 1, _ => DC.bad_dead geo8 facts cap optIn d5 (.tail _ (.tail _ (.head _))) (.head _) (by decide +kernel) (by decide +kernel)
  | 2, _ => DC.bad_dead geo8 facts cap optIn d5 (.tail _ (.tail _ (.tail _ (.head _)))) (.head _) (by decide +kernel) (by decide +kernel)
  | 3, _ => DC.bad_dead geo8 facts cap optIn d15 (.tail _ (.tail _ (.tail _ (.head _)))) (.head _) (by decide +kernel) (by decide +kernel)
  | 4, _ => DC.bad_dead geo8 facts cap optIn d5 (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.head _) (by decide +kernel) (by decide +kernel)
  | 5, _ => DC.bad_dead geo8 facts cap optIn d15 (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.head _) (by decide +kernel) (by decide +kernel)
  | 6, _ => DC.bad_dead geo8 facts cap optIn d15 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.head _) (by decide +kernel) (by decide +kernel)
  | 7, _ => DC.bad_dead geo8 facts cap optIn d15 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.head _) (by decide +kernel) (by decide +kernel)
  | 8, _ => DC.bad_dead geo8 facts cap optIn d15 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.head _) (by decide +kernel) (by decide +kernel)
  | 9, _ => DC.bad_dead geo8 facts cap optIn d5 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.head _) (by decide +kernel) (by decide +kernel)
  | 10, _ => DC.bad_dead geo8 facts cap optIn d15 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.head _) (by decide +kernel) (by decide +kernel)
  | 11, _ => DC.bad_dead geo8 facts cap optIn d5 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.head _) (by decide +kernel) (by decide +kernel)
  | 12, _ => DC.bad_dead geo8 facts cap optIn d5 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.head _) (by decide +kernel) (by decide +kernel)
  | 13, _ => DC.bad_dead geo8 facts cap optIn d15 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.head _) (by decide +kernel) (by decide +kernel)
  | 14, _ => DC.bad_dead geo8 facts cap optIn d16 (.head _) (.head _) (by decide +kernel) (by decide +kernel)
  | 15, _ => DC.bad_dead geo8 facts cap optIn d16 (.tail _ (.head _)) (.head _) (by decide +kernel) (by decide +kernel)
  | 16, _ => DC.bad_dead geo8 facts cap optIn d16 (.tail _ (.tail _ (.head _))) (.head _) (by decide +kernel) (by decide +kernel)
  | 17, _ => DC.bad_dead geo8 facts cap optIn d16 (.tail _ (.tail _ (.tail _ (.head _)))) (.head _) (by decide +kernel) (by decide +kernel)
  | 18, _ => DC.bad_dead geo8 facts cap optIn d16 (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.head _) (by decide +kernel) (by decide +kernel)
  | 19, _ => DC.bad_dead geo8 facts cap optIn d16 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.head _) (by decide +kernel) (by decide +kernel)
  | 20, _ => DC.bad_dead geo8 facts cap optIn d5 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.head _) (by decide +kernel) (by decide +kernel)
  | 21, _ => DC.bad_dead geo8 facts cap optIn d5 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.head _) (by decide +kernel) (by decide +kernel)
  | 22, _ => DC.bad_dead geo8 facts cap optIn d6 (.head _) (.head _) (by decide +kernel) (by decide +kernel)
  | 23, _ => DC.bad_dead geo8 facts cap optIn d6 (.tail _ (.head _)) (.head _) (by decide +kernel) (by decide +kernel)
  | 24, _ => DC.bad_dead geo8 facts cap optIn d6 (.tail _ (.tail _ (.head _))) (.head _) (by decide +kernel) (by decide +kernel)
  | 25, _ => DC.bad_dead geo8 facts cap optIn d16 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.head _) (by decide +kernel) (by decide +kernel)
  | 26, _ => DC.bad_dead geo8 facts cap optIn d16 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.head _) (by decide +kernel) (by decide +kernel)
  | 27, _ => DC.bad_dead geo8 facts cap optIn d16 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.head _) (by decide +kernel) (by decide +kernel)
  | 28, _ => DC.bad_dead geo8 facts cap optIn d6 (.tail _ (.tail _ (.tail _ (.head _)))) (.head _) (by decide +kernel) (by decide +kernel)
  | 29, _ => DC.bad_dead geo8 facts cap optIn d6 (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.head _) (by decide +kernel) (by decide +kernel)
  | 30, _ => DC.bad_dead geo8 facts cap optIn d16 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.head _) (by decide +kernel) (by decide +kernel)
  | _ + 31, h => absurd h (by omega)
theorem bad36_5 : ∀ o, o < 31 → E.Bad 36 1384 (70, 1, 505997538) (155 + o)
  | 0, _ => DC.bad_dead geo8 facts cap optIn d6 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.head _) (by decide +kernel) (by decide +kernel)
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
  | 26, _ => DC.bad_dead geo8 facts cap optIn d6 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.head _) (by decide +kernel) (by decide +kernel)
  | 27, _ => DC.bad_dead geo8 facts cap optIn d6 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.head _) (by decide +kernel) (by decide +kernel)
  | 28, _ => DC.bad_dead geo8 facts cap optIn d19 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.head _) (by decide +kernel) (by decide +kernel)
  | 29, _ => DC.bad_dead geo8 facts cap optIn d19 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.head _) (by decide +kernel) (by decide +kernel)
  | 30, _ => DC.bad_dead geo8 facts cap optIn d19 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.head _) (by decide +kernel) (by decide +kernel)
  | _ + 31, h => absurd h (by omega)
theorem bad36_6 : ∀ o, o < 31 → E.Bad 36 1384 (70, 1, 505997538) (186 + o)
  | 0, _ => DC.bad_dead geo8 facts cap optIn d19 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.head _) (by decide +kernel) (by decide +kernel)
  | 1, _ => DC.bad_dead geo8 facts cap optIn d19 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.head _) (by decide +kernel) (by decide +kernel)
  | 2, _ => DC.bad_dead geo8 facts cap optIn d20 (.head _) (.head _) (by decide +kernel) (by decide +kernel)
  | 3, _ => DC.bad_dead geo8 facts cap optIn d6 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.head _) (by decide +kernel) (by decide +kernel)
  | 4, _ => DC.bad_dead geo8 facts cap optIn d20 (.tail _ (.head _)) (.head _) (by decide +kernel) (by decide +kernel)
  | 5, _ => DC.bad_dead geo8 facts cap optIn d20 (.tail _ (.tail _ (.head _))) (.head _) (by decide +kernel) (by decide +kernel)
  | 6, _ => DC.bad_dead geo8 facts cap optIn d20 (.tail _ (.tail _ (.tail _ (.head _)))) (.head _) (by decide +kernel) (by decide +kernel)
  | 7, _ => DC.bad_dead geo8 facts cap optIn d6 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.head _) (by decide +kernel) (by decide +kernel)
  | 8, _ => DC.bad_dead geo8 facts cap optIn d20 (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.head _) (by decide +kernel) (by decide +kernel)
  | 9, _ => DC.bad_dead geo8 facts cap optIn d20 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.head _) (by decide +kernel) (by decide +kernel)
  | 10, _ => DC.bad_dead geo8 facts cap optIn d20 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.head _) (by decide +kernel) (by decide +kernel)
  | 11, _ => DC.bad_dead geo8 facts cap optIn d20 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.head _) (by decide +kernel) (by decide +kernel)
  | 12, _ => DC.bad_dead geo8 facts cap optIn d20 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.head _) (by decide +kernel) (by decide +kernel)
  | 13, _ => DC.bad_dead geo8 facts cap optIn d20 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.head _) (by decide +kernel) (by decide +kernel)
  | 14, _ => DC.bad_dead geo8 facts cap optIn d21 (.head _) (.head _) (by decide +kernel) (by decide +kernel)
  | 15, _ => DC.bad_dead geo8 facts cap optIn d7 (.head _) (.head _) (by decide +kernel) (by decide +kernel)
  | 16, _ => DC.bad_dead geo8 facts cap optIn d21 (.tail _ (.head _)) (.head _) (by decide +kernel) (by decide +kernel)
  | 17, _ => DC.bad_dead geo8 facts cap optIn d7 (.tail _ (.head _)) (.head _) (by decide +kernel) (by decide +kernel)
  | 18, _ => DC.bad_dead geo8 facts cap optIn d21 (.tail _ (.tail _ (.head _))) (.head _) (by decide +kernel) (by decide +kernel)
  | 19, _ => DC.bad_dead geo8 facts cap optIn d21 (.tail _ (.tail _ (.tail _ (.head _)))) (.head _) (by decide +kernel) (by decide +kernel)
  | 20, _ => DC.bad_dead geo8 facts cap optIn d7 (.tail _ (.tail _ (.head _))) (.head _) (by decide +kernel) (by decide +kernel)
  | 21, _ => DC.bad_dead geo8 facts cap optIn d21 (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.head _) (by decide +kernel) (by decide +kernel)
  | 22, _ => DC.bad_dead geo8 facts cap optIn d21 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.head _) (by decide +kernel) (by decide +kernel)
  | 23, _ => DC.bad_dead geo8 facts cap optIn d7 (.tail _ (.tail _ (.tail _ (.head _)))) (.head _) (by decide +kernel) (by decide +kernel)
  | 24, _ => DC.bad_dead geo8 facts cap optIn d21 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.head _) (by decide +kernel) (by decide +kernel)
  | 25, _ => DC.bad_dead geo8 facts cap optIn d21 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.head _) (by decide +kernel) (by decide +kernel)
  | 26, _ => DC.bad_dead geo8 facts cap optIn d21 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.head _) (by decide +kernel) (by decide +kernel)
  | 27, _ => DC.bad_dead geo8 facts cap optIn d7 (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.head _) (by decide +kernel) (by decide +kernel)
  | 28, _ => DC.bad_dead geo8 facts cap optIn d21 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.head _) (by decide +kernel) (by decide +kernel)
  | 29, _ => DC.bad_dead geo8 facts cap optIn d22 (.head _) (.head _) (by decide +kernel) (by decide +kernel)
  | 30, _ => DC.bad_dead geo8 facts cap optIn d7 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.head _) (by decide +kernel) (by decide +kernel)
  | _ + 31, h => absurd h (by omega)
theorem bad36 (o : Nat) (h : o < E.Q) : E.Bad 36 1384 (70, 1, 505997538) o := by
  have h : o < 217 := h
  by_cases h0 : o < 31
  · have := bad36_0 (o - 0) (by omega); rwa [show 0 + (o - 0) = o by omega] at this
  by_cases h1 : o < 62
  · have := bad36_1 (o - 31) (by omega); rwa [show 31 + (o - 31) = o by omega] at this
  by_cases h2 : o < 93
  · have := bad36_2 (o - 62) (by omega); rwa [show 62 + (o - 62) = o by omega] at this
  by_cases h3 : o < 124
  · have := bad36_3 (o - 93) (by omega); rwa [show 93 + (o - 93) = o by omega] at this
  by_cases h4 : o < 155
  · have := bad36_4 (o - 124) (by omega); rwa [show 124 + (o - 124) = o by omega] at this
  by_cases h5 : o < 186
  · have := bad36_5 (o - 155) (by omega); rwa [show 155 + (o - 155) = o by omega] at this
  by_cases h6 : o < 217
  · have := bad36_6 (o - 186) (by omega); rwa [show 186 + (o - 186) = o by omega] at this
  omega
/-- lists of 36 types -/
theorem low36 (T : List (Ty 8)) (hT : MissL opt T) (hD : ∀ y, y ∈ T → E.In (code 8 (rel y))) (hl : T.length = 36) : 1384 < pairs (fun x y => (Ty.co x y : Int)) T :=
  DC.stage geo8 facts cap clu cov diag (n := 36) (s0 := (70, 1, 505997538)) (by decide +kernel) (by decide) bad36 T hT hD hl
theorem bad37_0 : ∀ o, o < 31 → E.Bad 37 1466 (72, 1, 506996717) (0 + o)
  | 0, _ => DC.bad_dead geo8 facts cap optIn d0 (.head _) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 1, _ => DC.bad_dead geo8 facts cap optIn d0 (.tail _ (.head _)) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 2, _ => DC.bad_dead geo8 facts cap optIn d0 (.tail _ (.tail _ (.head _))) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 3, _ => DC.bad_dead geo8 facts cap optIn d0 (.tail _ (.tail _ (.tail _ (.head _)))) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 4, _ => DC.bad_dead geo8 facts cap optIn d0 (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 5, _ => DC.bad_dead geo8 facts cap optIn d0 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 6, _ => DC.bad_dead geo8 facts cap optIn d0 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 7, _ => DC.bad_dead geo8 facts cap optIn d0 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 8, _ => DC.bad_dead geo8 facts cap optIn d8 (.head _) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 9, _ => DC.bad_dead geo8 facts cap optIn d0 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 10, _ => DC.bad_dead geo8 facts cap optIn d8 (.tail _ (.head _)) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 11, _ => DC.bad_dead geo8 facts cap optIn d8 (.tail _ (.tail _ (.head _))) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 12, _ => DC.bad_dead geo8 facts cap optIn d0 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 13, _ => DC.bad_dead geo8 facts cap optIn d8 (.tail _ (.tail _ (.tail _ (.head _)))) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 14, _ => DC.bad_dead geo8 facts cap optIn d8 (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 15, _ => DC.bad_dead geo8 facts cap optIn d1 (.head _) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 16, _ => DC.bad_dead geo8 facts cap optIn d1 (.tail _ (.head _)) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 17, _ => DC.bad_dead geo8 facts cap optIn d1 (.tail _ (.tail _ (.head _))) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 18, _ => DC.bad_dead geo8 facts cap optIn d1 (.tail _ (.tail _ (.tail _ (.head _)))) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 19, _ => DC.bad_dead geo8 facts cap optIn d1 (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 20, _ => DC.bad_dead geo8 facts cap optIn d1 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 21, _ => DC.bad_dead geo8 facts cap optIn d8 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 22, _ => DC.bad_dead geo8 facts cap optIn d1 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 23, _ => DC.bad_dead geo8 facts cap optIn d1 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 24, _ => DC.bad_dead geo8 facts cap optIn d8 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 25, _ => DC.bad_dead geo8 facts cap optIn d1 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 26, _ => DC.bad_dead geo8 facts cap optIn d8 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 27, _ => DC.bad_dead geo8 facts cap optIn d8 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 28, _ => DC.bad_dead geo8 facts cap optIn d8 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 29, _ => DC.bad_dead geo8 facts cap optIn d9 (.head _) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 30, _ => DC.bad_dead geo8 facts cap optIn d1 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | _ + 31, h => absurd h (by omega)
theorem bad37_1 : ∀ o, o < 31 → E.Bad 37 1466 (72, 1, 506996717) (31 + o)
  | 0, _ => DC.bad_dead geo8 facts cap optIn d9 (.tail _ (.head _)) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 1, _ => DC.bad_dead geo8 facts cap optIn d2 (.head _) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 2, _ => DC.bad_dead geo8 facts cap optIn d2 (.tail _ (.head _)) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 3, _ => DC.bad_dead geo8 facts cap optIn d9 (.tail _ (.tail _ (.head _))) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 4, _ => DC.bad_dead geo8 facts cap optIn d9 (.tail _ (.tail _ (.tail _ (.head _)))) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 5, _ => DC.bad_dead geo8 facts cap optIn d9 (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 6, _ => DC.bad_dead geo8 facts cap optIn d9 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 7, _ => DC.bad_dead geo8 facts cap optIn d9 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 8, _ => DC.bad_dead geo8 facts cap optIn d9 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 9, _ => DC.bad_dead geo8 facts cap optIn d9 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 10, _ => DC.bad_dead geo8 facts cap optIn d2 (.tail _ (.tail _ (.head _))) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 11, _ => DC.bad_dead geo8 facts cap optIn d2 (.tail _ (.tail _ (.tail _ (.head _)))) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 12, _ => DC.bad_dead geo8 facts cap optIn d2 (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 13, _ => DC.bad_dead geo8 facts cap optIn d2 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 14, _ => DC.bad_dead geo8 facts cap optIn d2 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 15, _ => DC.bad_dead geo8 facts cap optIn d9 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 16, _ => DC.bad_dead geo8 facts cap optIn d10 (.head _) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 17, _ => DC.bad_dead geo8 facts cap optIn d10 (.tail _ (.head _)) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 18, _ => DC.bad_dead geo8 facts cap optIn d2 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 19, _ => DC.bad_dead geo8 facts cap optIn d2 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 20, _ => DC.bad_dead geo8 facts cap optIn d10 (.tail _ (.tail _ (.head _))) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 21, _ => DC.bad_dead geo8 facts cap optIn d2 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 22, _ => DC.bad_dead geo8 facts cap optIn d10 (.tail _ (.tail _ (.tail _ (.head _)))) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 23, _ => DC.bad_dead geo8 facts cap optIn d10 (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 24, _ => DC.bad_dead geo8 facts cap optIn d10 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 25, _ => DC.bad_dead geo8 facts cap optIn d10 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 26, _ => DC.bad_dead geo8 facts cap optIn d10 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 27, _ => DC.bad_dead geo8 facts cap optIn d10 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 28, _ => DC.bad_dead geo8 facts cap optIn d10 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 29, _ => DC.bad_dead geo8 facts cap optIn d11 (.head _) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 30, _ => DC.bad_dead geo8 facts cap optIn d11 (.tail _ (.head _)) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | _ + 31, h => absurd h (by omega)
theorem bad37_2 : ∀ o, o < 31 → E.Bad 37 1466 (72, 1, 506996717) (62 + o)
  | 0, _ => DC.bad_dead geo8 facts cap optIn d11 (.tail _ (.tail _ (.head _))) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 1, _ => DC.bad_dead geo8 facts cap optIn d11 (.tail _ (.tail _ (.tail _ (.head _)))) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 2, _ => DC.bad_dead geo8 facts cap optIn d11 (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 3, _ => DC.bad_dead geo8 facts cap optIn d11 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 4, _ => DC.bad_dead geo8 facts cap optIn d11 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 5, _ => DC.bad_dead geo8 facts cap optIn d11 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 6, _ => DC.bad_dead geo8 facts cap optIn d11 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 7, _ => DC.bad_dead geo8 facts cap optIn d11 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 8, _ => DC.bad_dead geo8 facts cap optIn d12 (.head _) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 9, _ => DC.bad_dead geo8 facts cap optIn d12 (.tail _ (.head _)) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 10, _ => DC.bad_dead geo8 facts cap optIn d12 (.tail _ (.tail _ (.head _))) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 11, _ => DC.bad_dead geo8 facts cap optIn d12 (.tail _ (.tail _ (.tail _ (.head _)))) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 12, _ => DC.bad_dead geo8 facts cap optIn d12 (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 13, _ => DC.bad_dead geo8 facts cap optIn d12 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 14, _ => DC.bad_dead geo8 facts cap optIn d12 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 15, _ => DC.bad_dead geo8 facts cap optIn d12 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 16, _ => DC.bad_dead geo8 facts cap optIn d3 (.head _) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 17, _ => DC.bad_dead geo8 facts cap optIn d3 (.tail _ (.head _)) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 18, _ => DC.bad_dead geo8 facts cap optIn d12 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 19, _ => DC.bad_dead geo8 facts cap optIn d12 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 20, _ => DC.bad_dead geo8 facts cap optIn d13 (.head _) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 21, _ => DC.bad_dead geo8 facts cap optIn d13 (.tail _ (.head _)) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 22, _ => DC.bad_dead geo8 facts cap optIn d13 (.tail _ (.tail _ (.head _))) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 23, _ => DC.bad_dead geo8 facts cap optIn d13 (.tail _ (.tail _ (.tail _ (.head _)))) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 24, _ => DC.bad_dead geo8 facts cap optIn d3 (.tail _ (.tail _ (.head _))) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 25, _ => DC.bad_dead geo8 facts cap optIn d13 (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 26, _ => DC.bad_dead geo8 facts cap optIn d13 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 27, _ => DC.bad_dead geo8 facts cap optIn d13 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 28, _ => DC.bad_dead geo8 facts cap optIn d3 (.tail _ (.tail _ (.tail _ (.head _)))) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 29, _ => DC.bad_dead geo8 facts cap optIn d13 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 30, _ => DC.bad_dead geo8 facts cap optIn d13 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | _ + 31, h => absurd h (by omega)
theorem bad37_3 : ∀ o, o < 31 → E.Bad 37 1466 (72, 1, 506996717) (93 + o)
  | 0, _ => DC.bad_dead geo8 facts cap optIn d13 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 1, _ => DC.bad_dead geo8 facts cap optIn d14 (.head _) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 2, _ => DC.bad_dead geo8 facts cap optIn d14 (.tail _ (.head _)) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 3, _ => DC.bad_dead geo8 facts cap optIn d14 (.tail _ (.tail _ (.head _))) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 4, _ => DC.bad_dead geo8 facts cap optIn d14 (.tail _ (.tail _ (.tail _ (.head _)))) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 5, _ => DC.bad_dead geo8 facts cap optIn d3 (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 6, _ => DC.bad_dead geo8 facts cap optIn d14 (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 7, _ => DC.bad_dead geo8 facts cap optIn d3 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 8, _ => DC.bad_dead geo8 facts cap optIn d14 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 9, _ => DC.bad_dead geo8 facts cap optIn d14 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 10, _ => DC.bad_dead geo8 facts cap optIn d3 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 11, _ => DC.bad_dead geo8 facts cap optIn d3 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 12, _ => DC.bad_dead geo8 facts cap optIn d3 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 13, _ => DC.bad_dead geo8 facts cap optIn d3 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 14, _ => DC.bad_dead geo8 facts cap optIn d4 (.head _) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 15, _ => DC.bad_dead geo8 facts cap optIn d4 (.tail _ (.head _)) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 16, _ => DC.bad_dead geo8 facts cap optIn d4 (.tail _ (.tail _ (.head _))) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 17, _ => DC.bad_dead geo8 facts cap optIn d4 (.tail _ (.tail _ (.tail _ (.head _)))) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 18, _ => DC.bad_dead geo8 facts cap optIn d14 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 19, _ => DC.bad_dead geo8 facts cap optIn d4 (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 20, _ => DC.bad_dead geo8 facts cap optIn d14 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 21, _ => DC.bad_dead geo8 facts cap optIn d14 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 22, _ => DC.bad_dead geo8 facts cap optIn d4 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 23, _ => DC.bad_dead geo8 facts cap optIn d15 (.head _) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 24, _ => DC.bad_dead geo8 facts cap optIn d15 (.tail _ (.head _)) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 25, _ => DC.bad_dead geo8 facts cap optIn d4 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 26, _ => DC.bad_dead geo8 facts cap optIn d4 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 27, _ => DC.bad_dead geo8 facts cap optIn d4 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 28, _ => DC.bad_dead geo8 facts cap optIn d4 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 29, _ => DC.bad_dead geo8 facts cap optIn d5 (.head _) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 30, _ => DC.bad_dead geo8 facts cap optIn d5 (.tail _ (.head _)) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | _ + 31, h => absurd h (by omega)
theorem bad37_4 : ∀ o, o < 31 → E.Bad 37 1466 (72, 1, 506996717) (124 + o)
  | 0, _ => DC.bad_dead geo8 facts cap optIn d15 (.tail _ (.tail _ (.head _))) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 1, _ => DC.bad_dead geo8 facts cap optIn d5 (.tail _ (.tail _ (.head _))) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 2, _ => DC.bad_dead geo8 facts cap optIn d5 (.tail _ (.tail _ (.tail _ (.head _)))) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 3, _ => DC.bad_dead geo8 facts cap optIn d15 (.tail _ (.tail _ (.tail _ (.head _)))) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 4, _ => DC.bad_dead geo8 facts cap optIn d5 (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 5, _ => DC.bad_dead geo8 facts cap optIn d15 (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 6, _ => DC.bad_dead geo8 facts cap optIn d15 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 7, _ => DC.bad_dead geo8 facts cap optIn d15 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 8, _ => DC.bad_dead geo8 facts cap optIn d15 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 9, _ => DC.bad_dead geo8 facts cap optIn d5 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 10, _ => DC.bad_dead geo8 facts cap optIn d15 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 11, _ => DC.bad_dead geo8 facts cap optIn d5 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 12, _ => DC.bad_dead geo8 facts cap optIn d5 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 13, _ => DC.bad_dead geo8 facts cap optIn d15 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 14, _ => DC.bad_dead geo8 facts cap optIn d16 (.head _) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 15, _ => DC.bad_dead geo8 facts cap optIn d16 (.tail _ (.head _)) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 16, _ => DC.bad_dead geo8 facts cap optIn d16 (.tail _ (.tail _ (.head _))) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 17, _ => DC.bad_dead geo8 facts cap optIn d16 (.tail _ (.tail _ (.tail _ (.head _)))) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 18, _ => DC.bad_dead geo8 facts cap optIn d16 (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 19, _ => DC.bad_dead geo8 facts cap optIn d16 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 20, _ => DC.bad_dead geo8 facts cap optIn d5 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 21, _ => DC.bad_dead geo8 facts cap optIn d5 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 22, _ => DC.bad_dead geo8 facts cap optIn d6 (.head _) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 23, _ => DC.bad_dead geo8 facts cap optIn d6 (.tail _ (.head _)) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 24, _ => DC.bad_dead geo8 facts cap optIn d6 (.tail _ (.tail _ (.head _))) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 25, _ => DC.bad_dead geo8 facts cap optIn d16 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 26, _ => DC.bad_dead geo8 facts cap optIn d16 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 27, _ => DC.bad_dead geo8 facts cap optIn d16 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 28, _ => DC.bad_dead geo8 facts cap optIn d6 (.tail _ (.tail _ (.tail _ (.head _)))) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 29, _ => DC.bad_dead geo8 facts cap optIn d6 (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 30, _ => DC.bad_dead geo8 facts cap optIn d16 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | _ + 31, h => absurd h (by omega)
theorem bad37_5 : ∀ o, o < 31 → E.Bad 37 1466 (72, 1, 506996717) (155 + o)
  | 0, _ => DC.bad_dead geo8 facts cap optIn d6 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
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
  | 26, _ => DC.bad_dead geo8 facts cap optIn d6 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 27, _ => DC.bad_dead geo8 facts cap optIn d6 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 28, _ => DC.bad_dead geo8 facts cap optIn d19 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 29, _ => DC.bad_dead geo8 facts cap optIn d19 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 30, _ => DC.bad_dead geo8 facts cap optIn d19 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | _ + 31, h => absurd h (by omega)
theorem bad37_6 : ∀ o, o < 31 → E.Bad 37 1466 (72, 1, 506996717) (186 + o)
  | 0, _ => DC.bad_dead geo8 facts cap optIn d19 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 1, _ => DC.bad_dead geo8 facts cap optIn d19 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 2, _ => DC.bad_dead geo8 facts cap optIn d20 (.head _) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 3, _ => DC.bad_dead geo8 facts cap optIn d6 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 4, _ => DC.bad_dead geo8 facts cap optIn d20 (.tail _ (.head _)) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 5, _ => DC.bad_dead geo8 facts cap optIn d20 (.tail _ (.tail _ (.head _))) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 6, _ => DC.bad_dead geo8 facts cap optIn d20 (.tail _ (.tail _ (.tail _ (.head _)))) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 7, _ => DC.bad_dead geo8 facts cap optIn d6 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 8, _ => DC.bad_dead geo8 facts cap optIn d20 (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 9, _ => DC.bad_dead geo8 facts cap optIn d20 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 10, _ => DC.bad_dead geo8 facts cap optIn d20 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 11, _ => DC.bad_dead geo8 facts cap optIn d20 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 12, _ => DC.bad_dead geo8 facts cap optIn d20 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 13, _ => DC.bad_dead geo8 facts cap optIn d20 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 14, _ => DC.bad_dead geo8 facts cap optIn d21 (.head _) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 15, _ => DC.bad_dead geo8 facts cap optIn d7 (.head _) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 16, _ => DC.bad_dead geo8 facts cap optIn d21 (.tail _ (.head _)) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 17, _ => DC.bad_dead geo8 facts cap optIn d7 (.tail _ (.head _)) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 18, _ => DC.bad_dead geo8 facts cap optIn d21 (.tail _ (.tail _ (.head _))) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 19, _ => DC.bad_dead geo8 facts cap optIn d21 (.tail _ (.tail _ (.tail _ (.head _)))) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 20, _ => DC.bad_dead geo8 facts cap optIn d7 (.tail _ (.tail _ (.head _))) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 21, _ => DC.bad_dead geo8 facts cap optIn d21 (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 22, _ => DC.bad_dead geo8 facts cap optIn d21 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 23, _ => DC.bad_dead geo8 facts cap optIn d7 (.tail _ (.tail _ (.tail _ (.head _)))) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 24, _ => DC.bad_dead geo8 facts cap optIn d21 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 25, _ => DC.bad_dead geo8 facts cap optIn d21 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 26, _ => DC.bad_dead geo8 facts cap optIn d21 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 27, _ => DC.bad_dead geo8 facts cap optIn d7 (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 28, _ => DC.bad_dead geo8 facts cap optIn d21 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 29, _ => DC.bad_dead geo8 facts cap optIn d22 (.head _) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 30, _ => DC.bad_dead geo8 facts cap optIn d7 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | _ + 31, h => absurd h (by omega)
theorem bad37 (o : Nat) (h : o < E.Q) : E.Bad 37 1466 (72, 1, 506996717) o := by
  have h : o < 217 := h
  by_cases h0 : o < 31
  · have := bad37_0 (o - 0) (by omega); rwa [show 0 + (o - 0) = o by omega] at this
  by_cases h1 : o < 62
  · have := bad37_1 (o - 31) (by omega); rwa [show 31 + (o - 31) = o by omega] at this
  by_cases h2 : o < 93
  · have := bad37_2 (o - 62) (by omega); rwa [show 62 + (o - 62) = o by omega] at this
  by_cases h3 : o < 124
  · have := bad37_3 (o - 93) (by omega); rwa [show 93 + (o - 93) = o by omega] at this
  by_cases h4 : o < 155
  · have := bad37_4 (o - 124) (by omega); rwa [show 124 + (o - 124) = o by omega] at this
  by_cases h5 : o < 186
  · have := bad37_5 (o - 155) (by omega); rwa [show 155 + (o - 155) = o by omega] at this
  by_cases h6 : o < 217
  · have := bad37_6 (o - 186) (by omega); rwa [show 186 + (o - 186) = o by omega] at this
  omega
/-- lists of 37 types -/
theorem low37 (T : List (Ty 8)) (hT : MissL opt T) (hD : ∀ y, y ∈ T → E.In (code 8 (rel y))) (hl : T.length = 37) : 1466 < pairs (fun x y => (Ty.co x y : Int)) T :=
  DC.stage geo8 facts cap clu cov diag (n := 37) (s0 := (72, 1, 506996717)) (by decide +kernel) (by decide) bad37 T hT hD hl
theorem bad38_0 : ∀ o, o < 31 → E.Bad 38 1551 (74, 1, 507899095) (0 + o)
  | 0, _ => DC.bad_dead geo8 facts cap optIn d0 (.head _) (.tail _ (.tail _ (.head _))) (by decide +kernel) (by decide +kernel)
  | 1, _ => DC.bad_dead geo8 facts cap optIn d0 (.tail _ (.head _)) (.tail _ (.tail _ (.head _))) (by decide +kernel) (by decide +kernel)
  | 2, _ => DC.bad_dead geo8 facts cap optIn d0 (.tail _ (.tail _ (.head _))) (.tail _ (.tail _ (.head _))) (by decide +kernel) (by decide +kernel)
  | 3, _ => DC.bad_dead geo8 facts cap optIn d0 (.tail _ (.tail _ (.tail _ (.head _)))) (.tail _ (.tail _ (.head _))) (by decide +kernel) (by decide +kernel)
  | 4, _ => DC.bad_dead geo8 facts cap optIn d0 (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.tail _ (.tail _ (.head _))) (by decide +kernel) (by decide +kernel)
  | 5, _ => DC.bad_dead geo8 facts cap optIn d0 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.tail _ (.tail _ (.head _))) (by decide +kernel) (by decide +kernel)
  | 6, _ => DC.bad_dead geo8 facts cap optIn d0 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.tail _ (.tail _ (.head _))) (by decide +kernel) (by decide +kernel)
  | 7, _ => DC.bad_dead geo8 facts cap optIn d0 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.tail _ (.tail _ (.head _))) (by decide +kernel) (by decide +kernel)
  | 8, _ => b38_8
  | 9, _ => DC.bad_dead geo8 facts cap optIn d0 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.tail _ (.tail _ (.head _))) (by decide +kernel) (by decide +kernel)
  | 10, _ => b38_10
  | 11, _ => b38_11
  | 12, _ => DC.bad_dead geo8 facts cap optIn d0 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.tail _ (.tail _ (.head _))) (by decide +kernel) (by decide +kernel)
  | 13, _ => b38_13
  | 14, _ => b38_14
  | 15, _ => DC.bad_dead geo8 facts cap optIn d1 (.head _) (.tail _ (.tail _ (.head _))) (by decide +kernel) (by decide +kernel)
  | 16, _ => DC.bad_dead geo8 facts cap optIn d1 (.tail _ (.head _)) (.tail _ (.tail _ (.head _))) (by decide +kernel) (by decide +kernel)
  | 17, _ => DC.bad_dead geo8 facts cap optIn d1 (.tail _ (.tail _ (.head _))) (.tail _ (.tail _ (.head _))) (by decide +kernel) (by decide +kernel)
  | 18, _ => DC.bad_dead geo8 facts cap optIn d1 (.tail _ (.tail _ (.tail _ (.head _)))) (.tail _ (.tail _ (.head _))) (by decide +kernel) (by decide +kernel)
  | 19, _ => DC.bad_dead geo8 facts cap optIn d1 (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.tail _ (.tail _ (.head _))) (by decide +kernel) (by decide +kernel)
  | 20, _ => DC.bad_dead geo8 facts cap optIn d1 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.tail _ (.tail _ (.head _))) (by decide +kernel) (by decide +kernel)
  | 21, _ => b38_21
  | 22, _ => DC.bad_dead geo8 facts cap optIn d1 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.tail _ (.tail _ (.head _))) (by decide +kernel) (by decide +kernel)
  | 23, _ => DC.bad_dead geo8 facts cap optIn d1 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.tail _ (.tail _ (.head _))) (by decide +kernel) (by decide +kernel)
  | 24, _ => b38_24
  | 25, _ => DC.bad_dead geo8 facts cap optIn d1 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.tail _ (.tail _ (.head _))) (by decide +kernel) (by decide +kernel)
  | 26, _ => b38_26
  | 27, _ => b38_27
  | 28, _ => b38_28
  | 29, _ => b38_29
  | 30, _ => DC.bad_dead geo8 facts cap optIn d1 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.tail _ (.tail _ (.head _))) (by decide +kernel) (by decide +kernel)
  | _ + 31, h => absurd h (by omega)
theorem bad38_1 : ∀ o, o < 31 → E.Bad 38 1551 (74, 1, 507899095) (31 + o)
  | 0, _ => b38_31
  | 1, _ => DC.bad_dead geo8 facts cap optIn d2 (.head _) (.tail _ (.tail _ (.head _))) (by decide +kernel) (by decide +kernel)
  | 2, _ => DC.bad_dead geo8 facts cap optIn d2 (.tail _ (.head _)) (.tail _ (.tail _ (.head _))) (by decide +kernel) (by decide +kernel)
  | 3, _ => b38_34
  | 4, _ => b38_35
  | 5, _ => b38_36
  | 6, _ => b38_37
  | 7, _ => b38_38
  | 8, _ => b38_39
  | 9, _ => b38_40
  | 10, _ => DC.bad_dead geo8 facts cap optIn d2 (.tail _ (.tail _ (.head _))) (.tail _ (.tail _ (.head _))) (by decide +kernel) (by decide +kernel)
  | 11, _ => DC.bad_dead geo8 facts cap optIn d2 (.tail _ (.tail _ (.tail _ (.head _)))) (.tail _ (.tail _ (.head _))) (by decide +kernel) (by decide +kernel)
  | 12, _ => DC.bad_dead geo8 facts cap optIn d2 (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.tail _ (.tail _ (.head _))) (by decide +kernel) (by decide +kernel)
  | 13, _ => DC.bad_dead geo8 facts cap optIn d2 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.tail _ (.tail _ (.head _))) (by decide +kernel) (by decide +kernel)
  | 14, _ => DC.bad_dead geo8 facts cap optIn d2 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.tail _ (.tail _ (.head _))) (by decide +kernel) (by decide +kernel)
  | 15, _ => b38_46
  | 16, _ => b38_47
  | 17, _ => b38_48
  | 18, _ => DC.bad_dead geo8 facts cap optIn d2 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.tail _ (.tail _ (.head _))) (by decide +kernel) (by decide +kernel)
  | 19, _ => DC.bad_dead geo8 facts cap optIn d2 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.tail _ (.tail _ (.head _))) (by decide +kernel) (by decide +kernel)
  | 20, _ => b38_51
  | 21, _ => DC.bad_dead geo8 facts cap optIn d2 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.tail _ (.tail _ (.head _))) (by decide +kernel) (by decide +kernel)
  | 22, _ => b38_53
  | 23, _ => b38_54
  | 24, _ => b38_55
  | 25, _ => b38_56
  | 26, _ => b38_57
  | 27, _ => b38_58
  | 28, _ => b38_59
  | 29, _ => b38_60
  | 30, _ => b38_61
  | _ + 31, h => absurd h (by omega)
theorem bad38_2 : ∀ o, o < 31 → E.Bad 38 1551 (74, 1, 507899095) (62 + o)
  | 0, _ => b38_62
  | 1, _ => b38_63
  | 2, _ => b38_64
  | 3, _ => b38_65
  | 4, _ => b38_66
  | 5, _ => b38_67
  | 6, _ => b38_68
  | 7, _ => b38_69
  | 8, _ => b38_70
  | 9, _ => b38_71
  | 10, _ => b38_72
  | 11, _ => b38_73
  | 12, _ => b38_74
  | 13, _ => b38_75
  | 14, _ => b38_76
  | 15, _ => b38_77
  | 16, _ => DC.bad_dead geo8 facts cap optIn d3 (.head _) (.tail _ (.tail _ (.head _))) (by decide +kernel) (by decide +kernel)
  | 17, _ => DC.bad_dead geo8 facts cap optIn d3 (.tail _ (.head _)) (.tail _ (.tail _ (.head _))) (by decide +kernel) (by decide +kernel)
  | 18, _ => b38_80
  | 19, _ => b38_81
  | 20, _ => b38_82
  | 21, _ => b38_83
  | 22, _ => b38_84
  | 23, _ => b38_85
  | 24, _ => DC.bad_dead geo8 facts cap optIn d3 (.tail _ (.tail _ (.head _))) (.tail _ (.tail _ (.head _))) (by decide +kernel) (by decide +kernel)
  | 25, _ => b38_87
  | 26, _ => b38_88
  | 27, _ => b38_89
  | 28, _ => DC.bad_dead geo8 facts cap optIn d3 (.tail _ (.tail _ (.tail _ (.head _)))) (.tail _ (.tail _ (.head _))) (by decide +kernel) (by decide +kernel)
  | 29, _ => b38_91
  | 30, _ => b38_92
  | _ + 31, h => absurd h (by omega)
theorem bad38_3 : ∀ o, o < 31 → E.Bad 38 1551 (74, 1, 507899095) (93 + o)
  | 0, _ => b38_93
  | 1, _ => b38_94
  | 2, _ => b38_95
  | 3, _ => b38_96
  | 4, _ => b38_97
  | 5, _ => DC.bad_dead geo8 facts cap optIn d3 (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.tail _ (.tail _ (.head _))) (by decide +kernel) (by decide +kernel)
  | 6, _ => b38_99
  | 7, _ => DC.bad_dead geo8 facts cap optIn d3 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.tail _ (.tail _ (.head _))) (by decide +kernel) (by decide +kernel)
  | 8, _ => b38_101
  | 9, _ => b38_102
  | 10, _ => DC.bad_dead geo8 facts cap optIn d3 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.tail _ (.tail _ (.head _))) (by decide +kernel) (by decide +kernel)
  | 11, _ => DC.bad_dead geo8 facts cap optIn d3 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.tail _ (.tail _ (.head _))) (by decide +kernel) (by decide +kernel)
  | 12, _ => DC.bad_dead geo8 facts cap optIn d3 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.tail _ (.tail _ (.head _))) (by decide +kernel) (by decide +kernel)
  | 13, _ => DC.bad_dead geo8 facts cap optIn d3 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.tail _ (.tail _ (.head _))) (by decide +kernel) (by decide +kernel)
  | 14, _ => DC.bad_dead geo8 facts cap optIn d4 (.head _) (.tail _ (.tail _ (.head _))) (by decide +kernel) (by decide +kernel)
  | 15, _ => DC.bad_dead geo8 facts cap optIn d4 (.tail _ (.head _)) (.tail _ (.tail _ (.head _))) (by decide +kernel) (by decide +kernel)
  | 16, _ => DC.bad_dead geo8 facts cap optIn d4 (.tail _ (.tail _ (.head _))) (.tail _ (.tail _ (.head _))) (by decide +kernel) (by decide +kernel)
  | 17, _ => DC.bad_dead geo8 facts cap optIn d4 (.tail _ (.tail _ (.tail _ (.head _)))) (.tail _ (.tail _ (.head _))) (by decide +kernel) (by decide +kernel)
  | 18, _ => b38_111
  | 19, _ => DC.bad_dead geo8 facts cap optIn d4 (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.tail _ (.tail _ (.head _))) (by decide +kernel) (by decide +kernel)
  | 20, _ => b38_113
  | 21, _ => b38_114
  | 22, _ => DC.bad_dead geo8 facts cap optIn d4 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.tail _ (.tail _ (.head _))) (by decide +kernel) (by decide +kernel)
  | 23, _ => b38_116
  | 24, _ => b38_117
  | 25, _ => DC.bad_dead geo8 facts cap optIn d4 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.tail _ (.tail _ (.head _))) (by decide +kernel) (by decide +kernel)
  | 26, _ => DC.bad_dead geo8 facts cap optIn d4 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.tail _ (.tail _ (.head _))) (by decide +kernel) (by decide +kernel)
  | 27, _ => DC.bad_dead geo8 facts cap optIn d4 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.tail _ (.tail _ (.head _))) (by decide +kernel) (by decide +kernel)
  | 28, _ => DC.bad_dead geo8 facts cap optIn d4 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.tail _ (.tail _ (.head _))) (by decide +kernel) (by decide +kernel)
  | 29, _ => DC.bad_dead geo8 facts cap optIn d5 (.head _) (.tail _ (.tail _ (.head _))) (by decide +kernel) (by decide +kernel)
  | 30, _ => DC.bad_dead geo8 facts cap optIn d5 (.tail _ (.head _)) (.tail _ (.tail _ (.head _))) (by decide +kernel) (by decide +kernel)
  | _ + 31, h => absurd h (by omega)
theorem bad38_4 : ∀ o, o < 31 → E.Bad 38 1551 (74, 1, 507899095) (124 + o)
  | 0, _ => b38_124
  | 1, _ => DC.bad_dead geo8 facts cap optIn d5 (.tail _ (.tail _ (.head _))) (.tail _ (.tail _ (.head _))) (by decide +kernel) (by decide +kernel)
  | 2, _ => DC.bad_dead geo8 facts cap optIn d5 (.tail _ (.tail _ (.tail _ (.head _)))) (.tail _ (.tail _ (.head _))) (by decide +kernel) (by decide +kernel)
  | 3, _ => b38_127
  | 4, _ => DC.bad_dead geo8 facts cap optIn d5 (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.tail _ (.tail _ (.head _))) (by decide +kernel) (by decide +kernel)
  | 5, _ => b38_129
  | 6, _ => b38_130
  | 7, _ => b38_131
  | 8, _ => b38_132
  | 9, _ => DC.bad_dead geo8 facts cap optIn d5 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.tail _ (.tail _ (.head _))) (by decide +kernel) (by decide +kernel)
  | 10, _ => b38_134
  | 11, _ => DC.bad_dead geo8 facts cap optIn d5 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.tail _ (.tail _ (.head _))) (by decide +kernel) (by decide +kernel)
  | 12, _ => DC.bad_dead geo8 facts cap optIn d5 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.tail _ (.tail _ (.head _))) (by decide +kernel) (by decide +kernel)
  | 13, _ => b38_137
  | 14, _ => b38_138
  | 15, _ => b38_139
  | 16, _ => b38_140
  | 17, _ => b38_141
  | 18, _ => b38_142
  | 19, _ => b38_143
  | 20, _ => DC.bad_dead geo8 facts cap optIn d5 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.tail _ (.tail _ (.head _))) (by decide +kernel) (by decide +kernel)
  | 21, _ => DC.bad_dead geo8 facts cap optIn d5 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.tail _ (.tail _ (.head _))) (by decide +kernel) (by decide +kernel)
  | 22, _ => DC.bad_dead geo8 facts cap optIn d6 (.head _) (.tail _ (.tail _ (.head _))) (by decide +kernel) (by decide +kernel)
  | 23, _ => DC.bad_dead geo8 facts cap optIn d6 (.tail _ (.head _)) (.tail _ (.tail _ (.head _))) (by decide +kernel) (by decide +kernel)
  | 24, _ => DC.bad_dead geo8 facts cap optIn d6 (.tail _ (.tail _ (.head _))) (.tail _ (.tail _ (.head _))) (by decide +kernel) (by decide +kernel)
  | 25, _ => b38_149
  | 26, _ => b38_150
  | 27, _ => b38_151
  | 28, _ => DC.bad_dead geo8 facts cap optIn d6 (.tail _ (.tail _ (.tail _ (.head _)))) (.tail _ (.tail _ (.head _))) (by decide +kernel) (by decide +kernel)
  | 29, _ => DC.bad_dead geo8 facts cap optIn d6 (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.tail _ (.tail _ (.head _))) (by decide +kernel) (by decide +kernel)
  | 30, _ => b38_154
  | _ + 31, h => absurd h (by omega)
theorem bad38_5 : ∀ o, o < 31 → E.Bad 38 1551 (74, 1, 507899095) (155 + o)
  | 0, _ => DC.bad_dead geo8 facts cap optIn d6 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.tail _ (.tail _ (.head _))) (by decide +kernel) (by decide +kernel)
  | 1, _ => b38_156
  | 2, _ => b38_157
  | 3, _ => b38_158
  | 4, _ => b38_159
  | 5, _ => b38_160
  | 6, _ => b38_161
  | 7, _ => b38_162
  | 8, _ => b38_163
  | 9, _ => b38_164
  | 10, _ => b38_165
  | 11, _ => b38_166
  | 12, _ => b38_167
  | 13, _ => b38_168
  | 14, _ => b38_169
  | 15, _ => b38_170
  | 16, _ => b38_171
  | 17, _ => b38_172
  | 18, _ => b38_173
  | 19, _ => b38_174
  | 20, _ => b38_175
  | 21, _ => b38_176
  | 22, _ => b38_177
  | 23, _ => b38_178
  | 24, _ => b38_179
  | 25, _ => b38_180
  | 26, _ => DC.bad_dead geo8 facts cap optIn d6 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.tail _ (.tail _ (.head _))) (by decide +kernel) (by decide +kernel)
  | 27, _ => DC.bad_dead geo8 facts cap optIn d6 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.tail _ (.tail _ (.head _))) (by decide +kernel) (by decide +kernel)
  | 28, _ => b38_183
  | 29, _ => b38_184
  | 30, _ => b38_185
  | _ + 31, h => absurd h (by omega)
theorem bad38_6 : ∀ o, o < 31 → E.Bad 38 1551 (74, 1, 507899095) (186 + o)
  | 0, _ => b38_186
  | 1, _ => b38_187
  | 2, _ => b38_188
  | 3, _ => DC.bad_dead geo8 facts cap optIn d6 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.tail _ (.tail _ (.head _))) (by decide +kernel) (by decide +kernel)
  | 4, _ => b38_190
  | 5, _ => b38_191
  | 6, _ => b38_192
  | 7, _ => DC.bad_dead geo8 facts cap optIn d6 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.tail _ (.tail _ (.head _))) (by decide +kernel) (by decide +kernel)
  | 8, _ => b38_194
  | 9, _ => b38_195
  | 10, _ => b38_196
  | 11, _ => b38_197
  | 12, _ => b38_198
  | 13, _ => b38_199
  | 14, _ => b38_200
  | 15, _ => DC.bad_dead geo8 facts cap optIn d7 (.head _) (.tail _ (.tail _ (.head _))) (by decide +kernel) (by decide +kernel)
  | 16, _ => b38_202
  | 17, _ => DC.bad_dead geo8 facts cap optIn d7 (.tail _ (.head _)) (.tail _ (.tail _ (.head _))) (by decide +kernel) (by decide +kernel)
  | 18, _ => b38_204
  | 19, _ => b38_205
  | 20, _ => DC.bad_dead geo8 facts cap optIn d7 (.tail _ (.tail _ (.head _))) (.tail _ (.tail _ (.head _))) (by decide +kernel) (by decide +kernel)
  | 21, _ => b38_207
  | 22, _ => b38_208
  | 23, _ => DC.bad_dead geo8 facts cap optIn d7 (.tail _ (.tail _ (.tail _ (.head _)))) (.tail _ (.tail _ (.head _))) (by decide +kernel) (by decide +kernel)
  | 24, _ => b38_210
  | 25, _ => b38_211
  | 26, _ => b38_212
  | 27, _ => DC.bad_dead geo8 facts cap optIn d7 (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.tail _ (.tail _ (.head _))) (by decide +kernel) (by decide +kernel)
  | 28, _ => b38_214
  | 29, _ => b38_215
  | 30, _ => DC.bad_dead geo8 facts cap optIn d7 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.tail _ (.tail _ (.head _))) (by decide +kernel) (by decide +kernel)
  | _ + 31, h => absurd h (by omega)
theorem bad38 (o : Nat) (h : o < E.Q) : E.Bad 38 1551 (74, 1, 507899095) o := by
  have h : o < 217 := h
  by_cases h0 : o < 31
  · have := bad38_0 (o - 0) (by omega); rwa [show 0 + (o - 0) = o by omega] at this
  by_cases h1 : o < 62
  · have := bad38_1 (o - 31) (by omega); rwa [show 31 + (o - 31) = o by omega] at this
  by_cases h2 : o < 93
  · have := bad38_2 (o - 62) (by omega); rwa [show 62 + (o - 62) = o by omega] at this
  by_cases h3 : o < 124
  · have := bad38_3 (o - 93) (by omega); rwa [show 93 + (o - 93) = o by omega] at this
  by_cases h4 : o < 155
  · have := bad38_4 (o - 124) (by omega); rwa [show 124 + (o - 124) = o by omega] at this
  by_cases h5 : o < 186
  · have := bad38_5 (o - 155) (by omega); rwa [show 155 + (o - 155) = o by omega] at this
  by_cases h6 : o < 217
  · have := bad38_6 (o - 186) (by omega); rwa [show 186 + (o - 186) = o by omega] at this
  omega
/-- lists of 38 types -/
theorem low38 (T : List (Ty 8)) (hT : MissL opt T) (hD : ∀ y, y ∈ T → E.In (code 8 (rel y))) (hl : T.length = 38) : 1551 < pairs (fun x y => (Ty.co x y : Int)) T :=
  DC.stage geo8 facts cap clu cov diag (n := 38) (s0 := (74, 1, 507899095)) (by decide +kernel) (by decide) bad38 T hT hD hl
end BookCrossing.K8.Small.E38
