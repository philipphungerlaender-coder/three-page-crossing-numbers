import BookCrossing.K8.Small.E22.Dead0
import BookCrossing.K8.Small.E22.Dead1
import BookCrossing.K8.Small.E22.Dead2
import BookCrossing.K8.Small.E22.Dead3
import BookCrossing.K8.Small.E22.Dead4
import BookCrossing.K8.Small.E22.Dead5
import BookCrossing.K8.Small.E22.L22_0
import BookCrossing.K8.Small.E22.L22_1
import BookCrossing.K8.Small.E22.L22_2
import BookCrossing.K8.Small.E22.L22_3
import BookCrossing.K8.Small.E22.L22_4
import BookCrossing.K8.Small.E22.L22_5
import BookCrossing.K8.Small.E22.L22_6
import BookCrossing.K8.Small.E22.L22_7
import BookCrossing.K8.Small.E22.L22_8
import BookCrossing.K8.Small.E22.L22_9
import BookCrossing.K8.Small.E22.L22_10
import BookCrossing.K8.Small.E22.Live22_0
import BookCrossing.K8.Small.E22.Live22_1
import BookCrossing.K8.Small.E22.Live22_2
import BookCrossing.K8.Small.E22.Live22_3
import BookCrossing.K8.Small.E22.Live22_4
import BookCrossing.K8.Small.E22.Bad22_0
import BookCrossing.K8.Small.E22.Bad22_1
/-! Lower bounds for lists of 22 types whose page functions belong to the set. -/
namespace BookCrossing.K8.Small.E22
open BookCrossing BookCrossing.Check BookCrossing.Cyclic
set_option Elab.async false

theorem dg0 : ∀ o, o < 31 → DC.Dg E (0 + o)
  | 0, _ => ⟨_, _, (.head _), d0⟩
  | 1, _ => ⟨_, _, (.head _), d8⟩
  | 2, _ => ⟨_, _, (.tail _ (.head _)), d0⟩
  | 3, _ => ⟨_, _, (.tail _ (.tail _ (.head _))), d0⟩
  | 4, _ => ⟨_, _, (.tail _ (.head _)), d8⟩
  | 5, _ => ⟨_, _, (.tail _ (.tail _ (.head _))), d8⟩
  | 6, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.head _)))), d8⟩
  | 7, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.head _)))), d0⟩
  | 8, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))), d0⟩
  | 9, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))), d8⟩
  | 10, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))), d0⟩
  | 11, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))), d0⟩
  | 12, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))), d8⟩
  | 13, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))), d8⟩
  | 14, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))), d0⟩
  | 15, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))), d0⟩
  | 16, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))), d0⟩
  | 17, _ => ⟨_, _, (.head _), d1⟩
  | 18, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))), d8⟩
  | 19, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))), d8⟩
  | 20, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))), d8⟩
  | 21, _ => ⟨_, _, (.head _), d9⟩
  | 22, _ => ⟨_, _, (.tail _ (.head _)), d9⟩
  | 23, _ => ⟨_, _, (.tail _ (.tail _ (.head _))), d9⟩
  | 24, _ => ⟨_, _, (.tail _ (.head _)), d1⟩
  | 25, _ => ⟨_, _, (.tail _ (.tail _ (.head _))), d1⟩
  | 26, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.head _)))), d1⟩
  | 27, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))), d1⟩
  | 28, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.head _)))), d9⟩
  | 29, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))), d1⟩
  | 30, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))), d9⟩
  | _ + 31, h => absurd h (by omega)
theorem dg1 : ∀ o, o < 31 → DC.Dg E (31 + o)
  | 0, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))), d9⟩
  | 1, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))), d9⟩
  | 2, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))), d9⟩
  | 3, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))), d9⟩
  | 4, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))), d9⟩
  | 5, _ => ⟨_, _, (.head _), d10⟩
  | 6, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))), d1⟩
  | 7, _ => ⟨_, _, (.tail _ (.head _)), d10⟩
  | 8, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))), d1⟩
  | 9, _ => ⟨_, _, (.tail _ (.tail _ (.head _))), d10⟩
  | 10, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.head _)))), d10⟩
  | 11, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))), d10⟩
  | 12, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))), d10⟩
  | 13, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))), d1⟩
  | 14, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))), d10⟩
  | 15, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))), d10⟩
  | 16, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))), d1⟩
  | 17, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))), d10⟩
  | 18, _ => ⟨_, _, (.head _), d2⟩
  | 19, _ => ⟨_, _, (.tail _ (.head _)), d2⟩
  | 20, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))), d10⟩
  | 21, _ => ⟨_, _, (.tail _ (.tail _ (.head _))), d2⟩
  | 22, _ => ⟨_, _, (.head _), d11⟩
  | 23, _ => ⟨_, _, (.tail _ (.head _)), d11⟩
  | 24, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.head _)))), d2⟩
  | 25, _ => ⟨_, _, (.tail _ (.tail _ (.head _))), d11⟩
  | 26, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.head _)))), d11⟩
  | 27, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))), d2⟩
  | 28, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))), d2⟩
  | 29, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))), d11⟩
  | 30, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))), d11⟩
  | _ + 31, h => absurd h (by omega)
theorem dg2 : ∀ o, o < 31 → DC.Dg E (62 + o)
  | 0, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))), d11⟩
  | 1, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))), d11⟩
  | 2, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))), d11⟩
  | 3, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))), d11⟩
  | 4, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))), d2⟩
  | 5, _ => ⟨_, _, (.head _), d12⟩
  | 6, _ => ⟨_, _, (.tail _ (.head _)), d12⟩
  | 7, _ => ⟨_, _, (.tail _ (.tail _ (.head _))), d12⟩
  | 8, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.head _)))), d12⟩
  | 9, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))), d12⟩
  | 10, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))), d12⟩
  | 11, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))), d2⟩
  | 12, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))), d12⟩
  | 13, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))), d12⟩
  | 14, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))), d12⟩
  | 15, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))), d12⟩
  | 16, _ => ⟨_, _, (.head _), d13⟩
  | 17, _ => ⟨_, _, (.tail _ (.head _)), d13⟩
  | 18, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))), d2⟩
  | 19, _ => ⟨_, _, (.tail _ (.tail _ (.head _))), d13⟩
  | 20, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.head _)))), d13⟩
  | 21, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))), d2⟩
  | 22, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))), d13⟩
  | 23, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))), d13⟩
  | 24, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))), d13⟩
  | 25, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))), d13⟩
  | 26, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))), d13⟩
  | 27, _ => ⟨_, _, (.head _), d3⟩
  | 28, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))), d13⟩
  | 29, _ => ⟨_, _, (.head _), d14⟩
  | 30, _ => ⟨_, _, (.tail _ (.head _)), d14⟩
  | _ + 31, h => absurd h (by omega)
theorem dg3 : ∀ o, o < 31 → DC.Dg E (93 + o)
  | 0, _ => ⟨_, _, (.tail _ (.tail _ (.head _))), d14⟩
  | 1, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.head _)))), d14⟩
  | 2, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))), d14⟩
  | 3, _ => ⟨_, _, (.tail _ (.head _)), d3⟩
  | 4, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))), d14⟩
  | 5, _ => ⟨_, _, (.tail _ (.tail _ (.head _))), d3⟩
  | 6, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))), d14⟩
  | 7, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))), d14⟩
  | 8, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.head _)))), d3⟩
  | 9, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))), d14⟩
  | 10, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))), d3⟩
  | 11, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))), d14⟩
  | 12, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))), d3⟩
  | 13, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))), d3⟩
  | 14, _ => ⟨_, _, (.head _), d15⟩
  | 15, _ => ⟨_, _, (.tail _ (.head _)), d15⟩
  | 16, _ => ⟨_, _, (.tail _ (.tail _ (.head _))), d15⟩
  | 17, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))), d3⟩
  | 18, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))), d3⟩
  | 19, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.head _)))), d15⟩
  | 20, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))), d3⟩
  | 21, _ => ⟨_, _, (.head _), d4⟩
  | 22, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))), d15⟩
  | 23, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))), d15⟩
  | 24, _ => ⟨_, _, (.tail _ (.head _)), d4⟩
  | 25, _ => ⟨_, _, (.tail _ (.tail _ (.head _))), d4⟩
  | 26, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.head _)))), d4⟩
  | 27, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))), d4⟩
  | 28, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))), d15⟩
  | 29, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))), d15⟩
  | 30, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))), d15⟩
  | _ + 31, h => absurd h (by omega)
theorem dg4 : ∀ o, o < 31 → DC.Dg E (124 + o)
  | 0, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))), d15⟩
  | 1, _ => ⟨_, _, (.head _), d16⟩
  | 2, _ => ⟨_, _, (.tail _ (.head _)), d16⟩
  | 3, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))), d4⟩
  | 4, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))), d4⟩
  | 5, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))), d4⟩
  | 6, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))), d4⟩
  | 7, _ => ⟨_, _, (.tail _ (.tail _ (.head _))), d16⟩
  | 8, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))), d4⟩
  | 9, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.head _)))), d16⟩
  | 10, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))), d16⟩
  | 11, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))), d16⟩
  | 12, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))), d16⟩
  | 13, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))), d16⟩
  | 14, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))), d16⟩
  | 15, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))), d16⟩
  | 16, _ => ⟨_, _, (.head _), d5⟩
  | 17, _ => ⟨_, _, (.head _), d17⟩
  | 18, _ => ⟨_, _, (.tail _ (.head _)), d5⟩
  | 19, _ => ⟨_, _, (.tail _ (.head _)), d17⟩
  | 20, _ => ⟨_, _, (.tail _ (.tail _ (.head _))), d17⟩
  | 21, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.head _)))), d17⟩
  | 22, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))), d17⟩
  | 23, _ => ⟨_, _, (.tail _ (.tail _ (.head _))), d5⟩
  | 24, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))), d17⟩
  | 25, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))), d17⟩
  | 26, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.head _)))), d5⟩
  | 27, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))), d17⟩
  | 28, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))), d5⟩
  | 29, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))), d5⟩
  | 30, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))), d17⟩
  | _ + 31, h => absurd h (by omega)
theorem dg5 : ∀ o, o < 31 → DC.Dg E (155 + o)
  | 0, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))), d5⟩
  | 1, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))), d17⟩
  | 2, _ => ⟨_, _, (.head _), d18⟩
  | 3, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))), d5⟩
  | 4, _ => ⟨_, _, (.tail _ (.head _)), d18⟩
  | 5, _ => ⟨_, _, (.tail _ (.tail _ (.head _))), d18⟩
  | 6, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))), d5⟩
  | 7, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))), d5⟩
  | 8, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.head _)))), d18⟩
  | 9, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))), d18⟩
  | 10, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))), d18⟩
  | 11, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))), d18⟩
  | 12, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))), d18⟩
  | 13, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))), d18⟩
  | 14, _ => ⟨_, _, (.head _), d6⟩
  | 15, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))), d18⟩
  | 16, _ => ⟨_, _, (.head _), d19⟩
  | 17, _ => ⟨_, _, (.tail _ (.head _)), d19⟩
  | 18, _ => ⟨_, _, (.tail _ (.tail _ (.head _))), d19⟩
  | 19, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.head _)))), d19⟩
  | 20, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))), d19⟩
  | 21, _ => ⟨_, _, (.tail _ (.head _)), d6⟩
  | 22, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))), d19⟩
  | 23, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))), d19⟩
  | 24, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))), d19⟩
  | 25, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))), d19⟩
  | 26, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))), d19⟩
  | 27, _ => ⟨_, _, (.head _), d20⟩
  | 28, _ => ⟨_, _, (.tail _ (.tail _ (.head _))), d6⟩
  | 29, _ => ⟨_, _, (.tail _ (.head _)), d20⟩
  | 30, _ => ⟨_, _, (.tail _ (.tail _ (.head _))), d20⟩
  | _ + 31, h => absurd h (by omega)
theorem dg6 : ∀ o, o < 31 → DC.Dg E (186 + o)
  | 0, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.head _)))), d6⟩
  | 1, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.head _)))), d20⟩
  | 2, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))), d20⟩
  | 3, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))), d20⟩
  | 4, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))), d20⟩
  | 5, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))), d20⟩
  | 6, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))), d6⟩
  | 7, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))), d20⟩
  | 8, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))), d20⟩
  | 9, _ => ⟨_, _, (.head _), d21⟩
  | 10, _ => ⟨_, _, (.tail _ (.head _)), d21⟩
  | 11, _ => ⟨_, _, (.tail _ (.tail _ (.head _))), d21⟩
  | 12, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.head _)))), d21⟩
  | 13, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))), d6⟩
  | 14, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))), d21⟩
  | 15, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))), d6⟩
  | 16, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))), d21⟩
  | 17, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))), d21⟩
  | 18, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))), d6⟩
  | 19, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))), d21⟩
  | 20, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))), d6⟩
  | 21, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))), d21⟩
  | 22, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))), d21⟩
  | 23, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))), d6⟩
  | 24, _ => ⟨_, _, (.head _), d7⟩
  | 25, _ => ⟨_, _, (.tail _ (.head _)), d7⟩
  | 26, _ => ⟨_, _, (.head _), d22⟩
  | 27, _ => ⟨_, _, (.tail _ (.head _)), d22⟩
  | 28, _ => ⟨_, _, (.tail _ (.tail _ (.head _))), d7⟩
  | 29, _ => ⟨_, _, (.tail _ (.tail _ (.head _))), d22⟩
  | 30, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.head _)))), d22⟩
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
theorem bad22_0 : ∀ o, o < 31 → E.Bad 22 484 (42, 1, 489679045) (0 + o)
  | 0, _ => b22_0
  | 1, _ => DC.bad_dead geo8 facts cap optIn d8 (.head _) (.head _) (by decide +kernel) (by decide +kernel)
  | 2, _ => b22_2
  | 3, _ => b22_3
  | 4, _ => DC.bad_dead geo8 facts cap optIn d8 (.tail _ (.head _)) (.head _) (by decide +kernel) (by decide +kernel)
  | 5, _ => DC.bad_dead geo8 facts cap optIn d8 (.tail _ (.tail _ (.head _))) (.head _) (by decide +kernel) (by decide +kernel)
  | 6, _ => DC.bad_dead geo8 facts cap optIn d8 (.tail _ (.tail _ (.tail _ (.head _)))) (.head _) (by decide +kernel) (by decide +kernel)
  | 7, _ => b22_7
  | 8, _ => b22_8
  | 9, _ => DC.bad_dead geo8 facts cap optIn d8 (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.head _) (by decide +kernel) (by decide +kernel)
  | 10, _ => b22_10
  | 11, _ => b22_11
  | 12, _ => DC.bad_dead geo8 facts cap optIn d8 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.head _) (by decide +kernel) (by decide +kernel)
  | 13, _ => DC.bad_dead geo8 facts cap optIn d8 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.head _) (by decide +kernel) (by decide +kernel)
  | 14, _ => b22_14
  | 15, _ => b22_15
  | 16, _ => b22_16
  | 17, _ => b22_17
  | 18, _ => DC.bad_dead geo8 facts cap optIn d8 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.head _) (by decide +kernel) (by decide +kernel)
  | 19, _ => DC.bad_dead geo8 facts cap optIn d8 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.head _) (by decide +kernel) (by decide +kernel)
  | 20, _ => DC.bad_dead geo8 facts cap optIn d8 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.head _) (by decide +kernel) (by decide +kernel)
  | 21, _ => DC.bad_dead geo8 facts cap optIn d9 (.head _) (.head _) (by decide +kernel) (by decide +kernel)
  | 22, _ => DC.bad_dead geo8 facts cap optIn d9 (.tail _ (.head _)) (.head _) (by decide +kernel) (by decide +kernel)
  | 23, _ => DC.bad_dead geo8 facts cap optIn d9 (.tail _ (.tail _ (.head _))) (.head _) (by decide +kernel) (by decide +kernel)
  | 24, _ => b22_24
  | 25, _ => b22_25
  | 26, _ => b22_26
  | 27, _ => b22_27
  | 28, _ => DC.bad_dead geo8 facts cap optIn d9 (.tail _ (.tail _ (.tail _ (.head _)))) (.head _) (by decide +kernel) (by decide +kernel)
  | 29, _ => b22_29
  | 30, _ => DC.bad_dead geo8 facts cap optIn d9 (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.head _) (by decide +kernel) (by decide +kernel)
  | _ + 31, h => absurd h (by omega)
theorem bad22_1 : ∀ o, o < 31 → E.Bad 22 484 (42, 1, 489679045) (31 + o)
  | 0, _ => DC.bad_dead geo8 facts cap optIn d9 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.head _) (by decide +kernel) (by decide +kernel)
  | 1, _ => DC.bad_dead geo8 facts cap optIn d9 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.head _) (by decide +kernel) (by decide +kernel)
  | 2, _ => DC.bad_dead geo8 facts cap optIn d9 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.head _) (by decide +kernel) (by decide +kernel)
  | 3, _ => DC.bad_dead geo8 facts cap optIn d9 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.head _) (by decide +kernel) (by decide +kernel)
  | 4, _ => DC.bad_dead geo8 facts cap optIn d9 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.head _) (by decide +kernel) (by decide +kernel)
  | 5, _ => DC.bad_dead geo8 facts cap optIn d10 (.head _) (.head _) (by decide +kernel) (by decide +kernel)
  | 6, _ => b22_37
  | 7, _ => DC.bad_dead geo8 facts cap optIn d10 (.tail _ (.head _)) (.head _) (by decide +kernel) (by decide +kernel)
  | 8, _ => b22_39
  | 9, _ => DC.bad_dead geo8 facts cap optIn d10 (.tail _ (.tail _ (.head _))) (.head _) (by decide +kernel) (by decide +kernel)
  | 10, _ => DC.bad_dead geo8 facts cap optIn d10 (.tail _ (.tail _ (.tail _ (.head _)))) (.head _) (by decide +kernel) (by decide +kernel)
  | 11, _ => DC.bad_dead geo8 facts cap optIn d10 (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.head _) (by decide +kernel) (by decide +kernel)
  | 12, _ => DC.bad_dead geo8 facts cap optIn d10 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.head _) (by decide +kernel) (by decide +kernel)
  | 13, _ => b22_44
  | 14, _ => DC.bad_dead geo8 facts cap optIn d10 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.head _) (by decide +kernel) (by decide +kernel)
  | 15, _ => DC.bad_dead geo8 facts cap optIn d10 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.head _) (by decide +kernel) (by decide +kernel)
  | 16, _ => b22_47
  | 17, _ => DC.bad_dead geo8 facts cap optIn d10 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.head _) (by decide +kernel) (by decide +kernel)
  | 18, _ => b22_49
  | 19, _ => b22_50
  | 20, _ => DC.bad_dead geo8 facts cap optIn d10 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.head _) (by decide +kernel) (by decide +kernel)
  | 21, _ => b22_52
  | 22, _ => DC.bad_dead geo8 facts cap optIn d11 (.head _) (.head _) (by decide +kernel) (by decide +kernel)
  | 23, _ => DC.bad_dead geo8 facts cap optIn d11 (.tail _ (.head _)) (.head _) (by decide +kernel) (by decide +kernel)
  | 24, _ => b22_55
  | 25, _ => DC.bad_dead geo8 facts cap optIn d11 (.tail _ (.tail _ (.head _))) (.head _) (by decide +kernel) (by decide +kernel)
  | 26, _ => DC.bad_dead geo8 facts cap optIn d11 (.tail _ (.tail _ (.tail _ (.head _)))) (.head _) (by decide +kernel) (by decide +kernel)
  | 27, _ => b22_58
  | 28, _ => b22_59
  | 29, _ => DC.bad_dead geo8 facts cap optIn d11 (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.head _) (by decide +kernel) (by decide +kernel)
  | 30, _ => DC.bad_dead geo8 facts cap optIn d11 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.head _) (by decide +kernel) (by decide +kernel)
  | _ + 31, h => absurd h (by omega)
theorem bad22_2 : ∀ o, o < 31 → E.Bad 22 484 (42, 1, 489679045) (62 + o)
  | 0, _ => DC.bad_dead geo8 facts cap optIn d11 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.head _) (by decide +kernel) (by decide +kernel)
  | 1, _ => DC.bad_dead geo8 facts cap optIn d11 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.head _) (by decide +kernel) (by decide +kernel)
  | 2, _ => DC.bad_dead geo8 facts cap optIn d11 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.head _) (by decide +kernel) (by decide +kernel)
  | 3, _ => DC.bad_dead geo8 facts cap optIn d11 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.head _) (by decide +kernel) (by decide +kernel)
  | 4, _ => b22_66
  | 5, _ => DC.bad_dead geo8 facts cap optIn d12 (.head _) (.head _) (by decide +kernel) (by decide +kernel)
  | 6, _ => DC.bad_dead geo8 facts cap optIn d12 (.tail _ (.head _)) (.head _) (by decide +kernel) (by decide +kernel)
  | 7, _ => DC.bad_dead geo8 facts cap optIn d12 (.tail _ (.tail _ (.head _))) (.head _) (by decide +kernel) (by decide +kernel)
  | 8, _ => DC.bad_dead geo8 facts cap optIn d12 (.tail _ (.tail _ (.tail _ (.head _)))) (.head _) (by decide +kernel) (by decide +kernel)
  | 9, _ => DC.bad_dead geo8 facts cap optIn d12 (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.head _) (by decide +kernel) (by decide +kernel)
  | 10, _ => DC.bad_dead geo8 facts cap optIn d12 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.head _) (by decide +kernel) (by decide +kernel)
  | 11, _ => b22_73
  | 12, _ => DC.bad_dead geo8 facts cap optIn d12 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.head _) (by decide +kernel) (by decide +kernel)
  | 13, _ => DC.bad_dead geo8 facts cap optIn d12 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.head _) (by decide +kernel) (by decide +kernel)
  | 14, _ => DC.bad_dead geo8 facts cap optIn d12 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.head _) (by decide +kernel) (by decide +kernel)
  | 15, _ => DC.bad_dead geo8 facts cap optIn d12 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.head _) (by decide +kernel) (by decide +kernel)
  | 16, _ => DC.bad_dead geo8 facts cap optIn d13 (.head _) (.head _) (by decide +kernel) (by decide +kernel)
  | 17, _ => DC.bad_dead geo8 facts cap optIn d13 (.tail _ (.head _)) (.head _) (by decide +kernel) (by decide +kernel)
  | 18, _ => b22_80
  | 19, _ => DC.bad_dead geo8 facts cap optIn d13 (.tail _ (.tail _ (.head _))) (.head _) (by decide +kernel) (by decide +kernel)
  | 20, _ => DC.bad_dead geo8 facts cap optIn d13 (.tail _ (.tail _ (.tail _ (.head _)))) (.head _) (by decide +kernel) (by decide +kernel)
  | 21, _ => b22_83
  | 22, _ => DC.bad_dead geo8 facts cap optIn d13 (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.head _) (by decide +kernel) (by decide +kernel)
  | 23, _ => DC.bad_dead geo8 facts cap optIn d13 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.head _) (by decide +kernel) (by decide +kernel)
  | 24, _ => DC.bad_dead geo8 facts cap optIn d13 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.head _) (by decide +kernel) (by decide +kernel)
  | 25, _ => DC.bad_dead geo8 facts cap optIn d13 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.head _) (by decide +kernel) (by decide +kernel)
  | 26, _ => DC.bad_dead geo8 facts cap optIn d13 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.head _) (by decide +kernel) (by decide +kernel)
  | 27, _ => b22_89
  | 28, _ => DC.bad_dead geo8 facts cap optIn d13 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.head _) (by decide +kernel) (by decide +kernel)
  | 29, _ => DC.bad_dead geo8 facts cap optIn d14 (.head _) (.head _) (by decide +kernel) (by decide +kernel)
  | 30, _ => DC.bad_dead geo8 facts cap optIn d14 (.tail _ (.head _)) (.head _) (by decide +kernel) (by decide +kernel)
  | _ + 31, h => absurd h (by omega)
theorem bad22_3 : ∀ o, o < 31 → E.Bad 22 484 (42, 1, 489679045) (93 + o)
  | 0, _ => DC.bad_dead geo8 facts cap optIn d14 (.tail _ (.tail _ (.head _))) (.head _) (by decide +kernel) (by decide +kernel)
  | 1, _ => DC.bad_dead geo8 facts cap optIn d14 (.tail _ (.tail _ (.tail _ (.head _)))) (.head _) (by decide +kernel) (by decide +kernel)
  | 2, _ => DC.bad_dead geo8 facts cap optIn d14 (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.head _) (by decide +kernel) (by decide +kernel)
  | 3, _ => b22_96
  | 4, _ => DC.bad_dead geo8 facts cap optIn d14 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.head _) (by decide +kernel) (by decide +kernel)
  | 5, _ => b22_98
  | 6, _ => DC.bad_dead geo8 facts cap optIn d14 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.head _) (by decide +kernel) (by decide +kernel)
  | 7, _ => DC.bad_dead geo8 facts cap optIn d14 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.head _) (by decide +kernel) (by decide +kernel)
  | 8, _ => b22_101
  | 9, _ => DC.bad_dead geo8 facts cap optIn d14 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.head _) (by decide +kernel) (by decide +kernel)
  | 10, _ => b22_103
  | 11, _ => DC.bad_dead geo8 facts cap optIn d14 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.head _) (by decide +kernel) (by decide +kernel)
  | 12, _ => b22_105
  | 13, _ => b22_106
  | 14, _ => DC.bad_dead geo8 facts cap optIn d15 (.head _) (.head _) (by decide +kernel) (by decide +kernel)
  | 15, _ => DC.bad_dead geo8 facts cap optIn d15 (.tail _ (.head _)) (.head _) (by decide +kernel) (by decide +kernel)
  | 16, _ => DC.bad_dead geo8 facts cap optIn d15 (.tail _ (.tail _ (.head _))) (.head _) (by decide +kernel) (by decide +kernel)
  | 17, _ => b22_110
  | 18, _ => b22_111
  | 19, _ => DC.bad_dead geo8 facts cap optIn d15 (.tail _ (.tail _ (.tail _ (.head _)))) (.head _) (by decide +kernel) (by decide +kernel)
  | 20, _ => b22_113
  | 21, _ => b22_114
  | 22, _ => DC.bad_dead geo8 facts cap optIn d15 (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.head _) (by decide +kernel) (by decide +kernel)
  | 23, _ => DC.bad_dead geo8 facts cap optIn d15 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.head _) (by decide +kernel) (by decide +kernel)
  | 24, _ => b22_117
  | 25, _ => b22_118
  | 26, _ => b22_119
  | 27, _ => b22_120
  | 28, _ => DC.bad_dead geo8 facts cap optIn d15 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.head _) (by decide +kernel) (by decide +kernel)
  | 29, _ => DC.bad_dead geo8 facts cap optIn d15 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.head _) (by decide +kernel) (by decide +kernel)
  | 30, _ => DC.bad_dead geo8 facts cap optIn d15 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.head _) (by decide +kernel) (by decide +kernel)
  | _ + 31, h => absurd h (by omega)
theorem bad22_4 : ∀ o, o < 31 → E.Bad 22 484 (42, 1, 489679045) (124 + o)
  | 0, _ => DC.bad_dead geo8 facts cap optIn d15 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.head _) (by decide +kernel) (by decide +kernel)
  | 1, _ => DC.bad_dead geo8 facts cap optIn d16 (.head _) (.head _) (by decide +kernel) (by decide +kernel)
  | 2, _ => DC.bad_dead geo8 facts cap optIn d16 (.tail _ (.head _)) (.head _) (by decide +kernel) (by decide +kernel)
  | 3, _ => b22_127
  | 4, _ => b22_128
  | 5, _ => b22_129
  | 6, _ => b22_130
  | 7, _ => DC.bad_dead geo8 facts cap optIn d16 (.tail _ (.tail _ (.head _))) (.head _) (by decide +kernel) (by decide +kernel)
  | 8, _ => b22_132
  | 9, _ => DC.bad_dead geo8 facts cap optIn d16 (.tail _ (.tail _ (.tail _ (.head _)))) (.head _) (by decide +kernel) (by decide +kernel)
  | 10, _ => DC.bad_dead geo8 facts cap optIn d16 (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.head _) (by decide +kernel) (by decide +kernel)
  | 11, _ => DC.bad_dead geo8 facts cap optIn d16 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.head _) (by decide +kernel) (by decide +kernel)
  | 12, _ => DC.bad_dead geo8 facts cap optIn d16 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.head _) (by decide +kernel) (by decide +kernel)
  | 13, _ => DC.bad_dead geo8 facts cap optIn d16 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.head _) (by decide +kernel) (by decide +kernel)
  | 14, _ => DC.bad_dead geo8 facts cap optIn d16 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.head _) (by decide +kernel) (by decide +kernel)
  | 15, _ => DC.bad_dead geo8 facts cap optIn d16 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.head _) (by decide +kernel) (by decide +kernel)
  | 16, _ => b22_140
  | 17, _ => DC.bad_dead geo8 facts cap optIn d17 (.head _) (.head _) (by decide +kernel) (by decide +kernel)
  | 18, _ => b22_142
  | 19, _ => DC.bad_dead geo8 facts cap optIn d17 (.tail _ (.head _)) (.head _) (by decide +kernel) (by decide +kernel)
  | 20, _ => DC.bad_dead geo8 facts cap optIn d17 (.tail _ (.tail _ (.head _))) (.head _) (by decide +kernel) (by decide +kernel)
  | 21, _ => DC.bad_dead geo8 facts cap optIn d17 (.tail _ (.tail _ (.tail _ (.head _)))) (.head _) (by decide +kernel) (by decide +kernel)
  | 22, _ => DC.bad_dead geo8 facts cap optIn d17 (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.head _) (by decide +kernel) (by decide +kernel)
  | 23, _ => b22_147
  | 24, _ => DC.bad_dead geo8 facts cap optIn d17 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.head _) (by decide +kernel) (by decide +kernel)
  | 25, _ => DC.bad_dead geo8 facts cap optIn d17 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.head _) (by decide +kernel) (by decide +kernel)
  | 26, _ => b22_150
  | 27, _ => DC.bad_dead geo8 facts cap optIn d17 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.head _) (by decide +kernel) (by decide +kernel)
  | 28, _ => b22_152
  | 29, _ => b22_153
  | 30, _ => DC.bad_dead geo8 facts cap optIn d17 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.head _) (by decide +kernel) (by decide +kernel)
  | _ + 31, h => absurd h (by omega)
theorem bad22_5 : ∀ o, o < 31 → E.Bad 22 484 (42, 1, 489679045) (155 + o)
  | 0, _ => b22_155
  | 1, _ => DC.bad_dead geo8 facts cap optIn d17 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.head _) (by decide +kernel) (by decide +kernel)
  | 2, _ => DC.bad_dead geo8 facts cap optIn d18 (.head _) (.head _) (by decide +kernel) (by decide +kernel)
  | 3, _ => b22_158
  | 4, _ => DC.bad_dead geo8 facts cap optIn d18 (.tail _ (.head _)) (.head _) (by decide +kernel) (by decide +kernel)
  | 5, _ => DC.bad_dead geo8 facts cap optIn d18 (.tail _ (.tail _ (.head _))) (.head _) (by decide +kernel) (by decide +kernel)
  | 6, _ => b22_161
  | 7, _ => b22_162
  | 8, _ => DC.bad_dead geo8 facts cap optIn d18 (.tail _ (.tail _ (.tail _ (.head _)))) (.head _) (by decide +kernel) (by decide +kernel)
  | 9, _ => DC.bad_dead geo8 facts cap optIn d18 (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.head _) (by decide +kernel) (by decide +kernel)
  | 10, _ => DC.bad_dead geo8 facts cap optIn d18 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.head _) (by decide +kernel) (by decide +kernel)
  | 11, _ => DC.bad_dead geo8 facts cap optIn d18 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.head _) (by decide +kernel) (by decide +kernel)
  | 12, _ => DC.bad_dead geo8 facts cap optIn d18 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.head _) (by decide +kernel) (by decide +kernel)
  | 13, _ => DC.bad_dead geo8 facts cap optIn d18 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.head _) (by decide +kernel) (by decide +kernel)
  | 14, _ => b22_169
  | 15, _ => DC.bad_dead geo8 facts cap optIn d18 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.head _) (by decide +kernel) (by decide +kernel)
  | 16, _ => DC.bad_dead geo8 facts cap optIn d19 (.head _) (.head _) (by decide +kernel) (by decide +kernel)
  | 17, _ => DC.bad_dead geo8 facts cap optIn d19 (.tail _ (.head _)) (.head _) (by decide +kernel) (by decide +kernel)
  | 18, _ => DC.bad_dead geo8 facts cap optIn d19 (.tail _ (.tail _ (.head _))) (.head _) (by decide +kernel) (by decide +kernel)
  | 19, _ => DC.bad_dead geo8 facts cap optIn d19 (.tail _ (.tail _ (.tail _ (.head _)))) (.head _) (by decide +kernel) (by decide +kernel)
  | 20, _ => DC.bad_dead geo8 facts cap optIn d19 (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.head _) (by decide +kernel) (by decide +kernel)
  | 21, _ => b22_176
  | 22, _ => DC.bad_dead geo8 facts cap optIn d19 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.head _) (by decide +kernel) (by decide +kernel)
  | 23, _ => DC.bad_dead geo8 facts cap optIn d19 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.head _) (by decide +kernel) (by decide +kernel)
  | 24, _ => DC.bad_dead geo8 facts cap optIn d19 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.head _) (by decide +kernel) (by decide +kernel)
  | 25, _ => DC.bad_dead geo8 facts cap optIn d19 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.head _) (by decide +kernel) (by decide +kernel)
  | 26, _ => DC.bad_dead geo8 facts cap optIn d19 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.head _) (by decide +kernel) (by decide +kernel)
  | 27, _ => DC.bad_dead geo8 facts cap optIn d20 (.head _) (.head _) (by decide +kernel) (by decide +kernel)
  | 28, _ => b22_183
  | 29, _ => DC.bad_dead geo8 facts cap optIn d20 (.tail _ (.head _)) (.head _) (by decide +kernel) (by decide +kernel)
  | 30, _ => DC.bad_dead geo8 facts cap optIn d20 (.tail _ (.tail _ (.head _))) (.head _) (by decide +kernel) (by decide +kernel)
  | _ + 31, h => absurd h (by omega)
theorem bad22_6 : ∀ o, o < 31 → E.Bad 22 484 (42, 1, 489679045) (186 + o)
  | 0, _ => b22_186
  | 1, _ => DC.bad_dead geo8 facts cap optIn d20 (.tail _ (.tail _ (.tail _ (.head _)))) (.head _) (by decide +kernel) (by decide +kernel)
  | 2, _ => DC.bad_dead geo8 facts cap optIn d20 (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.head _) (by decide +kernel) (by decide +kernel)
  | 3, _ => DC.bad_dead geo8 facts cap optIn d20 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.head _) (by decide +kernel) (by decide +kernel)
  | 4, _ => DC.bad_dead geo8 facts cap optIn d20 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.head _) (by decide +kernel) (by decide +kernel)
  | 5, _ => DC.bad_dead geo8 facts cap optIn d20 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.head _) (by decide +kernel) (by decide +kernel)
  | 6, _ => b22_192
  | 7, _ => DC.bad_dead geo8 facts cap optIn d20 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.head _) (by decide +kernel) (by decide +kernel)
  | 8, _ => DC.bad_dead geo8 facts cap optIn d20 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.head _) (by decide +kernel) (by decide +kernel)
  | 9, _ => DC.bad_dead geo8 facts cap optIn d21 (.head _) (.head _) (by decide +kernel) (by decide +kernel)
  | 10, _ => DC.bad_dead geo8 facts cap optIn d21 (.tail _ (.head _)) (.head _) (by decide +kernel) (by decide +kernel)
  | 11, _ => DC.bad_dead geo8 facts cap optIn d21 (.tail _ (.tail _ (.head _))) (.head _) (by decide +kernel) (by decide +kernel)
  | 12, _ => DC.bad_dead geo8 facts cap optIn d21 (.tail _ (.tail _ (.tail _ (.head _)))) (.head _) (by decide +kernel) (by decide +kernel)
  | 13, _ => b22_199
  | 14, _ => DC.bad_dead geo8 facts cap optIn d21 (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.head _) (by decide +kernel) (by decide +kernel)
  | 15, _ => b22_201
  | 16, _ => DC.bad_dead geo8 facts cap optIn d21 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.head _) (by decide +kernel) (by decide +kernel)
  | 17, _ => DC.bad_dead geo8 facts cap optIn d21 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.head _) (by decide +kernel) (by decide +kernel)
  | 18, _ => b22_204
  | 19, _ => DC.bad_dead geo8 facts cap optIn d21 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.head _) (by decide +kernel) (by decide +kernel)
  | 20, _ => b22_206
  | 21, _ => DC.bad_dead geo8 facts cap optIn d21 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.head _) (by decide +kernel) (by decide +kernel)
  | 22, _ => DC.bad_dead geo8 facts cap optIn d21 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.head _) (by decide +kernel) (by decide +kernel)
  | 23, _ => b22_209
  | 24, _ => b22_210
  | 25, _ => b22_211
  | 26, _ => DC.bad_dead geo8 facts cap optIn d22 (.head _) (.head _) (by decide +kernel) (by decide +kernel)
  | 27, _ => DC.bad_dead geo8 facts cap optIn d22 (.tail _ (.head _)) (.head _) (by decide +kernel) (by decide +kernel)
  | 28, _ => b22_214
  | 29, _ => DC.bad_dead geo8 facts cap optIn d22 (.tail _ (.tail _ (.head _))) (.head _) (by decide +kernel) (by decide +kernel)
  | 30, _ => DC.bad_dead geo8 facts cap optIn d22 (.tail _ (.tail _ (.tail _ (.head _)))) (.head _) (by decide +kernel) (by decide +kernel)
  | _ + 31, h => absurd h (by omega)
theorem bad22 (o : Nat) (h : o < E.Q) : E.Bad 22 484 (42, 1, 489679045) o := by
  have h : o < 217 := h
  by_cases h0 : o < 31
  · have := bad22_0 (o - 0) (by omega); rwa [show 0 + (o - 0) = o by omega] at this
  by_cases h1 : o < 62
  · have := bad22_1 (o - 31) (by omega); rwa [show 31 + (o - 31) = o by omega] at this
  by_cases h2 : o < 93
  · have := bad22_2 (o - 62) (by omega); rwa [show 62 + (o - 62) = o by omega] at this
  by_cases h3 : o < 124
  · have := bad22_3 (o - 93) (by omega); rwa [show 93 + (o - 93) = o by omega] at this
  by_cases h4 : o < 155
  · have := bad22_4 (o - 124) (by omega); rwa [show 124 + (o - 124) = o by omega] at this
  by_cases h5 : o < 186
  · have := bad22_5 (o - 155) (by omega); rwa [show 155 + (o - 155) = o by omega] at this
  by_cases h6 : o < 217
  · have := bad22_6 (o - 186) (by omega); rwa [show 186 + (o - 186) = o by omega] at this
  omega
/-- lists of 22 types -/
theorem low22 (T : List (Ty 8)) (hT : MissL opt T) (hD : ∀ y, y ∈ T → E.In (code 8 (rel y))) (hl : T.length = 22) : 484 < pairs (fun x y => (Ty.co x y : Int)) T :=
  DC.stage geo8 facts cap clu cov diag (n := 22) (s0 := (42, 1, 489679045)) (by decide +kernel) (by decide) bad22 T hT hD hl
end BookCrossing.K8.Small.E22
