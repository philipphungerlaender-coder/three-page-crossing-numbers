import BookCrossing.K8.Small.E31.Dead0
import BookCrossing.K8.Small.E31.Dead1
import BookCrossing.K8.Small.E31.Dead2
import BookCrossing.K8.Small.E31.Dead3
import BookCrossing.K8.Small.E31.Dead4
import BookCrossing.K8.Small.E31.Dead5
import BookCrossing.K8.Small.E31.L30_0
import BookCrossing.K8.Small.E31.Live30_0
import BookCrossing.K8.Small.E31.Bad30_0
import BookCrossing.K8.Small.E31.L31_0
import BookCrossing.K8.Small.E31.L31_1
import BookCrossing.K8.Small.E31.L31_2
import BookCrossing.K8.Small.E31.L31_3
import BookCrossing.K8.Small.E31.L31_4
import BookCrossing.K8.Small.E31.L31_5
import BookCrossing.K8.Small.E31.L31_6
import BookCrossing.K8.Small.E31.L31_7
import BookCrossing.K8.Small.E31.L31_8
import BookCrossing.K8.Small.E31.L31_9
import BookCrossing.K8.Small.E31.L31_10
import BookCrossing.K8.Small.E31.L31_11
import BookCrossing.K8.Small.E31.L31_12
import BookCrossing.K8.Small.E31.L31_13
import BookCrossing.K8.Small.E31.Live31_0
import BookCrossing.K8.Small.E31.Live31_1
import BookCrossing.K8.Small.E31.Live31_2
import BookCrossing.K8.Small.E31.Live31_3
import BookCrossing.K8.Small.E31.Live31_4
import BookCrossing.K8.Small.E31.Live31_5
import BookCrossing.K8.Small.E31.Live31_6
import BookCrossing.K8.Small.E31.Bad31_0
import BookCrossing.K8.Small.E31.Bad31_1
import BookCrossing.K8.Small.E31.Bad31_2
/-! Lower bounds for lists of 30, 31 types whose page functions belong to the set. -/
namespace BookCrossing.K8.Small.E31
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
  | 11, _ => ⟨_, _, (.head _), d12⟩
  | 12, _ => ⟨_, _, (.tail _ (.head _)), d1⟩
  | 13, _ => ⟨_, _, (.tail _ (.head _)), d12⟩
  | 14, _ => ⟨_, _, (.tail _ (.tail _ (.head _))), d12⟩
  | 15, _ => ⟨_, _, (.tail _ (.tail _ (.head _))), d1⟩
  | 16, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.head _)))), d1⟩
  | 17, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))), d1⟩
  | 18, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))), d1⟩
  | 19, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))), d1⟩
  | 20, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))), d1⟩
  | 21, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.head _)))), d12⟩
  | 22, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))), d1⟩
  | 23, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))), d1⟩
  | 24, _ => ⟨_, _, (.head _), d2⟩
  | 25, _ => ⟨_, _, (.tail _ (.head _)), d2⟩
  | 26, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))), d12⟩
  | 27, _ => ⟨_, _, (.tail _ (.tail _ (.head _))), d2⟩
  | 28, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.head _)))), d2⟩
  | 29, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))), d12⟩
  | 30, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))), d2⟩
  | _ + 31, h => absurd h (by omega)
theorem dg1 : ∀ o, o < 31 → DC.Dg E (31 + o)
  | 0, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))), d12⟩
  | 1, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))), d2⟩
  | 2, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))), d2⟩
  | 3, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))), d12⟩
  | 4, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))), d12⟩
  | 5, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))), d12⟩
  | 6, _ => ⟨_, _, (.head _), d13⟩
  | 7, _ => ⟨_, _, (.tail _ (.head _)), d13⟩
  | 8, _ => ⟨_, _, (.tail _ (.tail _ (.head _))), d13⟩
  | 9, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))), d2⟩
  | 10, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))), d2⟩
  | 11, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))), d2⟩
  | 12, _ => ⟨_, _, (.head _), d3⟩
  | 13, _ => ⟨_, _, (.tail _ (.head _)), d3⟩
  | 14, _ => ⟨_, _, (.tail _ (.tail _ (.head _))), d3⟩
  | 15, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.head _)))), d3⟩
  | 16, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.head _)))), d13⟩
  | 17, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))), d3⟩
  | 18, _ => ⟨_, _, (.head _), d22⟩
  | 19, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))), d3⟩
  | 20, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))), d3⟩
  | 21, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))), d3⟩
  | 22, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))), d13⟩
  | 23, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))), d3⟩
  | 24, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))), d13⟩
  | 25, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))), d3⟩
  | 26, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))), d13⟩
  | 27, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))), d13⟩
  | 28, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))), d13⟩
  | 29, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))), d13⟩
  | 30, _ => ⟨_, _, (.head _), d14⟩
  | _ + 31, h => absurd h (by omega)
theorem dg2 : ∀ o, o < 31 → DC.Dg E (62 + o)
  | 0, _ => ⟨_, _, (.tail _ (.head _)), d14⟩
  | 1, _ => ⟨_, _, (.tail _ (.tail _ (.head _))), d14⟩
  | 2, _ => ⟨_, _, (.head _), d4⟩
  | 3, _ => ⟨_, _, (.tail _ (.head _)), d4⟩
  | 4, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.head _)))), d14⟩
  | 5, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))), d14⟩
  | 6, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))), d14⟩
  | 7, _ => ⟨_, _, (.tail _ (.tail _ (.head _))), d4⟩
  | 8, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))), d14⟩
  | 9, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.head _)))), d4⟩
  | 10, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))), d4⟩
  | 11, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))), d14⟩
  | 12, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))), d14⟩
  | 13, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))), d4⟩
  | 14, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))), d4⟩
  | 15, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))), d14⟩
  | 16, _ => ⟨_, _, (.head _), d15⟩
  | 17, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))), d4⟩
  | 18, _ => ⟨_, _, (.tail _ (.head _)), d15⟩
  | 19, _ => ⟨_, _, (.tail _ (.tail _ (.head _))), d15⟩
  | 20, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))), d4⟩
  | 21, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))), d4⟩
  | 22, _ => ⟨_, _, (.head _), d5⟩
  | 23, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.head _)))), d15⟩
  | 24, _ => ⟨_, _, (.tail _ (.head _)), d5⟩
  | 25, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))), d15⟩
  | 26, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))), d15⟩
  | 27, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))), d15⟩
  | 28, _ => ⟨_, _, (.tail _ (.tail _ (.head _))), d5⟩
  | 29, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.head _)))), d5⟩
  | 30, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))), d5⟩
  | _ + 31, h => absurd h (by omega)
theorem dg3 : ∀ o, o < 31 → DC.Dg E (93 + o)
  | 0, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))), d15⟩
  | 1, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))), d15⟩
  | 2, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))), d5⟩
  | 3, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))), d15⟩
  | 4, _ => ⟨_, _, (.head _), d16⟩
  | 5, _ => ⟨_, _, (.tail _ (.head _)), d16⟩
  | 6, _ => ⟨_, _, (.tail _ (.tail _ (.head _))), d16⟩
  | 7, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))), d5⟩
  | 8, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.head _)))), d16⟩
  | 9, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))), d16⟩
  | 10, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))), d5⟩
  | 11, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))), d5⟩
  | 12, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))), d5⟩
  | 13, _ => ⟨_, _, (.head _), d6⟩
  | 14, _ => ⟨_, _, (.tail _ (.head _)), d6⟩
  | 15, _ => ⟨_, _, (.tail _ (.tail _ (.head _))), d6⟩
  | 16, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.head _)))), d6⟩
  | 17, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))), d6⟩
  | 18, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))), d6⟩
  | 19, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))), d6⟩
  | 20, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))), d6⟩
  | 21, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))), d16⟩
  | 22, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))), d6⟩
  | 23, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))), d16⟩
  | 24, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))), d16⟩
  | 25, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))), d6⟩
  | 26, _ => ⟨_, _, (.head _), d7⟩
  | 27, _ => ⟨_, _, (.tail _ (.head _)), d7⟩
  | 28, _ => ⟨_, _, (.tail _ (.tail _ (.head _))), d7⟩
  | 29, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.head _)))), d7⟩
  | 30, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))), d7⟩
  | _ + 31, h => absurd h (by omega)
theorem dg4 : ∀ o, o < 31 → DC.Dg E (124 + o)
  | 0, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))), d16⟩
  | 1, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))), d7⟩
  | 2, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))), d7⟩
  | 3, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))), d7⟩
  | 4, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))), d7⟩
  | 5, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))), d16⟩
  | 6, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))), d7⟩
  | 7, _ => ⟨_, _, (.head _), d8⟩
  | 8, _ => ⟨_, _, (.head _), d17⟩
  | 9, _ => ⟨_, _, (.tail _ (.head _)), d8⟩
  | 10, _ => ⟨_, _, (.tail _ (.head _)), d17⟩
  | 11, _ => ⟨_, _, (.tail _ (.tail _ (.head _))), d8⟩
  | 12, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.head _)))), d8⟩
  | 13, _ => ⟨_, _, (.tail _ (.tail _ (.head _))), d17⟩
  | 14, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.head _)))), d17⟩
  | 15, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))), d17⟩
  | 16, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))), d17⟩
  | 17, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))), d17⟩
  | 18, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))), d17⟩
  | 19, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))), d8⟩
  | 20, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))), d8⟩
  | 21, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))), d8⟩
  | 22, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))), d8⟩
  | 23, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))), d8⟩
  | 24, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))), d8⟩
  | 25, _ => ⟨_, _, (.head _), d9⟩
  | 26, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))), d17⟩
  | 27, _ => ⟨_, _, (.tail _ (.head _)), d9⟩
  | 28, _ => ⟨_, _, (.tail _ (.head _)), d22⟩
  | 29, _ => ⟨_, _, (.tail _ (.tail _ (.head _))), d9⟩
  | 30, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.head _)))), d9⟩
  | _ + 31, h => absurd h (by omega)
theorem dg5 : ∀ o, o < 31 → DC.Dg E (155 + o)
  | 0, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))), d9⟩
  | 1, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))), d17⟩
  | 2, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))), d9⟩
  | 3, _ => ⟨_, _, (.head _), d18⟩
  | 4, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))), d9⟩
  | 5, _ => ⟨_, _, (.tail _ (.head _)), d18⟩
  | 6, _ => ⟨_, _, (.tail _ (.tail _ (.head _))), d18⟩
  | 7, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.head _)))), d18⟩
  | 8, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))), d18⟩
  | 9, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))), d18⟩
  | 10, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))), d18⟩
  | 11, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))), d18⟩
  | 12, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))), d9⟩
  | 13, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))), d9⟩
  | 14, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))), d18⟩
  | 15, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))), d18⟩
  | 16, _ => ⟨_, _, (.head _), d19⟩
  | 17, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))), d9⟩
  | 18, _ => ⟨_, _, (.tail _ (.head _)), d19⟩
  | 19, _ => ⟨_, _, (.head _), d10⟩
  | 20, _ => ⟨_, _, (.tail _ (.head _)), d10⟩
  | 21, _ => ⟨_, _, (.tail _ (.tail _ (.head _))), d19⟩
  | 22, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.head _)))), d19⟩
  | 23, _ => ⟨_, _, (.tail _ (.tail _ (.head _))), d10⟩
  | 24, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.head _)))), d10⟩
  | 25, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))), d19⟩
  | 26, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))), d19⟩
  | 27, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))), d10⟩
  | 28, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))), d19⟩
  | 29, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))), d19⟩
  | 30, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))), d10⟩
  | _ + 31, h => absurd h (by omega)
theorem dg6 : ∀ o, o < 31 → DC.Dg E (186 + o)
  | 0, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))), d10⟩
  | 1, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))), d10⟩
  | 2, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))), d19⟩
  | 3, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))), d10⟩
  | 4, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))), d19⟩
  | 5, _ => ⟨_, _, (.head _), d20⟩
  | 6, _ => ⟨_, _, (.tail _ (.head _)), d20⟩
  | 7, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))), d10⟩
  | 8, _ => ⟨_, _, (.head _), d11⟩
  | 9, _ => ⟨_, _, (.tail _ (.head _)), d11⟩
  | 10, _ => ⟨_, _, (.tail _ (.tail _ (.head _))), d20⟩
  | 11, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.head _)))), d20⟩
  | 12, _ => ⟨_, _, (.tail _ (.tail _ (.head _))), d11⟩
  | 13, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))), d20⟩
  | 14, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))), d20⟩
  | 15, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))), d20⟩
  | 16, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))), d20⟩
  | 17, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.head _)))), d11⟩
  | 18, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))), d20⟩
  | 19, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))), d20⟩
  | 20, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))), d11⟩
  | 21, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))), d11⟩
  | 22, _ => ⟨_, _, (.head _), d21⟩
  | 23, _ => ⟨_, _, (.tail _ (.tail _ (.head _))), d22⟩
  | 24, _ => ⟨_, _, (.tail _ (.head _)), d21⟩
  | 25, _ => ⟨_, _, (.tail _ (.tail _ (.head _))), d21⟩
  | 26, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.head _)))), d21⟩
  | 27, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))), d11⟩
  | 28, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))), d21⟩
  | 29, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))), d21⟩
  | 30, _ => ⟨_, _, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))), d11⟩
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
theorem bad30_0 : ∀ o, o < 31 → E.Bad 30 943 (58, 1, 498199390) (0 + o)
  | 0, _ => DC.bad_dead geo8 facts cap optIn d0 (.head _) (.head _) (by decide +kernel) (by decide +kernel)
  | 1, _ => DC.bad_dead geo8 facts cap optIn d0 (.tail _ (.head _)) (.head _) (by decide +kernel) (by decide +kernel)
  | 2, _ => DC.bad_dead geo8 facts cap optIn d0 (.tail _ (.tail _ (.head _))) (.head _) (by decide +kernel) (by decide +kernel)
  | 3, _ => DC.bad_dead geo8 facts cap optIn d0 (.tail _ (.tail _ (.tail _ (.head _)))) (.head _) (by decide +kernel) (by decide +kernel)
  | 4, _ => DC.bad_dead geo8 facts cap optIn d0 (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.head _) (by decide +kernel) (by decide +kernel)
  | 5, _ => DC.bad_dead geo8 facts cap optIn d0 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.head _) (by decide +kernel) (by decide +kernel)
  | 6, _ => DC.bad_dead geo8 facts cap optIn d0 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.head _) (by decide +kernel) (by decide +kernel)
  | 7, _ => DC.bad_dead geo8 facts cap optIn d0 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.head _) (by decide +kernel) (by decide +kernel)
  | 8, _ => DC.bad_dead geo8 facts cap optIn d0 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.head _) (by decide +kernel) (by decide +kernel)
  | 9, _ => DC.bad_dead geo8 facts cap optIn d0 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.head _) (by decide +kernel) (by decide +kernel)
  | 10, _ => DC.bad_dead geo8 facts cap optIn d1 (.head _) (.head _) (by decide +kernel) (by decide +kernel)
  | 11, _ => DC.bad_dead geo8 facts cap optIn d12 (.head _) (.head _) (by decide +kernel) (by decide +kernel)
  | 12, _ => DC.bad_dead geo8 facts cap optIn d1 (.tail _ (.head _)) (.head _) (by decide +kernel) (by decide +kernel)
  | 13, _ => DC.bad_dead geo8 facts cap optIn d12 (.tail _ (.head _)) (.head _) (by decide +kernel) (by decide +kernel)
  | 14, _ => DC.bad_dead geo8 facts cap optIn d12 (.tail _ (.tail _ (.head _))) (.head _) (by decide +kernel) (by decide +kernel)
  | 15, _ => DC.bad_dead geo8 facts cap optIn d1 (.tail _ (.tail _ (.head _))) (.head _) (by decide +kernel) (by decide +kernel)
  | 16, _ => DC.bad_dead geo8 facts cap optIn d1 (.tail _ (.tail _ (.tail _ (.head _)))) (.head _) (by decide +kernel) (by decide +kernel)
  | 17, _ => DC.bad_dead geo8 facts cap optIn d1 (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.head _) (by decide +kernel) (by decide +kernel)
  | 18, _ => DC.bad_dead geo8 facts cap optIn d1 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.head _) (by decide +kernel) (by decide +kernel)
  | 19, _ => DC.bad_dead geo8 facts cap optIn d1 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.head _) (by decide +kernel) (by decide +kernel)
  | 20, _ => DC.bad_dead geo8 facts cap optIn d1 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.head _) (by decide +kernel) (by decide +kernel)
  | 21, _ => DC.bad_dead geo8 facts cap optIn d12 (.tail _ (.tail _ (.tail _ (.head _)))) (.head _) (by decide +kernel) (by decide +kernel)
  | 22, _ => DC.bad_dead geo8 facts cap optIn d1 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.head _) (by decide +kernel) (by decide +kernel)
  | 23, _ => DC.bad_dead geo8 facts cap optIn d1 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.head _) (by decide +kernel) (by decide +kernel)
  | 24, _ => DC.bad_dead geo8 facts cap optIn d2 (.head _) (.head _) (by decide +kernel) (by decide +kernel)
  | 25, _ => DC.bad_dead geo8 facts cap optIn d2 (.tail _ (.head _)) (.head _) (by decide +kernel) (by decide +kernel)
  | 26, _ => DC.bad_dead geo8 facts cap optIn d12 (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.head _) (by decide +kernel) (by decide +kernel)
  | 27, _ => DC.bad_dead geo8 facts cap optIn d2 (.tail _ (.tail _ (.head _))) (.head _) (by decide +kernel) (by decide +kernel)
  | 28, _ => DC.bad_dead geo8 facts cap optIn d2 (.tail _ (.tail _ (.tail _ (.head _)))) (.head _) (by decide +kernel) (by decide +kernel)
  | 29, _ => DC.bad_dead geo8 facts cap optIn d12 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.head _) (by decide +kernel) (by decide +kernel)
  | 30, _ => DC.bad_dead geo8 facts cap optIn d2 (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.head _) (by decide +kernel) (by decide +kernel)
  | _ + 31, h => absurd h (by omega)
theorem bad30_1 : ∀ o, o < 31 → E.Bad 30 943 (58, 1, 498199390) (31 + o)
  | 0, _ => DC.bad_dead geo8 facts cap optIn d12 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.head _) (by decide +kernel) (by decide +kernel)
  | 1, _ => DC.bad_dead geo8 facts cap optIn d2 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.head _) (by decide +kernel) (by decide +kernel)
  | 2, _ => DC.bad_dead geo8 facts cap optIn d2 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.head _) (by decide +kernel) (by decide +kernel)
  | 3, _ => DC.bad_dead geo8 facts cap optIn d12 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.head _) (by decide +kernel) (by decide +kernel)
  | 4, _ => DC.bad_dead geo8 facts cap optIn d12 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.head _) (by decide +kernel) (by decide +kernel)
  | 5, _ => DC.bad_dead geo8 facts cap optIn d12 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.head _) (by decide +kernel) (by decide +kernel)
  | 6, _ => DC.bad_dead geo8 facts cap optIn d13 (.head _) (.head _) (by decide +kernel) (by decide +kernel)
  | 7, _ => DC.bad_dead geo8 facts cap optIn d13 (.tail _ (.head _)) (.head _) (by decide +kernel) (by decide +kernel)
  | 8, _ => DC.bad_dead geo8 facts cap optIn d13 (.tail _ (.tail _ (.head _))) (.head _) (by decide +kernel) (by decide +kernel)
  | 9, _ => DC.bad_dead geo8 facts cap optIn d2 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.head _) (by decide +kernel) (by decide +kernel)
  | 10, _ => DC.bad_dead geo8 facts cap optIn d2 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.head _) (by decide +kernel) (by decide +kernel)
  | 11, _ => DC.bad_dead geo8 facts cap optIn d2 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.head _) (by decide +kernel) (by decide +kernel)
  | 12, _ => DC.bad_dead geo8 facts cap optIn d3 (.head _) (.head _) (by decide +kernel) (by decide +kernel)
  | 13, _ => DC.bad_dead geo8 facts cap optIn d3 (.tail _ (.head _)) (.head _) (by decide +kernel) (by decide +kernel)
  | 14, _ => DC.bad_dead geo8 facts cap optIn d3 (.tail _ (.tail _ (.head _))) (.head _) (by decide +kernel) (by decide +kernel)
  | 15, _ => DC.bad_dead geo8 facts cap optIn d3 (.tail _ (.tail _ (.tail _ (.head _)))) (.head _) (by decide +kernel) (by decide +kernel)
  | 16, _ => DC.bad_dead geo8 facts cap optIn d13 (.tail _ (.tail _ (.tail _ (.head _)))) (.head _) (by decide +kernel) (by decide +kernel)
  | 17, _ => DC.bad_dead geo8 facts cap optIn d3 (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.head _) (by decide +kernel) (by decide +kernel)
  | 18, _ => b30_49
  | 19, _ => DC.bad_dead geo8 facts cap optIn d3 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.head _) (by decide +kernel) (by decide +kernel)
  | 20, _ => DC.bad_dead geo8 facts cap optIn d3 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.head _) (by decide +kernel) (by decide +kernel)
  | 21, _ => DC.bad_dead geo8 facts cap optIn d3 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.head _) (by decide +kernel) (by decide +kernel)
  | 22, _ => DC.bad_dead geo8 facts cap optIn d13 (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.head _) (by decide +kernel) (by decide +kernel)
  | 23, _ => DC.bad_dead geo8 facts cap optIn d3 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.head _) (by decide +kernel) (by decide +kernel)
  | 24, _ => DC.bad_dead geo8 facts cap optIn d13 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.head _) (by decide +kernel) (by decide +kernel)
  | 25, _ => DC.bad_dead geo8 facts cap optIn d3 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.head _) (by decide +kernel) (by decide +kernel)
  | 26, _ => DC.bad_dead geo8 facts cap optIn d13 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.head _) (by decide +kernel) (by decide +kernel)
  | 27, _ => DC.bad_dead geo8 facts cap optIn d13 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.head _) (by decide +kernel) (by decide +kernel)
  | 28, _ => DC.bad_dead geo8 facts cap optIn d13 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.head _) (by decide +kernel) (by decide +kernel)
  | 29, _ => DC.bad_dead geo8 facts cap optIn d13 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.head _) (by decide +kernel) (by decide +kernel)
  | 30, _ => DC.bad_dead geo8 facts cap optIn d14 (.head _) (.head _) (by decide +kernel) (by decide +kernel)
  | _ + 31, h => absurd h (by omega)
theorem bad30_2 : ∀ o, o < 31 → E.Bad 30 943 (58, 1, 498199390) (62 + o)
  | 0, _ => DC.bad_dead geo8 facts cap optIn d14 (.tail _ (.head _)) (.head _) (by decide +kernel) (by decide +kernel)
  | 1, _ => DC.bad_dead geo8 facts cap optIn d14 (.tail _ (.tail _ (.head _))) (.head _) (by decide +kernel) (by decide +kernel)
  | 2, _ => DC.bad_dead geo8 facts cap optIn d4 (.head _) (.head _) (by decide +kernel) (by decide +kernel)
  | 3, _ => DC.bad_dead geo8 facts cap optIn d4 (.tail _ (.head _)) (.head _) (by decide +kernel) (by decide +kernel)
  | 4, _ => DC.bad_dead geo8 facts cap optIn d14 (.tail _ (.tail _ (.tail _ (.head _)))) (.head _) (by decide +kernel) (by decide +kernel)
  | 5, _ => DC.bad_dead geo8 facts cap optIn d14 (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.head _) (by decide +kernel) (by decide +kernel)
  | 6, _ => DC.bad_dead geo8 facts cap optIn d14 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.head _) (by decide +kernel) (by decide +kernel)
  | 7, _ => DC.bad_dead geo8 facts cap optIn d4 (.tail _ (.tail _ (.head _))) (.head _) (by decide +kernel) (by decide +kernel)
  | 8, _ => DC.bad_dead geo8 facts cap optIn d14 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.head _) (by decide +kernel) (by decide +kernel)
  | 9, _ => DC.bad_dead geo8 facts cap optIn d4 (.tail _ (.tail _ (.tail _ (.head _)))) (.head _) (by decide +kernel) (by decide +kernel)
  | 10, _ => DC.bad_dead geo8 facts cap optIn d4 (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.head _) (by decide +kernel) (by decide +kernel)
  | 11, _ => DC.bad_dead geo8 facts cap optIn d14 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.head _) (by decide +kernel) (by decide +kernel)
  | 12, _ => DC.bad_dead geo8 facts cap optIn d14 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.head _) (by decide +kernel) (by decide +kernel)
  | 13, _ => DC.bad_dead geo8 facts cap optIn d4 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.head _) (by decide +kernel) (by decide +kernel)
  | 14, _ => DC.bad_dead geo8 facts cap optIn d4 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.head _) (by decide +kernel) (by decide +kernel)
  | 15, _ => DC.bad_dead geo8 facts cap optIn d14 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.head _) (by decide +kernel) (by decide +kernel)
  | 16, _ => DC.bad_dead geo8 facts cap optIn d15 (.head _) (.head _) (by decide +kernel) (by decide +kernel)
  | 17, _ => DC.bad_dead geo8 facts cap optIn d4 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.head _) (by decide +kernel) (by decide +kernel)
  | 18, _ => DC.bad_dead geo8 facts cap optIn d15 (.tail _ (.head _)) (.head _) (by decide +kernel) (by decide +kernel)
  | 19, _ => DC.bad_dead geo8 facts cap optIn d15 (.tail _ (.tail _ (.head _))) (.head _) (by decide +kernel) (by decide +kernel)
  | 20, _ => DC.bad_dead geo8 facts cap optIn d4 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.head _) (by decide +kernel) (by decide +kernel)
  | 21, _ => DC.bad_dead geo8 facts cap optIn d4 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.head _) (by decide +kernel) (by decide +kernel)
  | 22, _ => DC.bad_dead geo8 facts cap optIn d5 (.head _) (.head _) (by decide +kernel) (by decide +kernel)
  | 23, _ => DC.bad_dead geo8 facts cap optIn d15 (.tail _ (.tail _ (.tail _ (.head _)))) (.head _) (by decide +kernel) (by decide +kernel)
  | 24, _ => DC.bad_dead geo8 facts cap optIn d5 (.tail _ (.head _)) (.head _) (by decide +kernel) (by decide +kernel)
  | 25, _ => DC.bad_dead geo8 facts cap optIn d15 (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.head _) (by decide +kernel) (by decide +kernel)
  | 26, _ => DC.bad_dead geo8 facts cap optIn d15 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.head _) (by decide +kernel) (by decide +kernel)
  | 27, _ => DC.bad_dead geo8 facts cap optIn d15 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.head _) (by decide +kernel) (by decide +kernel)
  | 28, _ => DC.bad_dead geo8 facts cap optIn d5 (.tail _ (.tail _ (.head _))) (.head _) (by decide +kernel) (by decide +kernel)
  | 29, _ => DC.bad_dead geo8 facts cap optIn d5 (.tail _ (.tail _ (.tail _ (.head _)))) (.head _) (by decide +kernel) (by decide +kernel)
  | 30, _ => DC.bad_dead geo8 facts cap optIn d5 (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.head _) (by decide +kernel) (by decide +kernel)
  | _ + 31, h => absurd h (by omega)
theorem bad30_3 : ∀ o, o < 31 → E.Bad 30 943 (58, 1, 498199390) (93 + o)
  | 0, _ => DC.bad_dead geo8 facts cap optIn d15 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.head _) (by decide +kernel) (by decide +kernel)
  | 1, _ => DC.bad_dead geo8 facts cap optIn d15 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.head _) (by decide +kernel) (by decide +kernel)
  | 2, _ => DC.bad_dead geo8 facts cap optIn d5 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.head _) (by decide +kernel) (by decide +kernel)
  | 3, _ => DC.bad_dead geo8 facts cap optIn d15 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.head _) (by decide +kernel) (by decide +kernel)
  | 4, _ => DC.bad_dead geo8 facts cap optIn d16 (.head _) (.head _) (by decide +kernel) (by decide +kernel)
  | 5, _ => DC.bad_dead geo8 facts cap optIn d16 (.tail _ (.head _)) (.head _) (by decide +kernel) (by decide +kernel)
  | 6, _ => DC.bad_dead geo8 facts cap optIn d16 (.tail _ (.tail _ (.head _))) (.head _) (by decide +kernel) (by decide +kernel)
  | 7, _ => DC.bad_dead geo8 facts cap optIn d5 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.head _) (by decide +kernel) (by decide +kernel)
  | 8, _ => DC.bad_dead geo8 facts cap optIn d16 (.tail _ (.tail _ (.tail _ (.head _)))) (.head _) (by decide +kernel) (by decide +kernel)
  | 9, _ => DC.bad_dead geo8 facts cap optIn d16 (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.head _) (by decide +kernel) (by decide +kernel)
  | 10, _ => DC.bad_dead geo8 facts cap optIn d5 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.head _) (by decide +kernel) (by decide +kernel)
  | 11, _ => DC.bad_dead geo8 facts cap optIn d5 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.head _) (by decide +kernel) (by decide +kernel)
  | 12, _ => DC.bad_dead geo8 facts cap optIn d5 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.head _) (by decide +kernel) (by decide +kernel)
  | 13, _ => DC.bad_dead geo8 facts cap optIn d6 (.head _) (.head _) (by decide +kernel) (by decide +kernel)
  | 14, _ => DC.bad_dead geo8 facts cap optIn d6 (.tail _ (.head _)) (.head _) (by decide +kernel) (by decide +kernel)
  | 15, _ => DC.bad_dead geo8 facts cap optIn d6 (.tail _ (.tail _ (.head _))) (.head _) (by decide +kernel) (by decide +kernel)
  | 16, _ => DC.bad_dead geo8 facts cap optIn d6 (.tail _ (.tail _ (.tail _ (.head _)))) (.head _) (by decide +kernel) (by decide +kernel)
  | 17, _ => DC.bad_dead geo8 facts cap optIn d6 (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.head _) (by decide +kernel) (by decide +kernel)
  | 18, _ => DC.bad_dead geo8 facts cap optIn d6 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.head _) (by decide +kernel) (by decide +kernel)
  | 19, _ => DC.bad_dead geo8 facts cap optIn d6 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.head _) (by decide +kernel) (by decide +kernel)
  | 20, _ => DC.bad_dead geo8 facts cap optIn d6 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.head _) (by decide +kernel) (by decide +kernel)
  | 21, _ => DC.bad_dead geo8 facts cap optIn d16 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.head _) (by decide +kernel) (by decide +kernel)
  | 22, _ => DC.bad_dead geo8 facts cap optIn d6 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.head _) (by decide +kernel) (by decide +kernel)
  | 23, _ => DC.bad_dead geo8 facts cap optIn d16 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.head _) (by decide +kernel) (by decide +kernel)
  | 24, _ => DC.bad_dead geo8 facts cap optIn d16 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.head _) (by decide +kernel) (by decide +kernel)
  | 25, _ => DC.bad_dead geo8 facts cap optIn d6 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.head _) (by decide +kernel) (by decide +kernel)
  | 26, _ => DC.bad_dead geo8 facts cap optIn d7 (.head _) (.head _) (by decide +kernel) (by decide +kernel)
  | 27, _ => DC.bad_dead geo8 facts cap optIn d7 (.tail _ (.head _)) (.head _) (by decide +kernel) (by decide +kernel)
  | 28, _ => DC.bad_dead geo8 facts cap optIn d7 (.tail _ (.tail _ (.head _))) (.head _) (by decide +kernel) (by decide +kernel)
  | 29, _ => DC.bad_dead geo8 facts cap optIn d7 (.tail _ (.tail _ (.tail _ (.head _)))) (.head _) (by decide +kernel) (by decide +kernel)
  | 30, _ => DC.bad_dead geo8 facts cap optIn d7 (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.head _) (by decide +kernel) (by decide +kernel)
  | _ + 31, h => absurd h (by omega)
theorem bad30_4 : ∀ o, o < 31 → E.Bad 30 943 (58, 1, 498199390) (124 + o)
  | 0, _ => DC.bad_dead geo8 facts cap optIn d16 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.head _) (by decide +kernel) (by decide +kernel)
  | 1, _ => DC.bad_dead geo8 facts cap optIn d7 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.head _) (by decide +kernel) (by decide +kernel)
  | 2, _ => DC.bad_dead geo8 facts cap optIn d7 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.head _) (by decide +kernel) (by decide +kernel)
  | 3, _ => DC.bad_dead geo8 facts cap optIn d7 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.head _) (by decide +kernel) (by decide +kernel)
  | 4, _ => DC.bad_dead geo8 facts cap optIn d7 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.head _) (by decide +kernel) (by decide +kernel)
  | 5, _ => DC.bad_dead geo8 facts cap optIn d16 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.head _) (by decide +kernel) (by decide +kernel)
  | 6, _ => DC.bad_dead geo8 facts cap optIn d7 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.head _) (by decide +kernel) (by decide +kernel)
  | 7, _ => DC.bad_dead geo8 facts cap optIn d8 (.head _) (.head _) (by decide +kernel) (by decide +kernel)
  | 8, _ => DC.bad_dead geo8 facts cap optIn d17 (.head _) (.head _) (by decide +kernel) (by decide +kernel)
  | 9, _ => DC.bad_dead geo8 facts cap optIn d8 (.tail _ (.head _)) (.head _) (by decide +kernel) (by decide +kernel)
  | 10, _ => DC.bad_dead geo8 facts cap optIn d17 (.tail _ (.head _)) (.head _) (by decide +kernel) (by decide +kernel)
  | 11, _ => DC.bad_dead geo8 facts cap optIn d8 (.tail _ (.tail _ (.head _))) (.head _) (by decide +kernel) (by decide +kernel)
  | 12, _ => DC.bad_dead geo8 facts cap optIn d8 (.tail _ (.tail _ (.tail _ (.head _)))) (.head _) (by decide +kernel) (by decide +kernel)
  | 13, _ => DC.bad_dead geo8 facts cap optIn d17 (.tail _ (.tail _ (.head _))) (.head _) (by decide +kernel) (by decide +kernel)
  | 14, _ => DC.bad_dead geo8 facts cap optIn d17 (.tail _ (.tail _ (.tail _ (.head _)))) (.head _) (by decide +kernel) (by decide +kernel)
  | 15, _ => DC.bad_dead geo8 facts cap optIn d17 (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.head _) (by decide +kernel) (by decide +kernel)
  | 16, _ => DC.bad_dead geo8 facts cap optIn d17 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.head _) (by decide +kernel) (by decide +kernel)
  | 17, _ => DC.bad_dead geo8 facts cap optIn d17 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.head _) (by decide +kernel) (by decide +kernel)
  | 18, _ => DC.bad_dead geo8 facts cap optIn d17 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.head _) (by decide +kernel) (by decide +kernel)
  | 19, _ => DC.bad_dead geo8 facts cap optIn d8 (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.head _) (by decide +kernel) (by decide +kernel)
  | 20, _ => DC.bad_dead geo8 facts cap optIn d8 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.head _) (by decide +kernel) (by decide +kernel)
  | 21, _ => DC.bad_dead geo8 facts cap optIn d8 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.head _) (by decide +kernel) (by decide +kernel)
  | 22, _ => DC.bad_dead geo8 facts cap optIn d8 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.head _) (by decide +kernel) (by decide +kernel)
  | 23, _ => DC.bad_dead geo8 facts cap optIn d8 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.head _) (by decide +kernel) (by decide +kernel)
  | 24, _ => DC.bad_dead geo8 facts cap optIn d8 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.head _) (by decide +kernel) (by decide +kernel)
  | 25, _ => DC.bad_dead geo8 facts cap optIn d9 (.head _) (.head _) (by decide +kernel) (by decide +kernel)
  | 26, _ => DC.bad_dead geo8 facts cap optIn d17 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.head _) (by decide +kernel) (by decide +kernel)
  | 27, _ => DC.bad_dead geo8 facts cap optIn d9 (.tail _ (.head _)) (.head _) (by decide +kernel) (by decide +kernel)
  | 28, _ => b30_152
  | 29, _ => DC.bad_dead geo8 facts cap optIn d9 (.tail _ (.tail _ (.head _))) (.head _) (by decide +kernel) (by decide +kernel)
  | 30, _ => DC.bad_dead geo8 facts cap optIn d9 (.tail _ (.tail _ (.tail _ (.head _)))) (.head _) (by decide +kernel) (by decide +kernel)
  | _ + 31, h => absurd h (by omega)
theorem bad30_5 : ∀ o, o < 31 → E.Bad 30 943 (58, 1, 498199390) (155 + o)
  | 0, _ => DC.bad_dead geo8 facts cap optIn d9 (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.head _) (by decide +kernel) (by decide +kernel)
  | 1, _ => DC.bad_dead geo8 facts cap optIn d17 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.head _) (by decide +kernel) (by decide +kernel)
  | 2, _ => DC.bad_dead geo8 facts cap optIn d9 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.head _) (by decide +kernel) (by decide +kernel)
  | 3, _ => DC.bad_dead geo8 facts cap optIn d18 (.head _) (.head _) (by decide +kernel) (by decide +kernel)
  | 4, _ => DC.bad_dead geo8 facts cap optIn d9 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.head _) (by decide +kernel) (by decide +kernel)
  | 5, _ => DC.bad_dead geo8 facts cap optIn d18 (.tail _ (.head _)) (.head _) (by decide +kernel) (by decide +kernel)
  | 6, _ => DC.bad_dead geo8 facts cap optIn d18 (.tail _ (.tail _ (.head _))) (.head _) (by decide +kernel) (by decide +kernel)
  | 7, _ => DC.bad_dead geo8 facts cap optIn d18 (.tail _ (.tail _ (.tail _ (.head _)))) (.head _) (by decide +kernel) (by decide +kernel)
  | 8, _ => DC.bad_dead geo8 facts cap optIn d18 (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.head _) (by decide +kernel) (by decide +kernel)
  | 9, _ => DC.bad_dead geo8 facts cap optIn d18 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.head _) (by decide +kernel) (by decide +kernel)
  | 10, _ => DC.bad_dead geo8 facts cap optIn d18 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.head _) (by decide +kernel) (by decide +kernel)
  | 11, _ => DC.bad_dead geo8 facts cap optIn d18 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.head _) (by decide +kernel) (by decide +kernel)
  | 12, _ => DC.bad_dead geo8 facts cap optIn d9 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.head _) (by decide +kernel) (by decide +kernel)
  | 13, _ => DC.bad_dead geo8 facts cap optIn d9 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.head _) (by decide +kernel) (by decide +kernel)
  | 14, _ => DC.bad_dead geo8 facts cap optIn d18 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.head _) (by decide +kernel) (by decide +kernel)
  | 15, _ => DC.bad_dead geo8 facts cap optIn d18 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.head _) (by decide +kernel) (by decide +kernel)
  | 16, _ => DC.bad_dead geo8 facts cap optIn d19 (.head _) (.head _) (by decide +kernel) (by decide +kernel)
  | 17, _ => DC.bad_dead geo8 facts cap optIn d9 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.head _) (by decide +kernel) (by decide +kernel)
  | 18, _ => DC.bad_dead geo8 facts cap optIn d19 (.tail _ (.head _)) (.head _) (by decide +kernel) (by decide +kernel)
  | 19, _ => DC.bad_dead geo8 facts cap optIn d10 (.head _) (.head _) (by decide +kernel) (by decide +kernel)
  | 20, _ => DC.bad_dead geo8 facts cap optIn d10 (.tail _ (.head _)) (.head _) (by decide +kernel) (by decide +kernel)
  | 21, _ => DC.bad_dead geo8 facts cap optIn d19 (.tail _ (.tail _ (.head _))) (.head _) (by decide +kernel) (by decide +kernel)
  | 22, _ => DC.bad_dead geo8 facts cap optIn d19 (.tail _ (.tail _ (.tail _ (.head _)))) (.head _) (by decide +kernel) (by decide +kernel)
  | 23, _ => DC.bad_dead geo8 facts cap optIn d10 (.tail _ (.tail _ (.head _))) (.head _) (by decide +kernel) (by decide +kernel)
  | 24, _ => DC.bad_dead geo8 facts cap optIn d10 (.tail _ (.tail _ (.tail _ (.head _)))) (.head _) (by decide +kernel) (by decide +kernel)
  | 25, _ => DC.bad_dead geo8 facts cap optIn d19 (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.head _) (by decide +kernel) (by decide +kernel)
  | 26, _ => DC.bad_dead geo8 facts cap optIn d19 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.head _) (by decide +kernel) (by decide +kernel)
  | 27, _ => DC.bad_dead geo8 facts cap optIn d10 (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.head _) (by decide +kernel) (by decide +kernel)
  | 28, _ => DC.bad_dead geo8 facts cap optIn d19 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.head _) (by decide +kernel) (by decide +kernel)
  | 29, _ => DC.bad_dead geo8 facts cap optIn d19 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.head _) (by decide +kernel) (by decide +kernel)
  | 30, _ => DC.bad_dead geo8 facts cap optIn d10 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.head _) (by decide +kernel) (by decide +kernel)
  | _ + 31, h => absurd h (by omega)
theorem bad30_6 : ∀ o, o < 31 → E.Bad 30 943 (58, 1, 498199390) (186 + o)
  | 0, _ => DC.bad_dead geo8 facts cap optIn d10 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.head _) (by decide +kernel) (by decide +kernel)
  | 1, _ => DC.bad_dead geo8 facts cap optIn d10 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.head _) (by decide +kernel) (by decide +kernel)
  | 2, _ => DC.bad_dead geo8 facts cap optIn d19 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.head _) (by decide +kernel) (by decide +kernel)
  | 3, _ => DC.bad_dead geo8 facts cap optIn d10 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.head _) (by decide +kernel) (by decide +kernel)
  | 4, _ => DC.bad_dead geo8 facts cap optIn d19 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.head _) (by decide +kernel) (by decide +kernel)
  | 5, _ => DC.bad_dead geo8 facts cap optIn d20 (.head _) (.head _) (by decide +kernel) (by decide +kernel)
  | 6, _ => DC.bad_dead geo8 facts cap optIn d20 (.tail _ (.head _)) (.head _) (by decide +kernel) (by decide +kernel)
  | 7, _ => DC.bad_dead geo8 facts cap optIn d10 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.head _) (by decide +kernel) (by decide +kernel)
  | 8, _ => DC.bad_dead geo8 facts cap optIn d11 (.head _) (.head _) (by decide +kernel) (by decide +kernel)
  | 9, _ => DC.bad_dead geo8 facts cap optIn d11 (.tail _ (.head _)) (.head _) (by decide +kernel) (by decide +kernel)
  | 10, _ => DC.bad_dead geo8 facts cap optIn d20 (.tail _ (.tail _ (.head _))) (.head _) (by decide +kernel) (by decide +kernel)
  | 11, _ => DC.bad_dead geo8 facts cap optIn d20 (.tail _ (.tail _ (.tail _ (.head _)))) (.head _) (by decide +kernel) (by decide +kernel)
  | 12, _ => DC.bad_dead geo8 facts cap optIn d11 (.tail _ (.tail _ (.head _))) (.head _) (by decide +kernel) (by decide +kernel)
  | 13, _ => DC.bad_dead geo8 facts cap optIn d20 (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.head _) (by decide +kernel) (by decide +kernel)
  | 14, _ => DC.bad_dead geo8 facts cap optIn d20 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.head _) (by decide +kernel) (by decide +kernel)
  | 15, _ => DC.bad_dead geo8 facts cap optIn d20 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.head _) (by decide +kernel) (by decide +kernel)
  | 16, _ => DC.bad_dead geo8 facts cap optIn d20 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.head _) (by decide +kernel) (by decide +kernel)
  | 17, _ => DC.bad_dead geo8 facts cap optIn d11 (.tail _ (.tail _ (.tail _ (.head _)))) (.head _) (by decide +kernel) (by decide +kernel)
  | 18, _ => DC.bad_dead geo8 facts cap optIn d20 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.head _) (by decide +kernel) (by decide +kernel)
  | 19, _ => DC.bad_dead geo8 facts cap optIn d20 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.head _) (by decide +kernel) (by decide +kernel)
  | 20, _ => DC.bad_dead geo8 facts cap optIn d11 (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.head _) (by decide +kernel) (by decide +kernel)
  | 21, _ => DC.bad_dead geo8 facts cap optIn d11 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.head _) (by decide +kernel) (by decide +kernel)
  | 22, _ => DC.bad_dead geo8 facts cap optIn d21 (.head _) (.head _) (by decide +kernel) (by decide +kernel)
  | 23, _ => b30_209
  | 24, _ => DC.bad_dead geo8 facts cap optIn d21 (.tail _ (.head _)) (.head _) (by decide +kernel) (by decide +kernel)
  | 25, _ => DC.bad_dead geo8 facts cap optIn d21 (.tail _ (.tail _ (.head _))) (.head _) (by decide +kernel) (by decide +kernel)
  | 26, _ => DC.bad_dead geo8 facts cap optIn d21 (.tail _ (.tail _ (.tail _ (.head _)))) (.head _) (by decide +kernel) (by decide +kernel)
  | 27, _ => DC.bad_dead geo8 facts cap optIn d11 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.head _) (by decide +kernel) (by decide +kernel)
  | 28, _ => DC.bad_dead geo8 facts cap optIn d21 (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.head _) (by decide +kernel) (by decide +kernel)
  | 29, _ => DC.bad_dead geo8 facts cap optIn d21 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.head _) (by decide +kernel) (by decide +kernel)
  | 30, _ => DC.bad_dead geo8 facts cap optIn d11 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.head _) (by decide +kernel) (by decide +kernel)
  | _ + 31, h => absurd h (by omega)
theorem bad30 (o : Nat) (h : o < E.Q) : E.Bad 30 943 (58, 1, 498199390) o := by
  have h : o < 217 := h
  by_cases h0 : o < 31
  · have := bad30_0 (o - 0) (by omega); rwa [show 0 + (o - 0) = o by omega] at this
  by_cases h1 : o < 62
  · have := bad30_1 (o - 31) (by omega); rwa [show 31 + (o - 31) = o by omega] at this
  by_cases h2 : o < 93
  · have := bad30_2 (o - 62) (by omega); rwa [show 62 + (o - 62) = o by omega] at this
  by_cases h3 : o < 124
  · have := bad30_3 (o - 93) (by omega); rwa [show 93 + (o - 93) = o by omega] at this
  by_cases h4 : o < 155
  · have := bad30_4 (o - 124) (by omega); rwa [show 124 + (o - 124) = o by omega] at this
  by_cases h5 : o < 186
  · have := bad30_5 (o - 155) (by omega); rwa [show 155 + (o - 155) = o by omega] at this
  by_cases h6 : o < 217
  · have := bad30_6 (o - 186) (by omega); rwa [show 186 + (o - 186) = o by omega] at this
  omega
/-- lists of 30 types -/
theorem low30 (T : List (Ty 8)) (hT : MissL opt T) (hD : ∀ y, y ∈ T → E.In (code 8 (rel y))) (hl : T.length = 30) : 943 < pairs (fun x y => (Ty.co x y : Int)) T :=
  DC.stage geo8 facts cap clu cov diag (n := 30) (s0 := (58, 1, 498199390)) (by decide +kernel) (by decide) bad30 T hT hD hl
theorem bad31_0 : ∀ o, o < 31 → E.Bad 31 1011 (60, 1, 499587041) (0 + o)
  | 0, _ => DC.bad_dead geo8 facts cap optIn d0 (.head _) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 1, _ => DC.bad_dead geo8 facts cap optIn d0 (.tail _ (.head _)) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 2, _ => DC.bad_dead geo8 facts cap optIn d0 (.tail _ (.tail _ (.head _))) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 3, _ => DC.bad_dead geo8 facts cap optIn d0 (.tail _ (.tail _ (.tail _ (.head _)))) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 4, _ => DC.bad_dead geo8 facts cap optIn d0 (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 5, _ => DC.bad_dead geo8 facts cap optIn d0 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 6, _ => DC.bad_dead geo8 facts cap optIn d0 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 7, _ => DC.bad_dead geo8 facts cap optIn d0 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 8, _ => DC.bad_dead geo8 facts cap optIn d0 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 9, _ => DC.bad_dead geo8 facts cap optIn d0 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 10, _ => DC.bad_dead geo8 facts cap optIn d1 (.head _) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 11, _ => b31_11
  | 12, _ => DC.bad_dead geo8 facts cap optIn d1 (.tail _ (.head _)) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 13, _ => b31_13
  | 14, _ => b31_14
  | 15, _ => DC.bad_dead geo8 facts cap optIn d1 (.tail _ (.tail _ (.head _))) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 16, _ => DC.bad_dead geo8 facts cap optIn d1 (.tail _ (.tail _ (.tail _ (.head _)))) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 17, _ => DC.bad_dead geo8 facts cap optIn d1 (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 18, _ => DC.bad_dead geo8 facts cap optIn d1 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 19, _ => DC.bad_dead geo8 facts cap optIn d1 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 20, _ => DC.bad_dead geo8 facts cap optIn d1 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 21, _ => b31_21
  | 22, _ => DC.bad_dead geo8 facts cap optIn d1 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 23, _ => DC.bad_dead geo8 facts cap optIn d1 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 24, _ => DC.bad_dead geo8 facts cap optIn d2 (.head _) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 25, _ => DC.bad_dead geo8 facts cap optIn d2 (.tail _ (.head _)) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 26, _ => b31_26
  | 27, _ => DC.bad_dead geo8 facts cap optIn d2 (.tail _ (.tail _ (.head _))) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 28, _ => DC.bad_dead geo8 facts cap optIn d2 (.tail _ (.tail _ (.tail _ (.head _)))) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 29, _ => b31_29
  | 30, _ => DC.bad_dead geo8 facts cap optIn d2 (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | _ + 31, h => absurd h (by omega)
theorem bad31_1 : ∀ o, o < 31 → E.Bad 31 1011 (60, 1, 499587041) (31 + o)
  | 0, _ => b31_31
  | 1, _ => DC.bad_dead geo8 facts cap optIn d2 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 2, _ => DC.bad_dead geo8 facts cap optIn d2 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 3, _ => b31_34
  | 4, _ => b31_35
  | 5, _ => b31_36
  | 6, _ => b31_37
  | 7, _ => b31_38
  | 8, _ => b31_39
  | 9, _ => DC.bad_dead geo8 facts cap optIn d2 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 10, _ => DC.bad_dead geo8 facts cap optIn d2 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 11, _ => DC.bad_dead geo8 facts cap optIn d2 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 12, _ => DC.bad_dead geo8 facts cap optIn d3 (.head _) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 13, _ => DC.bad_dead geo8 facts cap optIn d3 (.tail _ (.head _)) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 14, _ => DC.bad_dead geo8 facts cap optIn d3 (.tail _ (.tail _ (.head _))) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 15, _ => DC.bad_dead geo8 facts cap optIn d3 (.tail _ (.tail _ (.tail _ (.head _)))) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 16, _ => b31_47
  | 17, _ => DC.bad_dead geo8 facts cap optIn d3 (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 18, _ => DC.bad_dead geo8 facts cap optIn d22 (.head _) (.head _) (by decide +kernel) (by decide +kernel)
  | 19, _ => DC.bad_dead geo8 facts cap optIn d3 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 20, _ => DC.bad_dead geo8 facts cap optIn d3 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 21, _ => DC.bad_dead geo8 facts cap optIn d3 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 22, _ => b31_53
  | 23, _ => DC.bad_dead geo8 facts cap optIn d3 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 24, _ => b31_55
  | 25, _ => DC.bad_dead geo8 facts cap optIn d3 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 26, _ => b31_57
  | 27, _ => b31_58
  | 28, _ => b31_59
  | 29, _ => b31_60
  | 30, _ => b31_61
  | _ + 31, h => absurd h (by omega)
theorem bad31_2 : ∀ o, o < 31 → E.Bad 31 1011 (60, 1, 499587041) (62 + o)
  | 0, _ => b31_62
  | 1, _ => b31_63
  | 2, _ => DC.bad_dead geo8 facts cap optIn d4 (.head _) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 3, _ => DC.bad_dead geo8 facts cap optIn d4 (.tail _ (.head _)) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 4, _ => b31_66
  | 5, _ => b31_67
  | 6, _ => b31_68
  | 7, _ => DC.bad_dead geo8 facts cap optIn d4 (.tail _ (.tail _ (.head _))) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 8, _ => b31_70
  | 9, _ => DC.bad_dead geo8 facts cap optIn d4 (.tail _ (.tail _ (.tail _ (.head _)))) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 10, _ => DC.bad_dead geo8 facts cap optIn d4 (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 11, _ => b31_73
  | 12, _ => b31_74
  | 13, _ => DC.bad_dead geo8 facts cap optIn d4 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 14, _ => DC.bad_dead geo8 facts cap optIn d4 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 15, _ => b31_77
  | 16, _ => b31_78
  | 17, _ => DC.bad_dead geo8 facts cap optIn d4 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 18, _ => b31_80
  | 19, _ => b31_81
  | 20, _ => DC.bad_dead geo8 facts cap optIn d4 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 21, _ => DC.bad_dead geo8 facts cap optIn d4 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 22, _ => DC.bad_dead geo8 facts cap optIn d5 (.head _) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 23, _ => b31_85
  | 24, _ => DC.bad_dead geo8 facts cap optIn d5 (.tail _ (.head _)) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 25, _ => b31_87
  | 26, _ => b31_88
  | 27, _ => b31_89
  | 28, _ => DC.bad_dead geo8 facts cap optIn d5 (.tail _ (.tail _ (.head _))) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 29, _ => DC.bad_dead geo8 facts cap optIn d5 (.tail _ (.tail _ (.tail _ (.head _)))) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 30, _ => DC.bad_dead geo8 facts cap optIn d5 (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | _ + 31, h => absurd h (by omega)
theorem bad31_3 : ∀ o, o < 31 → E.Bad 31 1011 (60, 1, 499587041) (93 + o)
  | 0, _ => b31_93
  | 1, _ => b31_94
  | 2, _ => DC.bad_dead geo8 facts cap optIn d5 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 3, _ => b31_96
  | 4, _ => b31_97
  | 5, _ => b31_98
  | 6, _ => b31_99
  | 7, _ => DC.bad_dead geo8 facts cap optIn d5 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 8, _ => b31_101
  | 9, _ => b31_102
  | 10, _ => DC.bad_dead geo8 facts cap optIn d5 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 11, _ => DC.bad_dead geo8 facts cap optIn d5 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 12, _ => DC.bad_dead geo8 facts cap optIn d5 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 13, _ => DC.bad_dead geo8 facts cap optIn d6 (.head _) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 14, _ => DC.bad_dead geo8 facts cap optIn d6 (.tail _ (.head _)) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 15, _ => DC.bad_dead geo8 facts cap optIn d6 (.tail _ (.tail _ (.head _))) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 16, _ => DC.bad_dead geo8 facts cap optIn d6 (.tail _ (.tail _ (.tail _ (.head _)))) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 17, _ => DC.bad_dead geo8 facts cap optIn d6 (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 18, _ => DC.bad_dead geo8 facts cap optIn d6 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 19, _ => DC.bad_dead geo8 facts cap optIn d6 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 20, _ => DC.bad_dead geo8 facts cap optIn d6 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 21, _ => b31_114
  | 22, _ => DC.bad_dead geo8 facts cap optIn d6 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 23, _ => b31_116
  | 24, _ => b31_117
  | 25, _ => DC.bad_dead geo8 facts cap optIn d6 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 26, _ => DC.bad_dead geo8 facts cap optIn d7 (.head _) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 27, _ => DC.bad_dead geo8 facts cap optIn d7 (.tail _ (.head _)) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 28, _ => DC.bad_dead geo8 facts cap optIn d7 (.tail _ (.tail _ (.head _))) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 29, _ => DC.bad_dead geo8 facts cap optIn d7 (.tail _ (.tail _ (.tail _ (.head _)))) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 30, _ => DC.bad_dead geo8 facts cap optIn d7 (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | _ + 31, h => absurd h (by omega)
theorem bad31_4 : ∀ o, o < 31 → E.Bad 31 1011 (60, 1, 499587041) (124 + o)
  | 0, _ => b31_124
  | 1, _ => DC.bad_dead geo8 facts cap optIn d7 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 2, _ => DC.bad_dead geo8 facts cap optIn d7 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 3, _ => DC.bad_dead geo8 facts cap optIn d7 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 4, _ => DC.bad_dead geo8 facts cap optIn d7 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 5, _ => b31_129
  | 6, _ => DC.bad_dead geo8 facts cap optIn d7 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 7, _ => DC.bad_dead geo8 facts cap optIn d8 (.head _) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 8, _ => b31_132
  | 9, _ => DC.bad_dead geo8 facts cap optIn d8 (.tail _ (.head _)) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 10, _ => b31_134
  | 11, _ => DC.bad_dead geo8 facts cap optIn d8 (.tail _ (.tail _ (.head _))) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 12, _ => DC.bad_dead geo8 facts cap optIn d8 (.tail _ (.tail _ (.tail _ (.head _)))) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 13, _ => b31_137
  | 14, _ => b31_138
  | 15, _ => b31_139
  | 16, _ => b31_140
  | 17, _ => b31_141
  | 18, _ => b31_142
  | 19, _ => DC.bad_dead geo8 facts cap optIn d8 (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 20, _ => DC.bad_dead geo8 facts cap optIn d8 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 21, _ => DC.bad_dead geo8 facts cap optIn d8 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 22, _ => DC.bad_dead geo8 facts cap optIn d8 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 23, _ => DC.bad_dead geo8 facts cap optIn d8 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 24, _ => DC.bad_dead geo8 facts cap optIn d8 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 25, _ => DC.bad_dead geo8 facts cap optIn d9 (.head _) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 26, _ => b31_150
  | 27, _ => DC.bad_dead geo8 facts cap optIn d9 (.tail _ (.head _)) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 28, _ => DC.bad_dead geo8 facts cap optIn d22 (.tail _ (.head _)) (.head _) (by decide +kernel) (by decide +kernel)
  | 29, _ => DC.bad_dead geo8 facts cap optIn d9 (.tail _ (.tail _ (.head _))) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 30, _ => DC.bad_dead geo8 facts cap optIn d9 (.tail _ (.tail _ (.tail _ (.head _)))) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | _ + 31, h => absurd h (by omega)
theorem bad31_5 : ∀ o, o < 31 → E.Bad 31 1011 (60, 1, 499587041) (155 + o)
  | 0, _ => DC.bad_dead geo8 facts cap optIn d9 (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 1, _ => b31_156
  | 2, _ => DC.bad_dead geo8 facts cap optIn d9 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 3, _ => b31_158
  | 4, _ => DC.bad_dead geo8 facts cap optIn d9 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 5, _ => b31_160
  | 6, _ => b31_161
  | 7, _ => b31_162
  | 8, _ => b31_163
  | 9, _ => b31_164
  | 10, _ => b31_165
  | 11, _ => b31_166
  | 12, _ => DC.bad_dead geo8 facts cap optIn d9 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 13, _ => DC.bad_dead geo8 facts cap optIn d9 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 14, _ => b31_169
  | 15, _ => b31_170
  | 16, _ => b31_171
  | 17, _ => DC.bad_dead geo8 facts cap optIn d9 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 18, _ => b31_173
  | 19, _ => DC.bad_dead geo8 facts cap optIn d10 (.head _) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 20, _ => DC.bad_dead geo8 facts cap optIn d10 (.tail _ (.head _)) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 21, _ => b31_176
  | 22, _ => b31_177
  | 23, _ => DC.bad_dead geo8 facts cap optIn d10 (.tail _ (.tail _ (.head _))) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 24, _ => DC.bad_dead geo8 facts cap optIn d10 (.tail _ (.tail _ (.tail _ (.head _)))) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 25, _ => b31_180
  | 26, _ => b31_181
  | 27, _ => DC.bad_dead geo8 facts cap optIn d10 (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 28, _ => b31_183
  | 29, _ => b31_184
  | 30, _ => DC.bad_dead geo8 facts cap optIn d10 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | _ + 31, h => absurd h (by omega)
theorem bad31_6 : ∀ o, o < 31 → E.Bad 31 1011 (60, 1, 499587041) (186 + o)
  | 0, _ => DC.bad_dead geo8 facts cap optIn d10 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 1, _ => DC.bad_dead geo8 facts cap optIn d10 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 2, _ => b31_188
  | 3, _ => DC.bad_dead geo8 facts cap optIn d10 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 4, _ => b31_190
  | 5, _ => b31_191
  | 6, _ => b31_192
  | 7, _ => DC.bad_dead geo8 facts cap optIn d10 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 8, _ => DC.bad_dead geo8 facts cap optIn d11 (.head _) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 9, _ => DC.bad_dead geo8 facts cap optIn d11 (.tail _ (.head _)) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 10, _ => b31_196
  | 11, _ => b31_197
  | 12, _ => DC.bad_dead geo8 facts cap optIn d11 (.tail _ (.tail _ (.head _))) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 13, _ => b31_199
  | 14, _ => b31_200
  | 15, _ => b31_201
  | 16, _ => b31_202
  | 17, _ => DC.bad_dead geo8 facts cap optIn d11 (.tail _ (.tail _ (.tail _ (.head _)))) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 18, _ => b31_204
  | 19, _ => b31_205
  | 20, _ => DC.bad_dead geo8 facts cap optIn d11 (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 21, _ => DC.bad_dead geo8 facts cap optIn d11 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 22, _ => b31_208
  | 23, _ => DC.bad_dead geo8 facts cap optIn d22 (.tail _ (.tail _ (.head _))) (.head _) (by decide +kernel) (by decide +kernel)
  | 24, _ => b31_210
  | 25, _ => b31_211
  | 26, _ => b31_212
  | 27, _ => DC.bad_dead geo8 facts cap optIn d11 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | 28, _ => b31_214
  | 29, _ => b31_215
  | 30, _ => DC.bad_dead geo8 facts cap optIn d11 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)
  | _ + 31, h => absurd h (by omega)
theorem bad31 (o : Nat) (h : o < E.Q) : E.Bad 31 1011 (60, 1, 499587041) o := by
  have h : o < 217 := h
  by_cases h0 : o < 31
  · have := bad31_0 (o - 0) (by omega); rwa [show 0 + (o - 0) = o by omega] at this
  by_cases h1 : o < 62
  · have := bad31_1 (o - 31) (by omega); rwa [show 31 + (o - 31) = o by omega] at this
  by_cases h2 : o < 93
  · have := bad31_2 (o - 62) (by omega); rwa [show 62 + (o - 62) = o by omega] at this
  by_cases h3 : o < 124
  · have := bad31_3 (o - 93) (by omega); rwa [show 93 + (o - 93) = o by omega] at this
  by_cases h4 : o < 155
  · have := bad31_4 (o - 124) (by omega); rwa [show 124 + (o - 124) = o by omega] at this
  by_cases h5 : o < 186
  · have := bad31_5 (o - 155) (by omega); rwa [show 155 + (o - 155) = o by omega] at this
  by_cases h6 : o < 217
  · have := bad31_6 (o - 186) (by omega); rwa [show 186 + (o - 186) = o by omega] at this
  omega
/-- lists of 31 types -/
theorem low31 (T : List (Ty 8)) (hT : MissL opt T) (hD : ∀ y, y ∈ T → E.In (code 8 (rel y))) (hl : T.length = 31) : 1011 < pairs (fun x y => (Ty.co x y : Int)) T :=
  DC.stage geo8 facts cap clu cov diag (n := 31) (s0 := (60, 1, 499587041)) (by decide +kernel) (by decide) bad31 T hT hD hl
end BookCrossing.K8.Small.E31
