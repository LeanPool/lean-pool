/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Rank.TwelveTypes
public import LeanPool.LiebPermanentalDominance.LiebAll.Rank.TwelveFast

/-! # Width-twelve price plans 48 through 50 -/

public section

namespace LiebAll.Rank.Twelve

/-- Payment plan 48 for the width-twelve strip comparison with its associated finite check. -/
@[expose] def plan48 : List (List ℕ × Plan) := [
  ([19, 18, 17, 16, 15, 14, 13, 12, 11, 10, 7, 6],
    [(1, 1, 1736040000000), (1, 2, 658229999999), (1, 3, 18318198681), (1, 4, 9009340029)]),
  ([19, 18, 17, 16, 15, 14, 13, 12, 11, 9, 7, 6],
    [(1, 1, 6642239999999), (1, 2, 81030000000), (1, 3, 14646669178), (1, 4, 10823029777)]),
  ([20, 19, 18, 17, 16, 14, 13, 12, 11, 10, 9, 5],
    [(0, 3, 1204782277), (1, 1, 6593399999999), (1, 2, 123130422794), (1, 3, 8740885589), (1, 5,
      462271028)]),
  ([20, 19, 18, 17, 15, 14, 13, 12, 11, 10, 9, 5],
    [(1, 1, 6593400000000), (1, 2, 134896481092), (1, 3, 65345011392), (1, 5, 562918718)]),
  ([20, 19, 18, 16, 15, 14, 13, 12, 11, 10, 9, 5],
    [(1, 1, 6593400000000), (1, 2, 150584558823), (1, 3, 67779745989), (1, 4, 123649512), (1, 5,
      593049699)])]

theorem plan48_ok : plan48.all (fun a => verify a.1 a.2) = true := by decide +kernel

/-- Payment plan 49 for the width-twelve strip comparison with its associated finite check. -/
@[expose] def plan49 : List (List ℕ × Plan) := [
  ([21, 19, 17, 16, 15, 14, 13, 12, 11, 10, 9, 5],
    [(0, 3, 1233696199), (1, 1, 6593400000000), (1, 2, 172547867647), (1, 3, 7857462949), (1, 5,
      560531920)]),
  ([20, 19, 17, 16, 15, 14, 13, 12, 11, 10, 9, 5],
    [(1, 1, 6593400000000), (1, 2, 172547867647), (1, 3, 56196127262), (1, 4, 3378568013), (1, 5,
      355201976)]),
  ([21, 18, 17, 16, 15, 14, 13, 12, 11, 10, 9, 5],
    [(1, 1, 6593400000000), (1, 2, 205492830882), (1, 3, 59020417918), (1, 4, 4023561546), (1, 5,
      397605676)]),
  ([20, 18, 17, 16, 15, 14, 13, 12, 11, 10, 9, 5],
    [(1, 1, 6593400000000), (1, 2, 205492830882), (1, 3, 59020417918), (1, 4, 4023561546), (1, 5,
      397605676)]),
  ([19, 18, 17, 16, 15, 14, 13, 12, 11, 10, 9, 5],
    [(1, 1, 6593400000000), (1, 2, 260401102941), (1, 3, 42998939336), (1, 4, 8890050745)])]

theorem plan49_ok : plan49.all (fun a => verify a.1 a.2) = true := by decide +kernel

/-- Payment plan 50 for the width-twelve strip comparison with its associated finite check. -/
@[expose] def plan50 : List (List ℕ × Plan) := [
  ([19, 18, 17, 16, 15, 14, 13, 12, 11, 10, 8, 5],
    [(1, 1, 1833419030915), (1, 2, 651514204764), (1, 3, 19205396619), (1, 4, 8951853316)])]

theorem plan50_ok : plan50.all (fun a => verify a.1 a.2) = true := by decide +kernel

end LiebAll.Rank.Twelve
