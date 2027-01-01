/-
Copyright (c) 2026 David H. Silver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David H. Silver
-/

module

public import LeanPool.LonelyRunnerTen.LRC89.Tight89.Checker

/-! # Tight-orbit certificates for 10 runners -/

@[expose] public section

namespace LonelyRunner.Tight89

theorem tight9_p211 :
    checkTight9Prime 211 [15, 193, 53, 97, 113, 23, 43, 79, 149, 117, 137, 67, 169] [[0, 0, 0, 0,
      0, 0, 0, 0, 0], [1, 0, 1, 0, 1, 0, 1, 0, 1]] [1, 53, 132, 148, 109, 481, 192, 337, 247,
      266, 201, 46, 308, 224, 27, 279, 301, 358, 258, 198, 259, 302, 334, 452, 173, 202, 88, 477,
      449, 159, 516, 372, 29, 468, 136, 81, 484, 59, 346, 241, 333, 42, 451, 194, 518, 172, 139,
      233, 272, 123, 82, 389, 166, 378, 56, 21, 396, 297, 231] [[0, 0, 0, 0, 0, 0, 0, 0, 0], [2,
      4, 1, 3, 0, 2, 4, 1, 3], [4, 3, 2, 1, 0, 4, 3, 2, 1], [1, 2, 3, 4, 0, 1, 2, 3, 4], [3, 1,
      4, 2, 0, 3, 1, 4, 2]] [211, 211, 0, 211, 211, 0, 0, 0, 0, 0] = true := by
  decide +kernel

end LonelyRunner.Tight89
