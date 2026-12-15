/-
Copyright (c) 2026 Charlie Reams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Charlie Reams
-/
-- Modified for the Lean Pool port of calr3/ternary-goldbach.
module

public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChecker

/-!
# Kernel replay of a segment of the prime-counting sieve
-/

@[expose] public section

namespace TernaryGoldbach.Prelim.SieveTab

/-- Prime counts and logarithm checkpoints from `889021104` through `889428247`. -/
def gs2544 : List (ℕ × ℕ × ℕ) := [(21451, 20605655658, 20605655663), (21595, 0, 0), (21328, 0, 0),
  (21410, 0, 0), (21204, 0, 0), (20854, 0, 0), (20853, 0, 0), (21081, 0, 0), (21369, 0, 0), (21533,
  0, 0), (21782, 0, 0), (21472, 0, 0), (21966, 0, 0), (21946, 0, 0), (21761, 0, 0), (21184, 0, 0),
  (21348, 0, 0), (21534, 0, 0), (21472, 0, 0)]

theorem chunk2544 : resEqT (outerT3 2 1 1 10 889021104 888982922475393387 888985474821639325
  20605631516 20605631549 gs2544)
    889428247 889389228586305853 889391781408129865 20606089380 20606089410 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
