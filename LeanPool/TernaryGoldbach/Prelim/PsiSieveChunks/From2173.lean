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

/-- Prime counts and logarithm checkpoints from `736417412` through `736835375`. -/
def gs2173 : List (ℕ × ℕ × ℕ) := [(22297, 20417337927, 20417337932), (21602, 0, 0), (21194, 0, 0),
  (21459, 0, 0), (21337, 0, 0), (21460, 0, 0), (21439, 0, 0), (21153, 0, 0), (21725, 0, 0), (21991,
  0, 0), (22092, 0, 0), (22440, 0, 0), (22522, 0, 0), (22174, 0, 0), (22664, 0, 0), (22502, 0, 0),
  (22685, 0, 0), (22480, 0, 0), (22747, 0, 0)]

theorem chunk2173 : resEqT (outerT3 2 1 1 10 736417412 736385435008374749 736387775125067449
  20417307634 20417307672 gs2173)
    736835375 736803893251957075 736806233981490133 20417875035 20417875076 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
