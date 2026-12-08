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

/-- Prime counts and logarithm checkpoints from `893101995` through `893508652`. -/
def gs2554 : List (ℕ × ℕ × ℕ) := [(18941, 20610232554, 20610232559), (19622, 0, 0), (19745, 0, 0),
  (19518, 0, 0), (19189, 0, 0), (19622, 0, 0), (20034, 0, 0), (20590, 0, 0), (20632, 0, 0), (20714,
  0, 0), (20384, 0, 0), (20117, 0, 0), (20322, 0, 0), (20694, 0, 0), (20776, 0, 0), (21044, 0, 0),
  (21106, 0, 0), (21518, 0, 0), (20941, 0, 0), (21148, 0, 0)]

theorem chunk2554 : resEqT (outerT3 2 1 1 10 893101995 893061166974331308 893063723420435940
  20610211332 20610211367 gs2554)
    893508652 893469974796817637 893472531695200951 20610666558 20610666592 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
