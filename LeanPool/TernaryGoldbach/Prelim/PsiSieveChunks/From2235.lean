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

/-- Prime counts and logarithm checkpoints from `761852632` through `762268324`. -/
def gs2235 : List (ℕ × ℕ × ℕ) := [(17507, 20451286675, 20451286680), (17445, 0, 0), (17241, 0, 0),
  (16730, 0, 0), (17078, 0, 0), (17159, 0, 0), (17487, 0, 0), (17813, 0, 0), (18039, 0, 0), (17834,
  0, 0), (18489, 0, 0), (17937, 0, 0), (17752, 0, 0), (18776, 0, 0), (18611, 0, 0), (18162, 0, 0),
  (18202, 0, 0), (18408, 0, 0), (18652, 0, 0), (19164, 0, 0), (19307, 0, 0), (18980, 0, 0), (18919,
  0, 0)]

theorem chunk2235 : resEqT (outerT3 2 1 1 10 761852632 761814935919197551 761817310144856147
  20451263679 20451263716 gs2235)
    762268324 762232167476150620 762234542186752922 20451809162 20451809201 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
