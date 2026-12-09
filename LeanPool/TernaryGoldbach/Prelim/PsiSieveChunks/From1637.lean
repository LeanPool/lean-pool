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

/-- Prime counts and logarithm checkpoints from `516591753` through `516999213`. -/
def gs1637 : List (ℕ × ℕ × ℕ) := [(10534, 20062783863, 20062783868), (11175, 0, 0), (11015, 0, 0),
  (10734, 0, 0), (10554, 0, 0), (10693, 0, 0), (10855, 0, 0), (11115, 0, 0), (11236, 0, 0), (10313,
  0, 0), (10493, 0, 0), (10554, 0, 0), (10433, 0, 0), (10514, 0, 0), (10633, 0, 0), (10414, 0, 0),
  (10032, 0, 0), (9751, 0, 0), (9711, 0, 0), (10272, 0, 0), (10715, 0, 0), (10232, 0, 0), (10474, 0,
  0), (10293, 0, 0), (9992, 0, 0), (9610, 0, 0), (10333, 0, 0), (10394, 0, 0), (9791, 0, 0), (9912,
  0, 0), (9831, 0, 0), (10072, 0, 0), (9972, 0, 0), (10534, 0, 0), (10694, 0, 0), (10614, 0, 0),
  (10935, 0, 0), (11076, 0, 0), (10955, 0, 0)]

theorem chunk1637 : resEqT (outerT3 2 1 1 10 516591753 516556829720865857 516558812445048999
  20062763445 20062763501 gs1637)
    516999213 516964472760551937 516966455896633061 20063551879 20063551941 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
