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

/-- Prime counts and logarithm checkpoints from `336820076` through `337232565`. -/
def gs1194 : List (ℕ × ℕ × ℕ) := [(13392, 19635099203, 19635099208), (13412, 0, 0), (13136, 0, 0),
  (12744, 0, 0), (12980, 0, 0), (13078, 0, 0), (13136, 0, 0), (12332, 0, 0), (12685, 0, 0), (12253,
  0, 0), (11821, 0, 0), (11880, 0, 0), (12057, 0, 0), (12057, 0, 0), (11920, 0, 0), (11291, 0, 0),
  (11252, 0, 0), (11664, 0, 0), (11860, 0, 0), (11881, 0, 0), (11860, 0, 0), (11998, 0, 0), (12273,
  0, 0), (11979, 0, 0), (12469, 0, 0), (12961, 0, 0), (12136, 0, 0), (12390, 0, 0), (12902, 0, 0),
  (13432, 0, 0), (13569, 0, 0), (14021, 0, 0), (13668, 0, 0)]

theorem chunk1194 : resEqT (outerT3 2 1 1 10 336820076 336796763441535972 336798379161493481
  19635059405 19635059490 gs1194)
    337232565 337209308564677341 337210925066914126 19636283312 19636283395 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
