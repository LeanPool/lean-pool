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

/-- Prime counts and logarithm checkpoints from `769006673` through `769419117`. -/
def gs2253 : List (ℕ × ℕ × ℕ) := [(12440, 20460626379, 20460626384), (12216, 0, 0), (12952, 0, 0),
  (12972, 0, 0), (13157, 0, 0), (13586, 0, 0), (13832, 0, 0), (13443, 0, 0), (13689, 0, 0), (13607,
  0, 0), (13341, 0, 0), (13218, 0, 0), (12932, 0, 0), (13034, 0, 0), (13054, 0, 0), (13157, 0, 0),
  (13239, 0, 0), (13770, 0, 0), (13444, 0, 0), (13259, 0, 0), (13218, 0, 0), (13239, 0, 0), (13075,
  0, 0), (13279, 0, 0), (13710, 0, 0), (13464, 0, 0), (13750, 0, 0), (14057, 0, 0), (13525, 0, 0),
  (13567, 0, 0), (13218, 0, 0)]

theorem chunk2253 : resEqT (outerT3 2 1 1 10 769006673 768963651725779749 768966032146006058
  20460610183 20460610223 gs2253)
    769419117 769376858975490358 769379239745711958 20461146372 20461146418 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
