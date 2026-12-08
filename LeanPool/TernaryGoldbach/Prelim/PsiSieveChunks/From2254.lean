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

/-- Prime counts and logarithm checkpoints from `769419117` through `769821689`. -/
def gs2254 : List (ℕ × ℕ × ℕ) := [(13218, 20461163571, 20461163576), (12666, 0, 0), (12830, 0, 0),
  (12850, 0, 0), (13341, 0, 0), (13157, 0, 0), (12891, 0, 0), (12912, 0, 0), (13013, 0, 0), (13444,
  0, 0), (13505, 0, 0), (13525, 0, 0), (13730, 0, 0), (13771, 0, 0), (13996, 0, 0), (14488, 0, 0),
  (14057, 0, 0), (14119, 0, 0), (14324, 0, 0), (13852, 0, 0), (13997, 0, 0), (14835, 0, 0), (14548,
  0, 0), (15265, 0, 0), (14774, 0, 0), (14938, 0, 0), (15203, 0, 0), (14631, 0, 0), (14692, 0, 0)]

theorem chunk2254 : resEqT (outerT3 2 1 1 10 769419117 769376858975490358 769379239745711958
  20461146372 20461146418 gs2254)
    769821689 769781319453048368 769783700581241495 20461669452 20461669492 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
