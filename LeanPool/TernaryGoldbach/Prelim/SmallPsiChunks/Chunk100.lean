/-
Copyright (c) 2026 Charlie Reams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Charlie Reams
-/
-- Modified for the Lean Pool port of calr3/ternary-goldbach.
module

public import LeanPool.TernaryGoldbach.Prelim.SmallPsiChecker

/-! Certified checkpoint 100 in the small-prime table. -/

@[expose] public section

namespace TernaryGoldbach.Prelim.SmallTab

/-- Window lengths and logarithm checkpoints from \`820000\` through \`830000\`. -/
def gs100 : List (ℕ × ℕ × ℕ) := [(135, 13617224237, 13617224242), (135, 0, 0), (135, 0, 0), (135, 0,
  0), (135, 0, 0), (135, 0, 0), (135, 0, 0), (135, 0, 0), (135, 0, 0), (135, 0, 0), (135, 0, 0),
  (135, 0, 0), (135, 0, 0), (135, 0, 0), (135, 0, 0), (135, 0, 0), (136, 0, 0), (136, 0, 0), (136,
  0, 0), (136, 0, 0), (136, 0, 0), (136, 0, 0), (136, 0, 0), (136, 0, 0), (136, 0, 0), (136, 0, 0),
  (136, 0, 0), (136, 0, 0), (136, 0, 0), (136, 0, 0), (136, 0, 0), (136, 0, 0), (136, 0, 0), (136,
  0, 0), (136, 0, 0), (136, 0, 0), (136, 0, 0), (136, 0, 0), (136, 0, 0), (136, 0, 0), (136, 0, 0),
  (136, 0, 0), (136, 0, 0), (136, 0, 0), (136, 0, 0), (136, 0, 0), (136, 0, 0), (136, 0, 0), (136,
  0, 0), (136, 0, 0), (136, 0, 0), (136, 0, 0), (136, 0, 0), (136, 0, 0), (136, 0, 0), (136, 0, 0),
  (136, 0, 0), (136, 0, 0), (136, 0, 0), (136, 0, 0), (136, 0, 0), (136, 0, 0), (136, 0, 0), (136,
  0, 0), (136, 0, 0), (136, 0, 0), (136, 0, 0), (136, 0, 0), (136, 0, 0), (136, 0, 0), (136, 0, 0),
  (136, 0, 0), (136, 0, 0), (88, 0, 0)]

theorem chunk100 : resEq (outer 1 1 23662 10000 820000 819000419028304 819023173009242 996452154447
  996452155542 13617058579 13617060660 gs100) 830000 829149509194242 829172386273000 1012022749937
  1012022751047 13629179954 13629181994 = true := by
  decide +kernel

theorem sum100 : 820000 + (gs100.map (fun g => g.1)).sum ≤ 1000000 := by decide +kernel

end TernaryGoldbach.Prelim.SmallTab
