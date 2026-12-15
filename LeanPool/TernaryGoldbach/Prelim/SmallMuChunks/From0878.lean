/-
Copyright (c) 2026 Charlie Reams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Charlie Reams
-/
-- Modified for the Lean Pool port of calr3/ternary-goldbach.
module

public import LeanPool.TernaryGoldbach.Prelim.SmallMuWalk

/-!
# Kernel replay of a segment of the Möbius-sum certificate
-/

@[expose] public section

namespace TernaryGoldbach.Prelim.SmallMu

theorem w878 : walk 14379582119290 1755814 533847 533565 4892551779113542 4892389986246529 2000 =
  some (534473, 534156, 4892908101996872, 4892726393426976) := by
  decide +kernel

theorem c878 : Small.chkStep 14379582119290 1000000000000 1 (1755814 + 2000 + 1) = true := by
  decide +kernel

theorem w879 : walk 14380719248673 1757814 534473 534156 4892908101996872 4892726393426976 2000 =
  some (535089, 534750, 4893258337207049, 4893064120567858) := by
  decide +kernel

theorem c879 : Small.chkStep 14380719248673 1000000000000 1 (1757814 + 2000 + 1) = true := by
  decide +kernel

theorem w880 : walk 14381855086461 1759814 535089 534750 4893258337207049 4893064120567858 2000 =
  some (535750, 535307, 4893633733804689, 4893380447750796) := by
  decide +kernel

theorem c880 : Small.chkStep 14381855086461 1000000000000 1 (1759814 + 2000 + 1) = true := by
  decide +kernel

theorem w881 : walk 14382989635585 1761814 535750 535307 4893633733804689 4893380447750796 2000 =
  some (536370, 535902, 4893985445461657, 4893717973115657) := by
  decide +kernel

theorem c881 : Small.chkStep 14382989635585 1000000000000 1 (1761814 + 2000 + 1) = true := by
  decide +kernel

theorem w882 : walk 14384122898966 1763814 536370 535902 4893985445461657 4893717973115657 2000 =
  some (536960, 536521, 4894319754058497, 4894068722267017) := by
  decide +kernel

theorem c882 : Small.chkStep 14384122898966 1000000000000 1 (1763814 + 2000 + 1) = true := by
  decide +kernel

theorem w883 : walk 14385254879515 1765814 536960 536521 4894319754058497 4894068722267017 2000 =
  some (537570, 537130, 4894665004433431, 4894413414884679) := by
  decide +kernel

theorem c883 : Small.chkStep 14385254879515 1000000000000 1 (1765814 + 2000 + 1) = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SmallMu
