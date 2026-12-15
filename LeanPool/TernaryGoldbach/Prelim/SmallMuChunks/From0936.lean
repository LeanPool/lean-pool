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

theorem w936 : walk 14443487018410 1871814 569036 568904 4911961678144683 4911877060969385 2000 =
  some (569653, 569500, 4912291128428030, 4912195299000437) := by
  decide +kernel

theorem c936 : Small.chkStep 14443487018410 1000000000000 1 (1871814 + 2000 + 1) = true := by
  decide +kernel

theorem w937 : walk 14444553790433 1873814 569653 569500 4912291128428030 4912195299000437 2000 =
  some (570275, 570096, 4912622897567988, 4912513193811175) := by
  decide +kernel

theorem c937 : Small.chkStep 14444553790433 1000000000000 1 (1873814 + 2000 + 1) = true := by
  decide +kernel

theorem w938 : walk 14445619425666 1875814 570275 570096 4912622897567988 4912513193811175 2000 =
  some (570856, 570729, 4912932465337210, 4912850467772725) := by
  decide +kernel

theorem c938 : Small.chkStep 14445619425666 1000000000000 1 (1875814 + 2000 + 1) = true := by
  decide +kernel

theorem w939 : walk 14446683926529 1877814 570856 570729 4912932465337210 4912850467772725 2000 =
  some (571460, 571345, 4913253943378014, 4913178336605461) := by
  decide +kernel

theorem c939 : Small.chkStep 14446683926529 1000000000000 1 (1877814 + 2000 + 1) = true := by
  decide +kernel

theorem w940 : walk 14447747295434 1879814 571460 571345 4913253943378014 4913178336605461 2000 =
  some (572065, 571959, 4913575613460666, 4913504789862098) := by
  decide +kernel

theorem c940 : Small.chkStep 14447747295434 1000000000000 1 (1879814 + 2000 + 1) = true := by
  decide +kernel

theorem w941 : walk 14448809534788 1881814 572065 571959 4913575613460666 4913504789862098 2000 =
  some (572670, 572569, 4913896938558141, 4913828773865717) := by
  decide +kernel

theorem c941 : Small.chkStep 14448809534788 1000000000000 1 (1881814 + 2000 + 1) = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SmallMu
