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

theorem w424 : walk 13652773958487 847814 257625 257777 4671086182626049 4671257299340561 2000 =
  some (258250, 258371, 4671822494431846, 4671957111291160) := by
  decide +kernel

theorem c424 : Small.chkStep 13652773958487 1000000000000 1 (847814 + 2000 + 1) = true := by
  decide +kernel

theorem w425 : walk 13655124646852 849814 258250 258371 4671822494431846 4671957111291160 2000 =
  some (258838, 259002, 4672513579662386, 4672698776225717) := by
  decide +kernel

theorem c425 : Small.chkStep 13655124646852 1000000000000 1 (849814 + 2000 + 1) = true := by
  decide +kernel

theorem w426 : walk 13657469822437 851814 258838 259002 4672513579662386 4672698776225717 2000 =
  some (259459, 259598, 4673241737523539, 4673397657392529) := by
  decide +kernel

theorem c426 : Small.chkStep 13657469822437 1000000000000 1 (851814 + 2000 + 1) = true := by
  decide +kernel

theorem w427 : walk 13659809511040 853814 259459 259598 4673241737523539 4673397657392529 2000 =
  some (260078, 260200, 4673965891143011, 4674101883437016) := by
  decide +kernel

theorem c427 : Small.chkStep 13659809511040 1000000000000 1 (853814 + 2000 + 1) = true := by
  decide +kernel

theorem w428 : walk 13662143738275 855814 260078 260200 4673965891143011 4674101883437016 2000 =
  some (260683, 260808, 4674671993728252, 4674811485212773) := by
  decide +kernel

theorem c428 : Small.chkStep 13662143738275 1000000000000 1 (855814 + 2000 + 1) = true := by
  decide +kernel

theorem w429 : walk 13664472529579 857814 260683 260808 4674671993728252 4674811485212773 2000 =
  some (261301, 261403, 4675391590058475, 4675504298945256) := by
  decide +kernel

theorem c429 : Small.chkStep 13664472529579 1000000000000 1 (857814 + 2000 + 1) = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SmallMu
