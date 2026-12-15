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

theorem w460 : walk 13734099832434 919814 279485 279701 4695834574563296 4696076159401006 2000 =
  some (280084, 280321, 4696485084014758, 4696749478329274) := by
  decide +kernel

theorem c460 : Small.chkStep 13734099832434 1000000000000 1 (919814 + 2000 + 1) = true := by
  decide +kernel

theorem w461 : walk 13736267114916 921814 280084 280321 4696485084014758 4696749478329274 2000 =
  some (280670, 280949, 4697120099582199, 4697430002509214) := by
  decide +kernel

theorem c461 : Small.chkStep 13736267114916 1000000000000 1 (921814 + 2000 + 1) = true := by
  decide +kernel

theorem w462 : walk 13738429710440 923814 280670 280949 4697120099582199 4697430002509214 2000 =
  some (281255, 281583, 4697752645524868, 4698115557318374) := by
  decide +kernel

theorem c462 : Small.chkStep 13738429710440 1000000000000 1 (923814 + 2000 + 1) = true := by
  decide +kernel

theorem w463 : walk 13740587639236 925814 281255 281583 4697752645524868 4698115557318374 2000 =
  some (281873, 282177, 4698419418037337, 4698756490363174) := by
  decide +kernel

theorem c463 : Small.chkStep 13740587639236 1000000000000 1 (925814 + 2000 + 1) = true := by
  decide +kernel

theorem w464 : walk 13742740921401 927814 281873 282177 4698419418037337 4698756490363174 2000 =
  some (282503, 282765, 4699097716575680, 4699389541103074) := by
  decide +kernel

theorem c464 : Small.chkStep 13742740921401 1000000000000 1 (927814 + 2000 + 1) = true := by
  decide +kernel

theorem w465 : walk 13744889576902 929814 282503 282765 4699097716575680 4699389541103074 2000 =
  some (283126, 283358, 4699767031220869, 4700026602864122) := by
  decide +kernel

theorem c465 : Small.chkStep 13744889576902 1000000000000 1 (929814 + 2000 + 1) = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SmallMu
