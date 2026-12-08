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

theorem w45 : walk 11427530962597 89814 27304 27299 3988864261463227 3988751632992760 2000 = some
  (27909, 27910, 3995526827445034, 3995479324469732) := by
  decide +kernel

theorem c45 : Small.chkStep 11427530962597 1000000000000 1 (89814 + 2000 + 1) = true := by
  decide +kernel

theorem w46 : walk 11449080037566 91814 27909 27910 3995526827445034 3995479324469732 2000 = some
  (28494, 28542, 4001828806365445, 4002290155216790) := by
  decide +kernel

theorem c46 : Small.chkStep 11449080037566 1000000000000 1 (91814 + 2000 + 1) = true := by
  decide +kernel

theorem w47 : walk 11470174528547 93814 28494 28542 4001828806365445 4002290155216790 2000 = some
  (29066, 29186, 4007861091596458, 4009083712843504) := by
  decide +kernel

theorem c47 : Small.chkStep 11470174528547 1000000000000 1 (93814 + 2000 + 1) = true := by
  decide +kernel

theorem w48 : walk 11490833219140 95814 29066 29186 4007861091596458 4009083712843504 2000 = some
  (29700, 29768, 4014408344346721, 4015096569615933) := by
  decide +kernel

theorem c48 : Small.chkStep 11490833219140 1000000000000 1 (95814 + 2000 + 1) = true := by
  decide +kernel

theorem w49 : walk 11511073752251 97814 29700 29768 4014408344346721 4015096569615933 2000 = some
  (30312, 30372, 4020601656353805, 4021208922171290) := by
  decide +kernel

theorem c49 : Small.chkStep 11511073752251 1000000000000 1 (97814 + 2000 + 1) = true := by
  decide +kernel

theorem w50 : walk 11530912720629 99814 30312 30372 4020601656353805 4021208922171290 2000 = some
  (30934, 30969, 4026773561415529, 4027128738354163) := by
  decide +kernel

theorem c50 : Small.chkStep 11530912720629 1000000000000 1 (99814 + 2000 + 1) = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SmallMu
