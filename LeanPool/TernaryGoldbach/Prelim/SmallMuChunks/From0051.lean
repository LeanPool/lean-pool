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

theorem w51 : walk 11550365748589 101814 30934 30969 4026773561415529 4027128738354163 2000 = some
  (31565, 31550, 4032908284511167, 4032782624852872) := by
  decide +kernel

theorem c51 : Small.chkStep 11550365748589 1000000000000 1 (101814 + 2000 + 1) = true := by
  decide +kernel

theorem w52 : walk 11569447565940 103814 31565 31550 4032908284511167 4032782624852872 2000 = some
  (32152, 32180, 4038508271133474, 4038793824939485) := by
  decide +kernel

theorem c52 : Small.chkStep 11569447565940 1000000000000 1 (103814 + 2000 + 1) = true := by
  decide +kernel

theorem w53 : walk 11588172074991 105814 32152 32180 4038508271133474 4038793824939485 2000 = some
  (32779, 32774, 4044377667345307, 4044355683431424) := by
  decide +kernel

theorem c53 : Small.chkStep 11588172074991 1000000000000 1 (105814 + 2000 + 1) = true := by
  decide +kernel

theorem w54 : walk 11606552411396 107814 32779 32774 4044377667345307 4044355683431424 2000 = some
  (33385, 33380, 4049946863475126, 4049925013143505) := by
  decide +kernel

theorem c54 : Small.chkStep 11606552411396 1000000000000 1 (107814 + 2000 + 1) = true := by
  decide +kernel

theorem w55 : walk 11624600999509 109814 33385 33380 4049946863475126 4049925013143505 2000 = some
  (34007, 33975, 4055559114884232, 4055295505953805) := by
  decide +kernel

theorem c55 : Small.chkStep 11624600999509 1000000000000 1 (109814 + 2000 + 1) = true := by
  decide +kernel

theorem w56 : walk 11642329602831 111814 34007 33975 4055559114884232 4055295505953805 2000 = some
  (34632, 34562, 4061099218821447, 4060499004336996) := by
  decide +kernel

theorem c56 : Small.chkStep 11642329602831 1000000000000 1 (111814 + 2000 + 1) = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SmallMu
