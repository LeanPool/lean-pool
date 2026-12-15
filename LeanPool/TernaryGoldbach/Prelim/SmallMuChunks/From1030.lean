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

theorem w1030 : walk 14539097221635 2059814 625989 626245 4940952475823595 4941071500905698 2000 =
  some (626606, 626841, 4941251872058102, 4941360708095865) := by
  decide +kernel

theorem c1030 : Small.chkStep 14539097221635 1000000000000 1 (2059814 + 2000 + 1) = true := by
  decide +kernel

theorem w1031 : walk 14540066770604 2061814 626606 626841 4941251872058102 4941360708095865 2000 =
  some (627194, 627470, 4941536919224410, 4941665631455928) := by
  decide +kernel

theorem c1031 : Small.chkStep 14540066770604 1000000000000 1 (2061814 + 2000 + 1) = true := by
  decide +kernel

theorem w1032 : walk 14541035380458 2063814 627194 627470 4941536919224410 4941665631455928 2000 =
  some (627778, 628100, 4941819752042737, 4941970744786929) := by
  decide +kernel

theorem c1032 : Small.chkStep 14541035380458 1000000000000 1 (2063814 + 2000 + 1) = true := by
  decide +kernel

theorem w1033 : walk 14542003053015 2065814 627778 628100 4941819752042737 4941970744786929 2000 =
  some (628392, 628705, 4942116826999445, 4942263467213215) := by
  decide +kernel

theorem c1033 : Small.chkStep 14542003053015 1000000000000 1 (2065814 + 2000 + 1) = true := by
  decide +kernel

theorem w1034 : walk 14542969790087 2067814 628392 628705 4942116826999445 4942263467213215 2000 =
  some (628994, 629320, 4942407813771225, 4942560739920193) := by
  decide +kernel

theorem c1034 : Small.chkStep 14542969790087 1000000000000 1 (2067814 + 2000 + 1) = true := by
  decide +kernel

theorem w1035 : walk 14543935593481 2069814 628994 629320 4942407813771225 4942560739920193 2000 =
  some (629582, 629947, 4942691760889532, 4942863517783713) := by
  decide +kernel

theorem c1035 : Small.chkStep 14543935593481 1000000000000 1 (2069814 + 2000 + 1) = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SmallMu
