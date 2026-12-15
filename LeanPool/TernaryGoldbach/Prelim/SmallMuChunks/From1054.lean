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

theorem w1054 : walk 14562110824704 2107814 640488 640923 4947910717928276 4948115569349381 2000 =
  some (641087, 641541, 4948194760279578, 4948408628539367) := by
  decide +kernel

theorem c1054 : Small.chkStep 14562110824704 1000000000000 1 (2107814 + 2000 + 1) = true := by
  decide +kernel

theorem w1055 : walk 14563058326096 2109814 641087 641541 4948194760279578 4948408628539367 2000 =
  some (641677, 642163, 4948474268853222, 4948703305764236) := by
  decide +kernel

theorem c1055 : Small.chkStep 14563058326096 1000000000000 1 (2109814 + 2000 + 1) = true := by
  decide +kernel

theorem w1056 : walk 14564004930578 2111814 641677 642163 4948474268853222 4948703305764236 2000 =
  some (642316, 642739, 4948776709200711, 4948975928410755) := by
  decide +kernel

theorem c1056 : Small.chkStep 14564004930578 1000000000000 1 (2111814 + 2000 + 1) = true := by
  decide +kernel

theorem w1057 : walk 14564950639848 2113814 642316 642739 4948776709200711 4948975928410755 2000 =
  some (642937, 643332, 4949070350848289, 4949256332818257) := by
  decide +kernel

theorem c1057 : Small.chkStep 14564950639848 1000000000000 1 (2113814 + 2000 + 1) = true := by
  decide +kernel

theorem w1058 : walk 14565895455596 2115814 642937 643332 4949070350848289 4949256332818257 2000 =
  some (643531, 643952, 4949350961422720, 4949549225392189) := by
  decide +kernel

theorem c1058 : Small.chkStep 14565895455596 1000000000000 1 (2115814 + 2000 + 1) = true := by
  decide +kernel

theorem w1059 : walk 14566839379511 2117814 643531 643952 4949350961422720 4949549225392189 2000 =
  some (644145, 644551, 4949640747966864, 4949831928829723) := by
  decide +kernel

theorem c1059 : Small.chkStep 14566839379511 1000000000000 1 (2117814 + 2000 + 1) = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SmallMu
