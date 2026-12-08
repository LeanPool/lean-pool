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

theorem w172 : walk 12753659229703 343814 104418 104613 4396581997329471 4397127969921859 2000 =
  some (105025, 105218, 4398342380158488, 4398882522990423) := by
  decide +kernel

theorem c172 : Small.chkStep 12753659229703 1000000000000 1 (343814 + 2000 + 1) = true := by
  decide +kernel

theorem w173 : walk 12759426008948 345814 105025 105218 4398342380158488 4398882522990423 2000 =
  some (105626, 105833, 4400075212786679, 4400655874636126) := by
  decide +kernel

theorem c173 : Small.chkStep 12759426008948 1000000000000 1 (345814 + 2000 + 1) = true := by
  decide +kernel

theorem w174 : walk 12765159723038 347814 105626 105833 4400075212786679 4400655874636126 2000 =
  some (106233, 106445, 4401815439378469, 4402410350874315) := by
  decide +kernel

theorem c174 : Small.chkStep 12765159723038 1000000000000 1 (347814 + 2000 + 1) = true := by
  decide +kernel

theorem w175 : walk 12770860748987 349814 106233 106445 4401815439378469 4402410350874315 2000 =
  some (106826, 107066, 4403505765032238, 4404180590692102) := by
  decide +kernel

theorem c175 : Small.chkStep 12770860748987 1000000000000 1 (349814 + 2000 + 1) = true := by
  decide +kernel

theorem w176 : walk 12776529457395 351814 106826 107066 4403505765032238 4404180590692102 2000 =
  some (107456, 107651, 4405291512764216, 4405838573344871) := by
  decide +kernel

theorem c176 : Small.chkStep 12776529457395 1000000000000 1 (351814 + 2000 + 1) = true := by
  decide +kernel

theorem w177 : walk 12782166212597 353814 107456 107651 4405291512764216 4405838573344871 2000 =
  some (108036, 108284, 4406926120202801, 4407622665752755) := by
  decide +kernel

theorem c177 : Small.chkStep 12782166212597 1000000000000 1 (353814 + 2000 + 1) = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SmallMu
