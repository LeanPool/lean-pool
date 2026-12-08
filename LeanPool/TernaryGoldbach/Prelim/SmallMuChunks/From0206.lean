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

theorem w206 : walk 12933174294121 411814 125228 125123 4451807781254358 4451562601804803 2000 =
  some (125855, 125706, 4453326667217778, 4452974823108129) := by
  decide +kernel

theorem c206 : Small.chkStep 12933174294121 1000000000000 1 (411814 + 2000 + 1) = true := by
  decide +kernel

theorem w207 : walk 12937995729902 413814 125855 125706 4453326667217778 4452974823108129 2000 =
  some (126467, 126314, 4454801999467852, 4454440575353397) := by
  decide +kernel

theorem c207 : Small.chkStep 12937995729902 1000000000000 1 (413814 + 2000 + 1) = true := by
  decide +kernel

theorem w208 : walk 12942794030941 415814 126467 126314 4454801999467852 4454440575353397 2000 =
  some (127074, 126924, 4456258333450596, 4455904006128238) := by
  decide +kernel

theorem c208 : Small.chkStep 12942794030941 1000000000000 1 (415814 + 2000 + 1) = true := by
  decide +kernel

theorem w209 : walk 12947569418191 417814 127074 126924 4456258333450596 4455904006128238 2000 =
  some (127662, 127542, 4457662400517292, 4457379484912007) := by
  decide +kernel

theorem c209 : Small.chkStep 12947569418191 1000000000000 1 (417814 + 2000 + 1) = true := by
  decide +kernel

theorem w210 : walk 12952322109458 419814 127662 127542 4457662400517292 4457379484912007 2000 =
  some (128288, 128134, 4459150053489636, 4458786211175466) := by
  decide +kernel

theorem c210 : Small.chkStep 12952322109458 1000000000000 1 (419814 + 2000 + 1) = true := by
  decide +kernel

theorem w211 : walk 12957052319457 421814 128288 128134 4459150053489636 4458786211175466 2000 =
  some (128890, 128747, 4460573960854791, 4460235887351593) := by
  decide +kernel

theorem c211 : Small.chkStep 12957052319457 1000000000000 1 (421814 + 2000 + 1) = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SmallMu
