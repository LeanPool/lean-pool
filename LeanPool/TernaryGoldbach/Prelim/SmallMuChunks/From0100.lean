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

theorem w100 : walk 12215106715863 199814 60734 60736 4231867421948263 4231847334741771 2000 = some
  (61341, 61340, 4234890249494593, 4234855048927839) := by
  decide +kernel

theorem c100 : Small.chkStep 12215106715863 1000000000000 1 (199814 + 2000 + 1) = true := by
  decide +kernel

theorem w101 : walk 12224967999335 201814 61341 61340 4234890249494593 4234855048927839 2000 = some
  (61973, 61931, 4238006300466354, 4237769171943142) := by
  decide +kernel

theorem c101 : Small.chkStep 12224967999335 1000000000000 1 (201814 + 2000 + 1) = true := by
  decide +kernel

theorem w102 : walk 12234732986726 203814 61973 61931 4238006300466354 4237769171943142 2000 = some
  (62576, 62546, 4240950735418929, 4240771633387163) := by
  decide +kernel

theorem c102 : Small.chkStep 12234732986726 1000000000000 1 (203814 + 2000 + 1) = true := by
  decide +kernel

theorem w103 : walk 12244403540538 205814 62576 62546 4240950735418929 4240771633387163 2000 = some
  (63144, 63189, 4243697136064816, 4243880673768044) := by
  decide +kernel

theorem c103 : Small.chkStep 12244403540538 1000000000000 1 (205814 + 2000 + 1) = true := by
  decide +kernel

theorem w104 : walk 12253981469755 207814 63144 63189 4243697136064816 4243880673768044 2000 = some
  (63744, 63806, 4246570328857039, 4246835648613810) := by
  decide +kernel

theorem c104 : Small.chkStep 12253981469755 1000000000000 1 (207814 + 2000 + 1) = true := by
  decide +kernel

theorem w105 : walk 12263468531874 209814 63744 63806 4246570328857039 4246835648613810 2000 = some
  (64354, 64417, 4249463730461527, 4249734030641742) := by
  decide +kernel

theorem c105 : Small.chkStep 12263468531874 1000000000000 1 (209814 + 2000 + 1) = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SmallMu
