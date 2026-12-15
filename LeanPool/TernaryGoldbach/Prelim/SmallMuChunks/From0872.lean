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

theorem w872 : walk 14372732054116 1743814 530222 529901 4890480120030586 4890296036803914 2000 =
  some (530852, 530490, 4890841195116174, 4890633601265607) := by
  decide +kernel

theorem c872 : Small.chkStep 14372732054116 1000000000000 1 (1743814 + 2000 + 1) = true := by
  decide +kernel

theorem w873 : walk 14373876995176 1745814 530852 530490 4890841195116174 4890633601265607 2000 =
  some (531420, 531137, 4891166358649087, 4891003988128970) := by
  decide +kernel

theorem c873 : Small.chkStep 14373876995176 1000000000000 1 (1745814 + 2000 + 1) = true := by
  decide +kernel

theorem w874 : walk 14375020626845 1747814 531420 531137 4891166358649087 4891003988128970 2000 =
  some (532032, 531743, 4891516307737180, 4891350511785057) := by
  decide +kernel

theorem c874 : Small.chkStep 14375020626845 1000000000000 1 (1747814 + 2000 + 1) = true := by
  decide +kernel

theorem w875 : walk 14376162952115 1749814 532032 531743 4891516307737180 4891350511785057 2000 =
  some (532645, 532338, 4891866424725536, 4891690358732931) := by
  decide +kernel

theorem c875 : Small.chkStep 14376162952115 1000000000000 1 (1749814 + 2000 + 1) = true := by
  decide +kernel

theorem w876 : walk 14377303973967 1751814 532645 532338 4891866424725536 4891690358732931 2000 =
  some (533238, 532960, 4892204735812613, 4892045218876857) := by
  decide +kernel

theorem c876 : Small.chkStep 14377303973967 1000000000000 1 (1751814 + 2000 + 1) = true := by
  decide +kernel

theorem w877 : walk 14378443695372 1753814 533238 532960 4892204735812613 4892045218876857 2000 =
  some (533847, 533565, 4892551779113542, 4892389986246529) := by
  decide +kernel

theorem c877 : Small.chkStep 14378443695372 1000000000000 1 (1753814 + 2000 + 1) = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SmallMu
