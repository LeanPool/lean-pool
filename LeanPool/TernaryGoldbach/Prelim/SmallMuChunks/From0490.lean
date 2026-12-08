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

theorem w490 : walk 13797158179377 979814 297879 297779 4715204533333485 4715118108172502 2000 =
  some (298485, 298386, 4715822397963249, 4715736968838587) := by
  decide +kernel

theorem c490 : Small.chkStep 13797158179377 1000000000000 1 (979814 + 2000 + 1) = true := by
  decide +kernel

theorem w491 : walk 13799193151058 981814 298485 298386 4715822397963249 4715736968838587 2000 =
  some (299126, 298962, 4716474606109483, 4716323038484299) := by
  decide +kernel

theorem c491 : Small.chkStep 13799193151058 1000000000000 1 (981814 + 2000 + 1) = true := by
  decide +kernel

theorem w492 : walk 13801223990037 983814 299126 298962 4716474606109483 4716323038484299 2000 =
  some (299743, 299562, 4717101130130425, 4716932279957735) := by
  decide +kernel

theorem c492 : Small.chkStep 13801223990037 1000000000000 1 (983814 + 2000 + 1) = true := by
  decide +kernel

theorem w493 : walk 13803250713067 985814 299743 299562 4717101130130425 4716932279957735 2000 =
  some (300344, 300172, 4717710159324952, 4717550432896917) := by
  decide +kernel

theorem c493 : Small.chkStep 13803250713067 1000000000000 1 (985814 + 2000 + 1) = true := by
  decide +kernel

theorem w494 : walk 13805273336797 987814 300344 300172 4717710159324952 4717550432896917 2000 =
  some (300978, 300758, 4718351335507295, 4718143059018971) := by
  decide +kernel

theorem c494 : Small.chkStep 13805273336797 1000000000000 1 (987814 + 2000 + 1) = true := by
  decide +kernel

theorem w495 : walk 13807291877777 989814 300978 300758 4718351335507295 4718143059018971 2000 =
  some (301615, 301340, 4718994234758327, 4718730458670623) := by
  decide +kernel

theorem c495 : Small.chkStep 13807291877777 1000000000000 1 (989814 + 2000 + 1) = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SmallMu
