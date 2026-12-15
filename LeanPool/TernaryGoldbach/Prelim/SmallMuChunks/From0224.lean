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

theorem w224 : walk 13016591666867 447814 136133 136096 4477193180370576 4477106969073742 2000 =
  some (136744, 136702, 4478554612890882, 4478457114352446) := by
  decide +kernel

theorem c224 : Small.chkStep 13016591666867 1000000000000 1 (447814 + 2000 + 1) = true := by
  decide +kernel

theorem w225 : walk 13021028083757 449814 136744 136702 4478554612890882 4478457114352446 2000 =
  some (137340, 137322, 4479876730743217, 4479832357002710) := by
  decide +kernel

theorem c225 : Small.chkStep 13021028083757 1000000000000 1 (449814 + 2000 + 1) = true := by
  decide +kernel

theorem w226 : walk 13025444905752 451814 137340 137322 4479876730743217 4479832357002710 2000 =
  some (137958, 137921, 4481241501944320, 4481155227846483) := by
  decide +kernel

theorem c226 : Small.chkStep 13025444905752 1000000000000 1 (451814 + 2000 + 1) = true := by
  decide +kernel

theorem w227 : walk 13029842305184 453814 137958 137921 4481241501944320 4481155227846483 2000 =
  some (138571, 138523, 4482589304533699, 4482478857749378) := by
  decide +kernel

theorem c227 : Small.chkStep 13029842305184 1000000000000 1 (453814 + 2000 + 1) = true := by
  decide +kernel

theorem w228 : walk 13034220452125 455814 138571 138523 4482589304533699 4482478857749378 2000 =
  some (139198, 139115, 4483961844813787, 4483774797558514) := by
  decide +kernel

theorem c228 : Small.chkStep 13034220452125 1000000000000 1 (455814 + 2000 + 1) = true := by
  decide +kernel

theorem w229 : walk 13038579514420 457814 139198 139115 4483961844813787 4483774797558514 2000 =
  some (139841, 139686, 4485363331150332, 4485019251352658) := by
  decide +kernel

theorem c229 : Small.chkStep 13038579514420 1000000000000 1 (457814 + 2000 + 1) = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SmallMu
