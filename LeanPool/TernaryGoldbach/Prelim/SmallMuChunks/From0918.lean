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

theorem w918 : walk 14424087924768 1835814 558146 557905 4906086705283575 4905944101090541 2000 =
  some (558799, 558469, 4906442212328541, 4906251154412949) := by
  decide +kernel

theorem c918 : Small.chkStep 14424087924768 1000000000000 1 (1835814 + 2000 + 1) = true := by
  decide +kernel

theorem w919 : walk 14425175581872 1837814 558799 558469 4906442212328541 4906251154412949 2000 =
  some (559407, 559077, 4906772860720463, 4906581802130050) := by
  decide +kernel

theorem c919 : Small.chkStep 14425175581872 1000000000000 1 (1837814 + 2000 + 1) = true := by
  decide +kernel

theorem w920 : walk 14426262057263 1839814 559407 559077 4906772860720463 4906581802130050 2000 =
  some (560024, 559673, 4907108037093439, 4906905573373593) := by
  decide +kernel

theorem c920 : Small.chkStep 14426262057263 1000000000000 1 (1839814 + 2000 + 1) = true := by
  decide +kernel

theorem w921 : walk 14427347353506 1841814 560024 559673 4907108037093439 4906905573373593 2000 =
  some (560624, 560290, 4907433627975669, 4907240385595036) := by
  decide +kernel

theorem c921 : Small.chkStep 14427347353506 1000000000000 1 (1841814 + 2000 + 1) = true := by
  decide +kernel

theorem w922 : walk 14428431473158 1843814 560624 560290 4907433627975669 4907240385595036 2000 =
  some (561237, 560892, 4907765914520766, 4907566701504433) := by
  decide +kernel

theorem c922 : Small.chkStep 14428431473158 1000000000000 1 (1843814 + 2000 + 1) = true := by
  decide +kernel

theorem w923 : walk 14429514418767 1845814 561237 560892 4907765914520766 4907566701504433 2000 =
  some (561838, 561508, 4908091337980570, 4907900249904030) := by
  decide +kernel

theorem c923 : Small.chkStep 14429514418767 1000000000000 1 (1845814 + 2000 + 1) = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SmallMu
