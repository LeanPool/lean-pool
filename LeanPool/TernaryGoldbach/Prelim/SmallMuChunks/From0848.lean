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

theorem w848 : walk 14344852689030 1695814 515559 515372 4881954250531875 4881846894331072 2000 =
  some (516156, 515992, 4882306090469208, 4882212281241866) := by
  decide +kernel

theorem c848 : Small.chkStep 14344852689030 1000000000000 1 (1695814 + 2000 + 1) = true := by
  decide +kernel

theorem w849 : walk 14346029980395 1697814 516156 515992 4882306090469208 4882212281241866 2000 =
  some (516738, 516629, 4882648683850000, 4882587247428270) := by
  decide +kernel

theorem c849 : Small.chkStep 14346029980395 1000000000000 1 (1697814 + 2000 + 1) = true := by
  decide +kernel

theorem w850 : walk 14347205887375 1699814 516738 516629 4882648683850000 4882587247428270 2000 =
  some (517315, 517267, 4882987939498150, 4882962354830812) := by
  decide +kernel

theorem c850 : Small.chkStep 14347205887375 1000000000000 1 (1699814 + 2000 + 1) = true := by
  decide +kernel

theorem w851 : walk 14348380413222 1701814 517315 517267 4882987939498150 4882962354830812 2000 =
  some (517944, 517852, 4883357323249805, 4883305908001004) := by
  decide +kernel

theorem c851 : Small.chkStep 14348380413222 1000000000000 1 (1701814 + 2000 + 1) = true := by
  decide +kernel

theorem w852 : walk 14349553561176 1703814 517944 517852 4883357323249805 4883305908001004 2000 =
  some (518555, 518458, 4883715721162574, 4883661369747392) := by
  decide +kernel

theorem c852 : Small.chkStep 14349553561176 1000000000000 1 (1703814 + 2000 + 1) = true := by
  decide +kernel

theorem w853 : walk 14350725334467 1705814 518555 518458 4883715721162574 4883661369747392 2000 =
  some (519142, 519086, 4884059632771050, 4884029310284702) := by
  decide +kernel

theorem c853 : Small.chkStep 14350725334467 1000000000000 1 (1705814 + 2000 + 1) = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SmallMu
