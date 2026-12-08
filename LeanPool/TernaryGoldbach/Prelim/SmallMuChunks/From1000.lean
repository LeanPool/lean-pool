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

theorem w1000 : walk 14509564827815 1999814 607754 608011 4931968652790164 4932087303544472 2000 =
  some (608359, 608621, 4932271032202389, 4932392176620395) := by
  decide +kernel

theorem c1000 : Small.chkStep 14509564827815 1000000000000 1 (1999814 + 2000 + 1) = true := by
  decide +kernel

theorem w1001 : walk 14510563422376 2001814 608359 608621 4932271032202389 4932392176620395 2000 =
  some (608968, 609230, 4932575107191348, 4932696245619219) := by
  decide +kernel

theorem c1001 : Small.chkStep 14510563422376 1000000000000 1 (2001814 + 2000 + 1) = true := by
  decide +kernel

theorem w1002 : walk 14511561020741 2003814 608968 609230 4932575107191348 4932696245619219 2000 =
  some (609560, 609857, 4932870395153335, 4933008993543373) := by
  decide +kernel

theorem c1002 : Small.chkStep 14511561020741 1000000000000 1 (2003814 + 2000 + 1) = true := by
  decide +kernel

theorem w1003 : walk 14512557624895 2005814 609560 609857 4932870395153335 4933008993543373 2000 =
  some (610163, 610466, 4933170874282527, 4933312455913437) := by
  decide +kernel

theorem c1003 : Small.chkStep 14512557624895 1000000000000 1 (2005814 + 2000 + 1) = true := by
  decide +kernel

theorem w1004 : walk 14513553236818 2007814 610163 610466 4933170874282527 4933312455913437 2000 =
  some (610767, 611074, 4933471549350779, 4933615122048645) := by
  decide +kernel

theorem c1004 : Small.chkStep 14513553236818 1000000000000 1 (2007814 + 2000 + 1) = true := by
  decide +kernel

theorem w1005 : walk 14514547858484 2009814 610767 611074 4933471549350779 4933615122048645 2000 =
  some (611363, 611700, 4933767946207530, 4933926438918779) := by
  decide +kernel

theorem c1005 : Small.chkStep 14514547858484 1000000000000 1 (2009814 + 2000 + 1) = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SmallMu
