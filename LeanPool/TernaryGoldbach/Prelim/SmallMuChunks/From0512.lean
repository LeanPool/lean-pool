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

theorem w512 : walk 13840997977445 1023814 311232 311185 4728537650527585 4728499592233951 2000 =
  some (311851, 311783, 4729141664597000, 4729083107491157) := by
  decide +kernel

theorem c512 : Small.chkStep 13840997977445 1000000000000 1 (1023814 + 2000 + 1) = true := by
  decide +kernel

theorem w513 : walk 13842945748598 1025814 311851 311783 4729141664597000 4729083107491157 2000 =
  some (312476, 312373, 4729750334005386, 4729657708944565) := by
  decide +kernel

theorem c513 : Small.chkStep 13842945748598 1000000000000 1 (1025814 + 2000 + 1) = true := by
  decide +kernel

theorem w514 : walk 13844889733311 1027814 312476 312373 4729750334005386 4729657708944565 2000 =
  some (313067, 312993, 4730324776436552, 4730260346460169) := by
  decide +kernel

theorem c514 : Small.chkStep 13844889733311 1000000000000 1 (1027814 + 2000 + 1) = true := by
  decide +kernel

theorem w515 : walk 13846829946279 1029814 313067 312993 4730324776436552 4730260346460169 2000 =
  some (313677, 313599, 4730916520865610, 4730848250889177) := by
  decide +kernel

theorem c515 : Small.chkStep 13846829946279 1000000000000 1 (1029814 + 2000 + 1) = true := by
  decide +kernel

theorem w516 : walk 13848766402110 1031814 313677 313599 4730916520865610 4730848250889177 2000 =
  some (314313, 314178, 4731532325044675, 4731408843475708) := by
  decide +kernel

theorem c516 : Small.chkStep 13848766402110 1000000000000 1 (1031814 + 2000 + 1) = true := by
  decide +kernel

theorem w517 : walk 13850699115325 1033814 314313 314178 4731532325044675 4731408843475708 2000 =
  some (314942, 314765, 4732140163098892, 4731976092238183) := by
  decide +kernel

theorem c517 : Small.chkStep 13850699115325 1000000000000 1 (1033814 + 2000 + 1) = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SmallMu
