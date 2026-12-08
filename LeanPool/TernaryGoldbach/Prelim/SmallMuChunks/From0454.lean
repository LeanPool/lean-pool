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

theorem w454 : walk 13720996561904 907814 275836 276048 4691841383574780 4692078583432205 2000 =
  some (276414, 276687, 4692477394660201, 4692781674278736) := by
  decide +kernel

theorem c454 : Small.chkStep 13720996561904 1000000000000 1 (907814 + 2000 + 1) = true := by
  decide +kernel

theorem w455 : walk 13723192398385 909814 276414 276687 4692477394660201 4692781674278736 2000 =
  some (277040, 277277, 4693164703547445, 4693429433486701) := by
  decide +kernel

theorem c455 : Small.chkStep 13723192398385 1000000000000 1 (909814 + 2000 + 1) = true := by
  decide +kernel

theorem w456 : walk 13725383423731 911814 277040 277277 4693164703547445 4693429433486701 2000 =
  some (277673, 277859, 4693858159074210, 4694067021831154) := by
  decide +kernel

theorem c456 : Small.chkStep 13725383423731 1000000000000 1 (911814 + 2000 + 1) = true := by
  decide +kernel

theorem w457 : walk 13727569658978 913814 277673 277859 4693858159074210 4694067021831154 2000 =
  some (278270, 278480, 4694510756286449, 4694745843973344) := by
  decide +kernel

theorem c457 : Small.chkStep 13727569658978 1000000000000 1 (913814 + 2000 + 1) = true := by
  decide +kernel

theorem w458 : walk 13729751125025 915814 278270 278480 4694510756286449 4694745843973344 2000 =
  some (278887, 279082, 4695183734166101, 4695402466449085) := by
  decide +kernel

theorem c458 : Small.chkStep 13729751125025 1000000000000 1 (915814 + 2000 + 1) = true := by
  decide +kernel

theorem w459 : walk 13731927842634 917814 278887 279082 4695183734166101 4695402466449085 2000 =
  some (279485, 279701, 4695834574563296, 4696076159401006) := by
  decide +kernel

theorem c459 : Small.chkStep 13731927842634 1000000000000 1 (917814 + 2000 + 1) = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SmallMu
