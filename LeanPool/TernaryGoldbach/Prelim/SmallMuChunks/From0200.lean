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

theorem w200 : walk 12903747063644 399814 121539 121513 4442716979072830 4442666361850551 2000 =
  some (122142, 122122, 4444221410776530, 4444185788763357) := by
  decide +kernel

theorem c200 : Small.chkStep 12903747063644 1000000000000 1 (399814 + 2000 + 1) = true := by
  decide +kernel

theorem w201 : walk 12908712132263 401814 122142 122122 4444221410776530 4444185788763357 2000 =
  some (122767, 122715, 4445772934572292, 4445657989833055) := by
  decide +kernel

theorem c201 : Small.chkStep 12908712132263 1000000000000 1 (401814 + 2000 + 1) = true := by
  decide +kernel

theorem w202 : walk 12913652670720 403814 122767 122715 4445772934572292 4445657989833055 2000 =
  some (123375, 123319, 4447274847074859, 4447150033917198) := by
  decide +kernel

theorem c202 : Small.chkStep 12913652670720 1000000000000 1 (403814 + 2000 + 1) = true := by
  decide +kernel

theorem w203 : walk 12918568920209 405814 123375 123319 4447274847074859 4447150033917198 2000 =
  some (124001, 123912, 4448813702791881, 4448607638160129) := by
  decide +kernel

theorem c203 : Small.chkStep 12918568920209 1000000000000 1 (405814 + 2000 + 1) = true := by
  decide +kernel

theorem w204 : walk 12923461118384 407814 124001 123912 4448813702791881 4448607638160129 2000 =
  some (124608, 124522, 4450298476328853, 4450099768175077) := by
  decide +kernel

theorem c204 : Small.chkStep 12923461118384 1000000000000 1 (407814 + 2000 + 1) = true := by
  decide +kernel

theorem w205 : walk 12928329499428 409814 124608 124522 4450298476328853 4450099768175077 2000 =
  some (125228, 125123, 4451807781254358, 4451562601804803) := by
  decide +kernel

theorem c205 : Small.chkStep 12928329499428 1000000000000 1 (409814 + 2000 + 1) = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SmallMu
