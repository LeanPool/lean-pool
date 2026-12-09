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

theorem w366 : walk 13506012232993 731814 222464 222431 4626484552337696 4626427549053703 2000 =
  some (223086, 223027, 4627333331845646, 4627240850171693) := by
  decide +kernel

theorem c366 : Small.chkStep 13506012232993 1000000000000 1 (731814 + 2000 + 1) = true := by
  decide +kernel

theorem w367 : walk 13508734008181 733814 223086 223027 4627333331845646 4627240850171693 2000 =
  some (223689, 223639, 4628153958207897, 4628073699721576) := by
  decide +kernel

theorem c367 : Small.chkStep 13508734008181 1000000000000 1 (733814 + 2000 + 1) = true := by
  decide +kernel

theorem w368 : walk 13511448395413 735814 223689 223639 4628153958207897 4628073699721576 2000 =
  some (224304, 224236, 4628988645713721, 4628883921813506) := by
  decide +kernel

theorem c368 : Small.chkStep 13511448395413 1000000000000 1 (735814 + 2000 + 1) = true := by
  decide +kernel

theorem w369 : walk 13514155434687 737814 224304 224236 4628988645713721 4628883921813506 2000 =
  some (224887, 224867, 4629777751417749, 4629737982492584) := by
  decide +kernel

theorem c369 : Small.chkStep 13514155434687 1000000000000 1 (737814 + 2000 + 1) = true := by
  decide +kernel

theorem w370 : walk 13516855165679 739814 224887 224867 4629777751417749 4629737982492584 2000 =
  some (225493, 225475, 4630595802416816, 4630558666458758) := by
  decide +kernel

theorem c370 : Small.chkStep 13516855165679 1000000000000 1 (739814 + 2000 + 1) = true := by
  decide +kernel

theorem w371 : walk 13519547627743 741814 225493 225475 4630595802416816 4630558666458758 2000 =
  some (226100, 226083, 4631412959699877, 4631377178263520) := by
  decide +kernel

theorem c371 : Small.chkStep 13519547627743 1000000000000 1 (741814 + 2000 + 1) = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SmallMu
