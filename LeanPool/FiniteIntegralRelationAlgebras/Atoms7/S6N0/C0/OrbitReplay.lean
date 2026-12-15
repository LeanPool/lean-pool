/-
Copyright (c) 2026 Chris Henson and Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson, Lean Pool contributors
-/

module

public import LeanPool.FiniteIntegralRelationAlgebras.Atoms7.S6N0.C0.Columns
public import LeanPool.FiniteIntegralRelationAlgebras.Cert.SegmentReplay

/-! Kernel replay for the certified orbit columns of this group action. -/

@[expose] public section

namespace RACert.S6N0.C0

open RACert

namespace OrbitReplay

/-- Replay checks for these certified columns keep only the permutations still tied with
the proposed minimum. -/
noncomputable scoped instance (priority := high) decidableOrbitSegment (lo hi : ℕ)
    (segment : List (ℕ × ℕ)) :
    Decidable (checkSegUsingColumns 30 720 lo hi orbitColumns segment = true) :=
  SegmentReplay.decideUsingReplay grpOK orbitGroupSize orbitColumnsChecked

end OrbitReplay

end RACert.S6N0.C0
