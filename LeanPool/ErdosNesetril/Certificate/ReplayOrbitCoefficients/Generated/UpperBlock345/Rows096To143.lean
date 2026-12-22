/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module
public import LeanPool.ErdosNesetril.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock345.OrbitCodes

/-! Check the packed orbit indices for rows 96 through 143 of block 345. -/

@[expose] public section

noncomputable section

namespace EN.Certificate.ReplayOrbitCoefficients.Generated.Block345

open ReplayFlagActions.Block345 VerifiedFlagAction

theorem orbitPart6 : ∀ i : Fin (indexSliceWidth 339 (6 : Fin ((339 + 15) / 16))),
    orbitRowOK (indexFromSlice (6 : Fin ((339 + 15) / 16)) i) := by
  unfold orbitRowOK
  decide +kernel

theorem orbitPart7 : ∀ i : Fin (indexSliceWidth 339 (7 : Fin ((339 + 15) / 16))),
    orbitRowOK (indexFromSlice (7 : Fin ((339 + 15) / 16)) i) := by
  unfold orbitRowOK
  decide +kernel

theorem orbitPart8 : ∀ i : Fin (indexSliceWidth 339 (8 : Fin ((339 + 15) / 16))),
    orbitRowOK (indexFromSlice (8 : Fin ((339 + 15) / 16)) i) := by
  unfold orbitRowOK
  decide +kernel

end EN.Certificate.ReplayOrbitCoefficients.Generated.Block345
end
