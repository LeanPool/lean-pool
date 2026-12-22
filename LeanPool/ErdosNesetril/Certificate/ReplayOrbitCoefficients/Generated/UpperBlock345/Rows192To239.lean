/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module
public import LeanPool.ErdosNesetril.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock345.OrbitCodes

/-! Check the packed orbit indices for rows 192 through 239 of block 345. -/

@[expose] public section

noncomputable section

namespace EN.Certificate.ReplayOrbitCoefficients.Generated.Block345

open ReplayFlagActions.Block345 VerifiedFlagAction

theorem orbitPart12 : ∀ i : Fin (indexSliceWidth 339 (12 : Fin ((339 + 15) / 16))),
    orbitRowOK (indexFromSlice (12 : Fin ((339 + 15) / 16)) i) := by
  unfold orbitRowOK
  decide +kernel

theorem orbitPart13 : ∀ i : Fin (indexSliceWidth 339 (13 : Fin ((339 + 15) / 16))),
    orbitRowOK (indexFromSlice (13 : Fin ((339 + 15) / 16)) i) := by
  unfold orbitRowOK
  decide +kernel

theorem orbitPart14 : ∀ i : Fin (indexSliceWidth 339 (14 : Fin ((339 + 15) / 16))),
    orbitRowOK (indexFromSlice (14 : Fin ((339 + 15) / 16)) i) := by
  unfold orbitRowOK
  decide +kernel

end EN.Certificate.ReplayOrbitCoefficients.Generated.Block345
end
