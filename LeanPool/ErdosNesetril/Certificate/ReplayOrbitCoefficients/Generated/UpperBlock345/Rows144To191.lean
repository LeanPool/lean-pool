/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module
public import LeanPool.ErdosNesetril.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock345.OrbitCodes

/-! Check the packed orbit indices for rows 144 through 191 of block 345. -/

@[expose] public section

noncomputable section

namespace EN.Certificate.ReplayOrbitCoefficients.Generated.Block345

open ReplayFlagActions.Block345 VerifiedFlagAction

theorem orbitPart9 : ∀ i : Fin (indexSliceWidth 339 (9 : Fin ((339 + 15) / 16))),
    orbitRowOK (indexFromSlice (9 : Fin ((339 + 15) / 16)) i) := by
  unfold orbitRowOK
  decide +kernel

theorem orbitPart10 : ∀ i : Fin (indexSliceWidth 339 (10 : Fin ((339 + 15) / 16))),
    orbitRowOK (indexFromSlice (10 : Fin ((339 + 15) / 16)) i) := by
  unfold orbitRowOK
  decide +kernel

theorem orbitPart11 : ∀ i : Fin (indexSliceWidth 339 (11 : Fin ((339 + 15) / 16))),
    orbitRowOK (indexFromSlice (11 : Fin ((339 + 15) / 16)) i) := by
  unfold orbitRowOK
  decide +kernel

end EN.Certificate.ReplayOrbitCoefficients.Generated.Block345
end
