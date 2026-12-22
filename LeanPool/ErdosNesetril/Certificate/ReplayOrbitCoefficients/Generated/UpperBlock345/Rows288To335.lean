/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module
public import LeanPool.ErdosNesetril.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock345.OrbitCodes

/-! Check the packed orbit indices for rows 288 through 335 of block 345. -/

@[expose] public section

noncomputable section

namespace EN.Certificate.ReplayOrbitCoefficients.Generated.Block345

open ReplayFlagActions.Block345 VerifiedFlagAction

theorem orbitPart18 : ∀ i : Fin (indexSliceWidth 339 (18 : Fin ((339 + 15) / 16))),
    orbitRowOK (indexFromSlice (18 : Fin ((339 + 15) / 16)) i) := by
  unfold orbitRowOK
  decide +kernel

theorem orbitPart19 : ∀ i : Fin (indexSliceWidth 339 (19 : Fin ((339 + 15) / 16))),
    orbitRowOK (indexFromSlice (19 : Fin ((339 + 15) / 16)) i) := by
  unfold orbitRowOK
  decide +kernel

theorem orbitPart20 : ∀ i : Fin (indexSliceWidth 339 (20 : Fin ((339 + 15) / 16))),
    orbitRowOK (indexFromSlice (20 : Fin ((339 + 15) / 16)) i) := by
  unfold orbitRowOK
  decide +kernel

end EN.Certificate.ReplayOrbitCoefficients.Generated.Block345
end
