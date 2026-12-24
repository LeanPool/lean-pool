/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.DL.FiniteLastPassage.LastPassage
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.AirySheetCoupledIncrements
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.RescaledBrownianMelon

/-! # Airy sheet coupling identity -/

@[expose] public section

namespace PathLaws.DL.Draft

/-- The exact finite Brownian last-passage readout of the sheet plus its coupling error. -/
def airySheetCouplingIdentity {n : ℕ} (B : RowProfiles n) (S o : C(ℝ × ℝ, ℝ)) : Prop :=
  let N : ℕ+ := ⟨n + 1, Nat.succ_pos n⟩
  ∀ (x y : ℝ) (hxy : airySheetPhysicalStart N x ≤ rescaledMelonTime N y),
    lastPassage B ⟨(airySheetPhysicalStart N x, rescaledMelonTime N y), hxy⟩ =
      2 * Real.sqrt (N : ℝ) + 2 * (y - x) * rescaledMelonScale N +
        (N : ℝ) ^ (-(1 / 6 : ℝ)) * (S + o) (x, y)

end PathLaws.DL.Draft

end
