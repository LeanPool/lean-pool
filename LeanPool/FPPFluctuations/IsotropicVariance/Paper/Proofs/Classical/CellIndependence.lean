/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.IsotropicVariance.Paper.Proofs.Classical.GridBoundary
public import LeanPool.FPPFluctuations.IsotropicVariance.Infra.Noise.Resampling

/-! # A grid cell is independent of all its complementary noise information -/

@[expose] public section
open MeasureTheory ProbabilityTheory Set
namespace IsotropicVariance.Paper.Proofs.Classical
open IsotropicVariance.Paper

end IsotropicVariance.Paper.Proofs.Classical
