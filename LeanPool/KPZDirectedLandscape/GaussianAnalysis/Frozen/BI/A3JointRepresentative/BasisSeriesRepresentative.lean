/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.GaussianAnalysis.Frozen.BI.A3JointRepresentative.BasisPartialSum

/-! # Basis series representative -/

@[expose] public section

open Filter
open scoped Topology

namespace GaussianAnalysis

/-- The representative of the Gaussian basis series obtained from its pointwise limit. -/
noncomputable def basisSeriesRepresentative {H Ω ι : Type*} [NormedAddCommGroup H]
  [InnerProductSpace ℝ H] [Encodable ι]
    (b : HilbertBasis ι ℝ H) (W : H → Ω → ℝ)
    (h : H) (ω : Ω) : ℝ := by
  classical
  exact
    if hc : ∃ l : ℝ,
        Tendsto (fun n => basisPartialSum b W n h ω) atTop (𝓝 l)
    then Classical.choose hc
    else 0

end GaussianAnalysis

end
