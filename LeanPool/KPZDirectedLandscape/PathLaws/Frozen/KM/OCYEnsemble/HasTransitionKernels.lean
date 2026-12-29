/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import Mathlib.Probability.Kernel.CondDistrib
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.KM.OCYEnsemble.PositiveTime
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.KM.OCYEnsemble.OCYTransform
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.KM.OCYEnsemble.BrownianInputLaw
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.KM.OCYEnsemble.TodaState
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.KM.OCYEnsemble.EnsemblePoint
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.KM.OCYEnsemble.PastRestriction
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.KM.OCYEnsemble.BrownianInputLawProbability

/-! # Has transition kernels -/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace PathLaws.Polymer.OCY

/-- The transition-kernel condition for the transformed Wiener ensemble. -/
def hasTransitionKernels (N : ℕ) (T : OCYTransform N)
    (W : ProbabilityMeasure C(ℝ≥0, ℝ))
    (K : ℝ≥0 → Kernel (TodaState N) (TodaState N)) : Prop :=
  ∀ (s : PositiveTime) (t : ℝ≥0),
    ∀ᵐ w ∂brownianInputLaw N W,
      condDistrib
        (fun v => ensemblePoint N (T.val v) ⟨s.val + t,
            add_pos_of_pos_of_nonneg s.property t.val_nonneg⟩)
        (fun v => pastRestriction N s (T.val v)) (brownianInputLaw N W)
        (pastRestriction N s (T.val w)) = K t (ensemblePoint N (T.val w) s)

end PathLaws.Polymer.OCY

end
