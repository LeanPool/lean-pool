/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.Brownian.Glue.Law
public import LeanPool.KPZDirectedLandscape.Frozen.Defs.GridGaussian
public import LeanPool.KPZDirectedLandscape.Frozen.Defs.GridBrownian
import LeanPool.KPZDirectedLandscape.Brownian.Fdd.Symmetry
import LeanPool.KPZDirectedLandscape.Brownian.Fdd.GridLaw
import LeanPool.KPZDirectedLandscape.KPZFixedPoint.Recenter.AnchorGrid

/-!
# The reflected Brownian path on a finite grid

Under the diffusion-two Brownian law, `(−f(−s))_{s ∈ J}` has the law of the frozen Gaussian grid
heights. Time reversal and negation preserve the driftless two-sided law.
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators NNReal

namespace KPZIdentification.RBM.LimitKernel

open KPZDirectedLandscape

/-- The reflected path `y ↦ −f(−y)` sampled on a finite grid. -/
@[expose] def nqrReflectedGrid (J : Finset ℝ) (f : C(ℝ, ℝ)) : J → ℝ :=
  fun s => -f (-(s : ℝ))

theorem measurable_nqrReflectedGrid (J : Finset ℝ) : Measurable (nqrReflectedGrid J) := by
  unfold nqrReflectedGrid
  exact Measurable.of_eval fun s => (ContinuousMap.measurable_eval _).neg

theorem map_brownianLaw_nqrReflectedGrid (J : Finset ℝ) :
    (Brownian.brownianLaw 2 0 : Measure C(ℝ, ℝ)).map (nqrReflectedGrid J) =
      (gridGaussian J).map (fun w s => gridBrownian J w s) := by
  set W := Brownian.brownianLaw 2 0
  have hW := Brownian.is_two_sided_brownian_brownianLaw 2 0
  have hW' : Brownian.is_two_sided_brownian 2 (-0) W := by rw [neg_zero]; exact hW
  have hrev := Brownian.hasLaw_time_reverse hW hW'
  have hneg := Brownian.hasLaw_neg hW hW'
  have hT := hneg.comp hrev
  let E : C(ℝ, ℝ) → J → ℝ := fun f s => f s
  have hE : Measurable E := Measurable.of_eval fun s => ContinuousMap.measurable_eval _
  have hfac : nqrReflectedGrid J =
      E ∘ ((fun f : C(ℝ, ℝ) => -f) ∘ fun f : C(ℝ, ℝ) => f.comp ⟨Neg.neg, continuous_neg⟩) := by
    funext f s
    rfl
  rw [hfac, ← AEMeasurable.map_map_of_aemeasurable hE.aemeasurable hT.aemeasurable, hT.map_eq,
    (Brownian.is_two_sided_brownian_iff_gridLaw 2 0 W).1 hW J, Brownian.gridLaw,
    KPZFixedPoint.recenter_rootGridGaussian_eq]
  congr 1
  funext w s
  simp only [Brownian.gridHeights, zero_add, sub_zero, zero_mul, add_zero,
    KPZFixedPoint.recenter_rootGridBrownian_eq]

end KPZIdentification.RBM.LimitKernel

end
