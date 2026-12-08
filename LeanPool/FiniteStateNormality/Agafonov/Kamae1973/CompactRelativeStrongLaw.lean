/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

-- Modified for Lean Pool's toolchain and module layout.

module

public import LeanPool.FiniteStateNormality.Agafonov.Kamae1973.CompactRelativeSquareLaw
public import LeanPool.FiniteStateNormality.Agafonov.Kamae1973.SquareTimeInterpolation

/-!
# Strong law for centered relative windows

The compact lifting proof extends convergence of centered relative averages
from square times to all times.
-/

@[expose] public section



namespace Agafonov.Kamae1973

open MeasureTheory Filter
open scoped Topology

/-- Almost surely under the relative Bernoulli measure, the averages of the
centered relative windows tend to zero. -/
theorem relativeCenteredAverage_ae
    {X : Type*} [MetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X]
    (P : Measure X) [IsProbabilityMeasure P]
    (q : CompactQuantization X P)
    (y : ℕ → Fin q.size) (r : ℕ)
    (F : (Fin r → X) → ℝ) (hF : Continuous F) :
    ∀ᵐ ω ∂(relativeBernoulliMeasure P q y),
      Tendsto
        (fun N : ℕ =>
          (∑ i ∈ Finset.range N,
            centeredRelativeWindow P q y r F i ω) / (N : ℝ))
        atTop (𝓝 0) := by
  obtain ⟨B, _hB, hbound⟩ :=
    centeredRelativeWindow_uniformBound P q y r F hF
  filter_upwards [relativeCenteredSquareAverage_ae P q y r F hF] with ω hω
  exact tendsto_avg_of_tendsto_avg_sq (fun i => hbound i ω) hω

end Agafonov.Kamae1973
