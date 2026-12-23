/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Frozen.Basic.IsLipschitzDomain
public import LeanPool.SolaUnique.Frozen.Sobolev.SobolevSpaceGrad
public import LeanPool.SolaUnique.Frozen.Sobolev.SobolevSpaceValue
public import LeanPool.SolaUnique.Paper.Conditional.Prelim.Sobolev.ZeroMedian
public import LeanPool.SolaUnique.Library.Sobolev.DomainEmbedding.MeanSobolev

/-!
# The critical Sobolev estimate at zero median (`eq:sobolev#zero-median`)

The statement `eq:sobolev#zero-median`, proved from the conditional theorem
`PLaplace.Paper.eq_sobolev.zero_median_of_inputs` and the library result
`PLaplace.sobolev_zero_median`.
-/

public section

open MeasureTheory

namespace PLaplace.Paper

/-- `eq:sobolev#zero-median`: for `w ∈ W^{1,p}(Ω)` with zero median, the mean
is controlled by the critical norm of `w - (w)_Ω`, and `‖w‖_{L^{p*}} ≤ c(Ω,p) ‖Dw‖_{L^p}`. -/
theorem eq_sobolev.zero_median {n : ℕ} (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    (hΩc : IsConnected (Ω : Set (Fin n → ℝ)))
    (hΩL : IsLipschitzDomain (Ω : Set (Fin n → ℝ)))
    (p : ℝ) [Fact (1 ≤ p)] (hp : 2 < p) (hpn : p < n) :
    ∃ c : ℝ, 0 < c ∧ ∀ w : SobolevSpace Ω p,
      volume.restrict (Ω : Set (Fin n → ℝ)) {x | 0 < w.value x} ≤
          volume (Ω : Set (Fin n → ℝ)) / 2 →
      volume.restrict (Ω : Set (Fin n → ℝ)) {x | w.value x < 0} ≤
          volume (Ω : Set (Fin n → ℝ)) / 2 →
      ENNReal.ofReal (|(volume.real (Ω : Set (Fin n → ℝ)))⁻¹ *
            ∫ y in (Ω : Set (Fin n → ℝ)), w.value y| *
          (volume.real (Ω : Set (Fin n → ℝ)) / 2) ^ (1 / ((n : ℝ) * p / ((n : ℝ) - p)))) ≤
        eLpNorm (fun x => w.value x - (volume.real (Ω : Set (Fin n → ℝ)))⁻¹ *
            ∫ y in (Ω : Set (Fin n → ℝ)), w.value y)
          (ENNReal.ofReal ((n : ℝ) * p / ((n : ℝ) - p))) (volume.restrict (Ω : Set (Fin n → ℝ))) ∧
      eLpNorm (⇑w.value) (ENNReal.ofReal ((n : ℝ) * p / ((n : ℝ) - p)))
          (volume.restrict (Ω : Set (Fin n → ℝ))) ≤
        ENNReal.ofReal c * eLpNorm (⇑w.grad) (ENNReal.ofReal p)
          (volume.restrict (Ω : Set (Fin n → ℝ))) := by
  exact eq_sobolev.zero_median_of_inputs PLaplace.sobolev_zero_median Ω hΩb hΩc hΩL p hp hpn

end PLaplace.Paper

end
