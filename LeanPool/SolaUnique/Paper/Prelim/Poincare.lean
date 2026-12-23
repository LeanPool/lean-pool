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
public import LeanPool.SolaUnique.Frozen.Sobolev.ZeroTraceSubspace
public import LeanPool.SolaUnique.Paper.Conditional.Prelim.Poincare
public import LeanPool.SolaUnique.Library.Sobolev.BallEmbedding.BoundedPoincare
public import LeanPool.SolaUnique.Library.Sobolev.DomainEmbedding.MeanPoincare

/-!
# The global Poincaré inequality (`eq:poincare`)

The statement `eq:poincare`, proved from the conditional theorem
`PLaplace.Paper.eq_poincare_of_inputs` and the library results
`PLaplace.norm_le_grad_of_memW10_boundedOpen` and `PLaplace.poincare_zero_mean_domain`.
-/

public section

open MeasureTheory

namespace PLaplace.Paper

/-- `eq:poincare`: Poincaré on `W^{1,s}_0(Ω)` and on zero-mean `W^{1,s}(Ω)`,
for `1 ≤ s ≤ p`, with one constant `c(Ω, s) ≥ 1` chosen before `p`. -/
theorem eq_poincare {n : ℕ} (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    (hΩc : IsConnected (Ω : Set (Fin n → ℝ)))
    (hΩL : IsLipschitzDomain (Ω : Set (Fin n → ℝ)))
    (s : ℝ) [Fact (1 ≤ s)] :
  ∃ c : ℝ, 1 ≤ c ∧
    ∀ (p : ℝ), 2 < p → p < (n : ℝ) → s ≤ p →
      (∀ w ∈ zeroTraceSubspace Ω s,
        eLpNorm (⇑w.value) (ENNReal.ofReal s) (volume.restrict (Ω : Set (Fin n → ℝ))) ≤
          ENNReal.ofReal c * eLpNorm (⇑w.grad) (ENNReal.ofReal s)
            (volume.restrict (Ω : Set (Fin n → ℝ)))) ∧
      ∀ w : SobolevSpace Ω s, ∫ x in (Ω : Set (Fin n → ℝ)), w.value x = 0 →
        eLpNorm (⇑w.value) (ENNReal.ofReal s) (volume.restrict (Ω : Set (Fin n → ℝ))) ≤
          ENNReal.ofReal c * eLpNorm (⇑w.grad) (ENNReal.ofReal s)
            (volume.restrict (Ω : Set (Fin n → ℝ))) := by
  exact eq_poincare_of_inputs PLaplace.norm_le_grad_of_memW10_boundedOpen
    PLaplace.poincare_zero_mean_domain Ω hΩb hΩc hΩL s

end PLaplace.Paper

end
