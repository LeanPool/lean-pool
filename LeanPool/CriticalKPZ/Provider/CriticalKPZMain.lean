/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Ported from scottnarmstrong/Critical2DKPZ at f1c98dacb2a8.
Modified for Lean Pool's pinned toolchain and module layout. -/

module

public import Mathlib.Probability.ProductMeasure
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Topology.ContinuousMap.CompactlySupported
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Algebra.Order.Round
public import Mathlib.Analysis.Distribution.Distribution
public import Mathlib.Probability.Moments.Covariance
public import Mathlib.Probability.CDF
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Moments.Variance
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import LeanPool.CriticalPolymerMoments.Definitions.Disorder
public import LeanPool.CriticalPolymerMoments.Definitions.DisorderLaw
public import LeanPool.CriticalPolymerMoments.Definitions.DisorderLawIsProbabilityMeasure
public import LeanPool.CriticalKPZ.Definitions.Distr
public import LeanPool.CriticalKPZ.Definitions.IsCriticalKPZ
public import LeanPool.CriticalKPZ.Definitions.IsCriticalSHF
public import LeanPool.CriticalKPZ.Definitions.KpzLattice
public import LeanPool.CriticalKPZ.Definitions.KpzRegularized
public import LeanPool.CriticalKPZ.Definitions.LocalNegSobolevSq
public import LeanPool.CriticalKPZ.Definitions.MemLocalNegSobolev
public import LeanPool.CriticalPolymerMoments.Definitions.Plane
public import LeanPool.CriticalKPZ.Definitions.ShfSigma
public import LeanPool.CriticalPolymerMoments.Definitions.TestFn
public import LeanPool.CriticalKPZ.Definitions.ToLocNegSobolevTuple

public import LeanPool.CriticalKPZ.Assembly.Final
public import LeanPool.CriticalKPZ.Assembly.RootInputs
public import LeanPool.CriticalKPZ.Provider.PropVD
public import LeanPool.CriticalKPZ.LocalSobolev.CriticalKPZConvergence
public import LeanPool.CriticalKPZ.LocalSobolev.LatticeReversalClose


/-! # Construction and convergence of the critical KPZ process

This is the fixed-coupling Gaussian case of Theorem 1.2 and Remark 6.5 in
[Berger et al., *The Critical 2D KPZ Process*](https://arxiv.org/abs/2610.31614v1).
The lattice field uses the same critical parameter `ϑ` at every size `N`. Its continuum
regularization uses the heat flow at time `t - δ` as in (1.18). The law convergence
statement uses the ambient distribution topology given by
the extended local negative Sobolev seminorms. The lattice and limiting laws are supported
on finite-energy distributions in that topology.
-/

open EhrhardGaussian


@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter TopologicalSpace
open scoped CompactlySupported Distributions BoundedContinuousFunction ENNReal Pointwise

namespace Critical2DKPZ.Provider

/-- Every critical SHF admits an associated critical KPZ process with the regularity and convergence
properties of Theorem 1.2 and Remark 6.5 for Gaussian disorder at a fixed critical parameter. -/
theorem criticalKPZ_main (ϑ : ℝ) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (Z : ℝ → ℝ → Ω → Measure (Plane × Plane)) (hZ : IsCriticalSHF ϑ P Z) :
    ∃ H : ℝ → (Plane →ᵇ ℝ) → Ω → Distr,
      IsCriticalKPZ P Z H ∧
      -- `H` is a measurable function of the SHF
      (∀ t, 0 < t → ∀ (h₀ : Plane →ᵇ ℝ) (φ : TestFn), Measurable[shfSigma Z] (fun ω =>
        H t h₀ ω φ)) ∧
      -- `H` takes values in `⋂_{a>0} H^{-a}_loc`
      (∀ t, 0 < t → ∀ h₀ : Plane →ᵇ ℝ, ∀ᵐ ω ∂P, ∀ a, 0 < a → MemLocalNegSobolev a (H t h₀ ω)) ∧
      -- the regularised fields are locally integrable functions
      (∀ t δ, 0 < δ → δ < t → ∀ h₀ : Plane →ᵇ ℝ, ∀ᵐ ω ∂P,
        LocallyIntegrable (fun x => kpzRegularized P Z t δ h₀ x ω)) ∧
      -- `ℋ^{(δ)} → ℋ` in probability in `H^{-a}_loc`
      (∀ t, 0 < t → ∀ (h₀ : Plane →ᵇ ℝ) (a : ℝ), 0 < a → ∀ (χ : TestFn) (ε : ℝ≥0∞), 0 < ε →
        Tendsto (fun δ => P {ω | ε < localNegSobolevSq a
            (Distribution.ofFun ⊤ (fun x => kpzRegularized P Z t δ h₀ x ω) volume ⊤ - H t h₀ ω) χ})
          (nhdsWithin 0 (Set.Ioi 0)) (nhds 0)) ∧
      -- `L^p` convergence against test functions
      (∀ t, 0 < t → ∀ (h₀ : Plane →ᵇ ℝ) (φ : TestFn) (p : ℝ≥0∞), 1 ≤ p → p ≠ ⊤ →
        Tendsto (fun δ => eLpNorm (fun ω => (∫ x, φ x * kpzRegularized P Z t δ h₀ x ω) - H t h₀ ω φ)
          p P)
          (nhdsWithin 0 (Set.Ioi 0)) (nhds 0)) ∧
      -- `ℋ^{(N)} → ℋ` in law in `(H^{-a}_loc)^k`, jointly at finitely many `(tᵢ, h₀ᵢ)`
      (∀ (k : ℕ) (t : Fin k → ℝ) (h₀ : Fin k → (Plane →ᵇ ℝ)), (∀ i, 0 < t i) → ∀ a, 0 < a →
        TendstoInDistribution
          (fun (N : ℕ) (ω : Disorder) => toLocNegSobolevTuple a fun i =>
            Distribution.ofFun ⊤ (fun x => kpzLattice ϑ N (t i) (h₀ i) x ω) volume ⊤)
          atTop (fun ω => toLocNegSobolevTuple a fun i => H (t i) (h₀ i) ω)
          (fun _ => disorderLaw) P) :=
  LocalSobolev.criticalKPZ_main_of (fun A => Critical2DKPZ.Provider.prop_VD A) ϑ P Z hZ
    (Assembly.heatStartLogAt_of_isCriticalSHF ϑ P Z hZ) (Assembly.shfSymmetriesAt ϑ P Z hZ)
    (Assembly.toyJointAt_of_isCriticalSHF ϑ P Z hZ)
    (fun T k t h₀ φ ht g => LocalSobolev.kpzLattice_reverse_law_close ϑ T k t h₀ φ ht g)

end Critical2DKPZ.Provider

end

end
