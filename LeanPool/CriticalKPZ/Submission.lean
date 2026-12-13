/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.CriticalKPZ
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

open Critical2DKPZ Filter MeasureTheory ProbabilityTheory TopologicalSpace
open scoped BoundedContinuousFunction CompactlySupported Distributions ENNReal Pointwise

/-- A critical stochastic heat flow exists for every real critical parameter. -/
public theorem problem_exists_isCriticalSHF :
    ∀ (ϑ : ℝ), ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (Z : ℝ → ℝ → Ω → Measure (Plane × Plane)), IsCriticalSHF ϑ P Z :=
  Critical2DKPZ.Provider.exists_isCriticalSHF

/-- Construction and convergence of the critical two-dimensional KPZ process. -/
public theorem problem_criticalKPZ_main :
    ∀ (ϑ : ℝ) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (Z : ℝ → ℝ → Ω → Measure (Plane × Plane)), IsCriticalSHF ϑ P Z →
      ∃ H : ℝ → (Plane →ᵇ ℝ) → Ω → Distr,
        IsCriticalKPZ P Z H ∧
        (∀ t, 0 < t → ∀ (h₀ : Plane →ᵇ ℝ) (φ : TestFn), Measurable[shfSigma Z] (fun ω =>
          H t h₀ ω φ)) ∧
        (∀ t, 0 < t → ∀ h₀ : Plane →ᵇ ℝ, ∀ᵐ ω ∂P, ∀ a, 0 < a → MemLocalNegSobolev a (H t h₀ ω)) ∧
        (∀ t δ, 0 < δ → δ < t → ∀ h₀ : Plane →ᵇ ℝ, ∀ᵐ ω ∂P,
          LocallyIntegrable (fun x => kpzRegularized P Z t δ h₀ x ω)) ∧
        (∀ t, 0 < t → ∀ (h₀ : Plane →ᵇ ℝ) (a : ℝ), 0 < a → ∀ (χ : TestFn) (ε : ℝ≥0∞), 0 < ε →
          Tendsto (fun δ => P {ω | ε < localNegSobolevSq a
              (Distribution.ofFun ⊤ (fun x => kpzRegularized P Z t δ h₀ x ω) volume ⊤ - H t h₀ ω)
                χ})
            (nhdsWithin 0 (Set.Ioi 0)) (nhds 0)) ∧
        (∀ t, 0 < t → ∀ (h₀ : Plane →ᵇ ℝ) (φ : TestFn) (p : ℝ≥0∞), 1 ≤ p → p ≠ ⊤ →
          Tendsto (fun δ => eLpNorm (fun ω => (∫ x, φ x * kpzRegularized P Z t δ h₀ x ω) - H t h₀ ω
            φ) p P)
            (nhdsWithin 0 (Set.Ioi 0)) (nhds 0)) ∧
        (∀ (k : ℕ) (t : Fin k → ℝ) (h₀ : Fin k → (Plane →ᵇ ℝ)), (∀ i, 0 < t i) → ∀ a, 0 < a →
          TendstoInDistribution
            (fun (N : ℕ) (ω : Disorder) => toLocNegSobolevTuple a fun i =>
              Distribution.ofFun ⊤ (fun x => kpzLattice ϑ N (t i) (h₀ i) x ω) volume ⊤)
            atTop (fun ω => toLocNegSobolevTuple a fun i => H (t i) (h₀ i) ω)
            (fun _ => disorderLaw) P) :=
  Critical2DKPZ.Provider.criticalKPZ_main
