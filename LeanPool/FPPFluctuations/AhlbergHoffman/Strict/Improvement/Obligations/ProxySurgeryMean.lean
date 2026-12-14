/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.SetTheory.Cardinal.Continuum
public import LeanPool.FPPLimitShape.AhlbergHoffman.Statements.IsIIDWeights
public import LeanPool.FPPLimitShape.AhlbergHoffman.Statements.IsShapeNorm
public import LeanPool.FPPLimitShape.AhlbergHoffman.Strict.Statements.WeightEssInf
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.Detours
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.ProxySurgeryMeanAuxSum

/-!
# The mean surgery cost tends to zero

Source: Part V, Section 2. For each fixed `k ≥ 10`, the expectation of the surgery sum `B` of
`proxy_surgery`
(same expression, `M = R^{1/4}`, `K = kR`) tends to `0` uniformly over `|z|₁ = R` as `R → ∞`.
Proof: the bonds with base within `ℓ^∞` distance `65` of a terminal are boundedly many (at most `4 ·
131²`), each
contributing at most `E (W_e - M)₊` (the law of `W_e` is the same for every bond, `detourCost_law`),
which tends to
`0` as `M → ∞` since `E W_e < ∞`; the other bonds number `O_k(R²)` and each contributes at most
`E (S_e - M)₊ ≤ ∫_M^∞ P(S_e > t) dt ≤ C M⁻¹⁵` (`P(τ > t)⁴ = P(Y > t) ≤ E Y/t` gives `P(perimeter >
t) ≤ C t^{-1/4}`;
the 64 perimeters have disjoint bond sets, so `P(S_e > t) ≤ C t⁻¹⁶`); `R² M⁻¹⁵ = R^{-7/4} → 0`. No
independence between
different bonds is used; translation invariance of `P` gives the same law of `S_e` at every `u`.
Uses: `detourCost_law`, `meanPassage_lipschitz` (`E W < ∞`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.Strict.Improvement

/-- The mean of the surgery sum tends to `0` uniformly in the displacement (Part V, Section 2). -/
theorem proxy_surgery_mean
    (P : Measure Config) [IsProbabilityMeasure P]
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hPF : IsIIDWeights P F) (p : ℝ) (hp : 1 < p)
    (hMoment : ∫⁻ t, (t : ℝ≥0∞) ^ p ∂F < ∞)
    (hAtom : F {weightEssInf F} < (1 / 2 : ℝ≥0∞))
    (μ : PlaneNorm) (hμ : IsShapeNorm P μ)
    (k : ℕ) (hk : 10 ≤ k) (ε : ℝ) (hε : 0 < ε) :
    ∃ R₀ : ℕ, ∀ R : ℕ, R₀ ≤ R → 1 ≤ R → ∀ z : ℤ × ℤ, z.1.natAbs + z.2.natAbs = R →
      ∀ M : ℝ≥0, M = (R : ℝ≥0) ^ (1 / 4 : ℝ) → ∀ K : ℕ, K = k * R →
        ∫⁻ ω,
          ((∑ x ∈ ((Finset.Icc (-(K : ℤ)) K ×ˢ Finset.Icc (-(K : ℤ)) K).filter
              (fun u : ℤ × ℤ => u.1.natAbs + u.2.natAbs ≤ K)) ×ˢ (Finset.univ : Finset Bool),
            if M < ω (cond x.2 (vEdge x.1) (hEdge x.1)) then
              (if (|x.1.1| ≤ 65 ∧ |x.1.2| ≤ 65) ∨ (|x.1.1 - z.1| ≤ 65 ∧ |x.1.2 - z.2| ≤ 65) then
                detourCost ω x.1 x.2 - M
              else minPerimeterCost ω x.1 - M)
            else 0 : ℝ≥0) : ℝ≥0∞) ∂P ≤
          ENNReal.ofReal ε := by
  -- The estimate only needs iid weights and their finite first moment.
  have _ := hAtom
  have _ := hμ
  have _ := hk
  obtain ⟨R₀, hR₀⟩ := ProxySurgeryMean.uniform_small P F hPF
    (ProxySurgeryMean.finite_mean F hp hMoment) k ε hε
  refine ⟨R₀, fun R hR hR1 z _ M hM K hK => ?_⟩
  subst M
  subst K
  exact hR₀ R hR hR1 z

end AhlbergHoffman.Strict.Improvement
