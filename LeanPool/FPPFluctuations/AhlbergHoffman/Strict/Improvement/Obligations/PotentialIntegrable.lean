/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.SetTheory.Cardinal.Continuum
public import LeanPool.FPPLimitShape.AhlbergHoffman.Statements.IsIIDWeights
public import LeanPool.FPPLimitShape.AhlbergHoffman.Statements.IsShapeNorm
public import LeanPool.FPPLimitShape.AhlbergHoffman.Strict.Statements.WeightEssInf
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.Pair
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.Potential
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.PotentialIntegrableAuxBasic
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.PotentialIntegrableAux

/-!
# Integrability of the potential

Source: Part V, Lemma 3.1 ("At each fixed scale `P` is stationary and has finite mean at every
vertex") and Part V, Section 3.1
(integrability, stationarity). For a flat face `f` and a scale `n`, with `P(x) = potential f.h n ω
x`:
(i) `E P(x) < ∞` at every microscopic vertex; (ii) `P(ω ∘ θ_v, x) = P(ω, x + v)` for every
configuration, where `ω ∘ θ_v` is
`ω ∘ Bridge.edgeShift v` and `passageTime (ω ∘ edgeShift v) x y = passageTime ω (x+v) (y+v)`
(`Bridge.passageTime_comp_edgeShift`,
reindex the supremum by `z ↦ z + v`; deterministic); (iii) almost surely `P(x) < ∞` at all vertices
(countably many).
Proof of (i): the summand is positive only if `T(x,z) < λ_n h(z - x) ≤ λ_n μ(z - x) ≤ g(v) - (1-λ_n)
c₀ R` with `v = z - x`,
`R = |v|₁`, `μ ≥ c₀ |·|₁`, `g ≥ μ`; for large `R` this is the lower-deviation event of `proxy_path`
(`(1-λ_n) c₀ R > C R^{7/8}`),
of probability at most `C e^{-cR^{1/4}}`, and the positive part is at most `μ_max R`; sum the
expectations over the `4R` sites
at radius `R` (a finite bound), the finitely many nearer sites having a deterministic bound.
Uses: `proxy_path`, `shapeNorm_le_meanPassage`, `meanPassage_lipschitz`.
The remaining parts of Lemma 3.1 are `coveringDefect_pathwise` and the period identity.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.Strict.Improvement

/-- The stationary supremum potential is integrable, stationary and almost surely finite (Part V,
Lemma 3.1 and Section 3.1).
-/
theorem potential_integrable
    (P : Measure Config) [IsProbabilityMeasure P]
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hPF : IsIIDWeights P F) (p : ℝ) (hp : 1 < p)
    (hMoment : ∫⁻ t, (t : ℝ≥0∞) ^ p ∂F < ∞)
    (hAtom : F {weightEssInf F} < (1 / 2 : ℝ≥0∞))
    (μ : PlaneNorm) (hμ : IsShapeNorm P μ)
    (f : FlatFace μ) (n : ℕ+) :
    (∀ x : ℤ × ℤ, ∫⁻ ω, potential f.h n ω x ∂P < ∞) ∧
    (∀ (ω : Config) (v x : ℤ × ℤ),
      potential f.h n (ω ∘ Bridge.edgeShift v) x = potential f.h n ω (x + v)) ∧
    (∀ᵐ ω ∂P, ∀ x : ℤ × ℤ, potential f.h n ω x < ∞) := by
  have h0 := PotentialIntegrableAux.lintegral_potential_zero_lt_top P F hPF p hp hMoment hAtom μ hμ
    f.h f.dominated n
  have hall : ∀ x : ℤ × ℤ, ∫⁻ ω, potential f.h n ω x ∂P < ∞ := by
    intro x
    have hmp := Bridge.measurePreserving_edgeShift x hPF
    have hx : ∫⁻ ω, potential f.h n ω x ∂P = ∫⁻ ω, potential f.h n ω 0 ∂P := by
      calc ∫⁻ ω, potential f.h n ω x ∂P
          = ∫⁻ ω, potential f.h n (compEquiv ℝ≥0 (Bridge.edgeShift x) ω) 0 ∂P := by
            refine lintegral_congr fun ω => ?_
            rw [Bridge.compEquiv_edgeShift_apply, PotentialIntegrableAux.potential_shift, zero_add]
        _ = ∫⁻ ω, potential f.h n ω 0 ∂P :=
            hmp.lintegral_comp (PotentialIntegrableAux.measurable_potential f.h n 0)
    rw [hx]
    exact h0
  refine ⟨hall, fun ω v x => PotentialIntegrableAux.potential_shift f.h n ω v x, ?_⟩
  exact ae_all_iff.2 fun x =>
    ae_lt_top' (PotentialIntegrableAux.measurable_potential f.h n x).aemeasurable (hall x).ne

end AhlbergHoffman.Strict.Improvement
