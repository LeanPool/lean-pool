/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.SetTheory.Cardinal.Continuum
public import LeanPool.FPPLimitShape.AhlbergHoffman.Statements.IsIIDWeights
public import LeanPool.FPPLimitShape.AhlbergHoffman.Statements.IsShapeNorm
public import LeanPool.FPPLimitShape.AhlbergHoffman.Strict.Statements.WeightEssInf
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import LeanPool.FPPLimitShape.AhlbergHoffman.Infra.Shape.Cylinder
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.Pair
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.PathMinimum
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.ConcatRoad
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.BoundedMinimizerLocal
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.BoundedMinimumLtTop

/-!
# Helpers for `patchRoad_mean`

Source: Part V, Section 3.3 (Proposition 3.4). The assembly for one road direction `d`: for a
nonzero lattice vector
`z = (n/m) d` such that the `ℓ¹`-ball of radius `K₀ |z|₁` lies within `r ≤ 10` of every nominal
point `θ z` of the patch
(in the frame norm, after scaling by `1/n`), the first bounded-length minimizer of
`boundedMinimizer_local` concatenates
(`concatRoad`) to an admissible road on any private field with period mean
`m (E boundedMinimum ω 0 z (K₀ |z|₁) - tilt n · h z)`, and `E boundedMinimum` is finite
(`boundedMinimum_lt_top`).

* `measurable_boundedMinimum`: the bounded-length minimum is a measurable function of the weights.
* `integral_walkCost_eq`: for a selection attaining the bounded minimum, `∫ walkCost = (∫⁻
boundedMinimum).toReal`.
* `road_of_patch`: the assembly for one direction.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.Strict.Improvement.PatchRoadMeanAux

open AhlbergHoffman.Strict

/-- The bounded-length minimum is a measurable function of the weights (a finite infimum of
measurable costs).
-/
theorem measurable_boundedMinimum (z : ℤ × ℤ) (L : ℕ) :
    Measurable fun ω : Config => boundedMinimum ω 0 z L :=
  Measurable.biInf (boundedPaths 0 z L) (boundedPaths_finite 0 z L).countable fun γ _ =>
    (Shape.measurable_walkCost γ).coe_nnreal_ennreal

/-- A selection attaining the bounded minimum has real cost the real part of the bounded minimum. -/
theorem walkCost_eq_toReal {z : ℤ × ℤ} {L : ℕ} {γ : Config → grid.Walk 0 z}
    (hcost : ∀ ω : Config, ((walkCost ω (γ ω) : ℝ≥0) : ℝ≥0∞) = boundedMinimum ω 0 z L) (ω : Config)
      :
    ((walkCost ω (γ ω) : ℝ≥0) : ℝ) = (boundedMinimum ω 0 z L).toReal := by
  rw [← hcost ω, ENNReal.coe_toReal]

/-- The cost of a selection attaining a bounded minimum of finite mean is integrable. -/
theorem integrable_walkCost {P : Measure Config} {z : ℤ × ℤ} {L : ℕ} {γ : Config → grid.Walk 0 z}
    (hcost : ∀ ω : Config, ((walkCost ω (γ ω) : ℝ≥0) : ℝ≥0∞) = boundedMinimum ω 0 z L)
    (hfin : ∫⁻ ω, boundedMinimum ω 0 z L ∂P < ∞) :
    Integrable (fun ω : Config => ((walkCost ω (γ ω) : ℝ≥0) : ℝ)) P := by
  have h : (fun ω : Config => ((walkCost ω (γ ω) : ℝ≥0) : ℝ)) =
      fun ω => (boundedMinimum ω 0 z L).toReal := funext (walkCost_eq_toReal hcost)
  rw [h]
  exact integrable_toReal_of_lintegral_ne_top (measurable_boundedMinimum z L).aemeasurable hfin.ne

/-- The mean cost of a selection attaining a bounded minimum of finite mean is the real part of the
mean
bounded minimum. -/
theorem integral_walkCost_eq {P : Measure Config} {z : ℤ × ℤ} {L : ℕ} {γ : Config → grid.Walk 0 z}
    (hcost : ∀ ω : Config, ((walkCost ω (γ ω) : ℝ≥0) : ℝ≥0∞) = boundedMinimum ω 0 z L)
    (hfin : ∫⁻ ω, boundedMinimum ω 0 z L ∂P < ∞) :
    ∫ ω, ((walkCost ω (γ ω) : ℝ≥0) : ℝ) ∂P = (∫⁻ ω, boundedMinimum ω 0 z L ∂P).toReal := by
  have h : (fun ω : Config => ((walkCost ω (γ ω) : ℝ≥0) : ℝ)) =
      fun ω => (boundedMinimum ω 0 z L).toReal := funext (walkCost_eq_toReal hcost)
  rw [h]
  exact integral_toReal (measurable_boundedMinimum z L).aemeasurable
    (ae_lt_top (measurable_boundedMinimum z L) hfin.ne)

/-- The patch displacement satisfies `m z = n d` once `z = (n/m) d` and `m ≥ 1`. -/
theorem nat_smul_toPlane {n : ℕ+} {d : Plane} {m : ℕ} (hm : 1 ≤ m) {z : ℤ × ℤ}
    (hzd : toPlane z = ((n : ℝ) / m) • d) : (m : ℝ) • toPlane z = (n : ℝ) • d := by
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  rw [hzd, smul_smul, mul_div_cancel₀ _ hm0]

/-- The assembly for one road direction (proof of Proposition 3.4, Part V, Section 3.3). -/
theorem road_of_patch
    (P : Measure Config) [IsProbabilityMeasure P]
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hPF : IsIIDWeights P F) (p : ℝ) (hp : 1 < p)
    (hMoment : ∫⁻ t, (t : ℝ≥0∞) ^ p ∂F < ∞)
    (hAtom : F {weightEssInf F} < (1 / 2 : ℝ≥0∞))
    (μ : PlaneNorm) (hμ : IsShapeNorm P μ)
    (n : ℕ+) (frame : Plane ≃L[ℝ] (Fin 2 → ℝ)) (d : Plane) (r : ℝ) (hr : r ≤ 10)
    (U : PrivateField) (m : ℕ) (hm : 1 ≤ m) (K₀ : ℕ) (hK₀ : 1 ≤ K₀)
    (z : ℤ × ℤ) (hz : z ≠ 0) (hzd : toPlane z = ((n : ℝ) / m) • d)
    (hball : ∀ v : ℤ × ℤ, v.1.natAbs + v.2.natAbs ≤ K₀ * (z.1.natAbs + z.2.natAbs) →
      ∀ θ ∈ Set.Icc (0 : ℝ) 1, ‖frame ((1 / (n : ℝ)) • (toPlane v - θ • toPlane z))‖ ≤ r) :
    ∫⁻ ω, boundedMinimum ω 0 z (K₀ * (z.1.natAbs + z.2.natAbs)) ∂P < ∞ ∧
      ∃ R : AdmissibleRoad P n frame d r U, ∀ h : Plane →L[ℝ] ℝ,
        periodMean h R = m *
          ((∫⁻ ω, boundedMinimum ω 0 z (K₀ * (z.1.natAbs + z.2.natAbs)) ∂P).toReal -
            tilt n * h (toPlane z)) := by
  have hL : z.1.natAbs + z.2.natAbs ≤ K₀ * (z.1.natAbs + z.2.natAbs) :=
    Nat.le_mul_of_pos_left _ hK₀
  have hfin := boundedMinimum_lt_top P F hPF p hp hMoment hAtom μ hμ z _ hL
  refine ⟨hfin, ?_⟩
  obtain ⟨γ, E₀, hE₀, hcost, hsupp, hmeas⟩ := boundedMinimizer_local z _ hL
  obtain ⟨R, hR⟩ := concatRoad P F hPF p hp hMoment hAtom μ hμ n frame d r U m hm z hz
    (nat_smul_toPlane hm hzd) γ E₀ hmeas (integrable_walkCost hcost hfin)
    (fun ω v hv θ hθ => hball v (hsupp ω v hv) θ hθ)
    (fun e he v hv θ hθ => (hball v (hE₀ e he v hv) θ hθ).trans hr)
  refine ⟨R, fun h => ?_⟩
  rw [hR h, integral_walkCost_eq hcost hfin]

end AhlbergHoffman.Strict.Improvement.PatchRoadMeanAux
