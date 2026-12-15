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
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.Conditioning
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.Network
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.Defect
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.CopyQuantitiesMeasurableAux
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.SameRoadIncrementFarAux
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.ExteriorProjectionAuxBasic

/-!
# Helpers for `exteriorProjection`: the centered projections of a chain of potential increments

The five pieces of the exterior trip are differences of the potentials `pot c t` at marked cuts of
road copies, and
each consecutive pair of pieces shares one potential, so the potentials telescope. The centered
projection is linear
on integrable variables (almost surely), so its `L¹` size along the chain is at most the sum of the
sizes of the
pieces.

* `pot`: the potential at the cut of nominal level `t` of the copy `c`, as a real function of the
world.
* `measurable_pot`: it is measurable.
* `centeredCond_neg`: the centered projection of `-Φ` is `-𝓒_R Φ`.
* `lintegral_centered_sub_le`: `‖𝓒_R(Φ₃ - Φ₁)‖₁ ≤ ‖𝓒_R(Φ₂ - Φ₁)‖₁ + ‖𝓒_R(Φ₃ - Φ₂)‖₁`.
* `lintegral_centered_swap`: `‖𝓒_R(Φ₁ - Φ₂)‖₁ = ‖𝓒_R(Φ₂ - Φ₁)‖₁`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

attribute [local instance] AhlbergHoffman.Strict.PrivateField.sampleMeasurable
attribute [local instance] AhlbergHoffman.Strict.Improvement.worldMeasurableSpace

namespace AhlbergHoffman.Strict.Improvement.ExteriorProjectionAux

variable {P : Measure Config} [IsProbabilityMeasure P] {μ : PlaneNorm} {f : FlatFace μ}
  {g : RoadGeometry f} {n : ℕ+} {Λ : Type}

/-- The potential at the cut of nominal level `t` of the copy `c`. -/
noncomputable def pot (π : RoadPair P g n) (c : RoadCopy Λ) (t : ℝ) (w : World π.U Λ) : ℝ :=
  (occurrencePotential f.h n w.1 (copyWalk π c w) (copyCut π c w t)).toReal

/-- The potential at a marked cut is a measurable function of the world. -/
theorem measurable_pot (π : RoadPair P g n) (c : RoadCopy Λ) (t : ℝ) : Measurable (pot π c t) := by
  have hR := copyMeasurable_walk π c
  exact copyMeasurable_occurrencePotential f.h n measurable_fst hR (Roads.measurable_cutParameter
    hR t)

/-- The centered projection of `-Φ` is `-𝓒_R Φ`. -/
theorem centeredCond_neg (π : RoadPair P g n) (R : Set Plane) (Φ : World π.U Λ → ℝ) (x : World π.U
  Λ) :
    centeredCond P R (fun w => -Φ w) x = -centeredCond P R Φ x := by
  unfold centeredCond condMean
  simp only [integral_neg]
  ring

/-- The `L¹` size of the centered projection is subadditive on integrable measurable variables. -/
theorem lintegral_centered_add_le (F : Measure ℝ≥0) [IsProbabilityMeasure F] (hPF : IsIIDWeights P
  F)
    (π : RoadPair P g n) (R : Set Plane) {Φ D : World π.U Λ → ℝ}
    (hΦm : Measurable Φ) (hΦ : Integrable Φ (worldLaw P π.U Λ))
    (hD : Integrable D (worldLaw P π.U Λ)) :
    ∫⁻ x, ENNReal.ofReal |centeredCond P R (fun w => Φ w + D w) x| ∂(worldLaw P π.U Λ) ≤
      ∫⁻ x, ENNReal.ofReal |centeredCond P R Φ x| ∂(worldLaw P π.U Λ) +
        ∫⁻ x, ENNReal.ofReal |centeredCond P R D x| ∂(worldLaw P π.U Λ) := by
  have hadd := SameRoadIncrementFarAux.centeredCond_add_ae P F hPF π.U R Φ D hΦ hD
  have hm : Measurable fun x => ENNReal.ofReal |centeredCond P R Φ x| :=
    (continuous_abs.measurable.comp (copyMeasurable_centered π R hΦm)).ennreal_ofReal
  calc ∫⁻ x, ENNReal.ofReal |centeredCond P R (fun w => Φ w + D w) x| ∂(worldLaw P π.U Λ)
      ≤ ∫⁻ x, (ENNReal.ofReal |centeredCond P R Φ x| + ENNReal.ofReal |centeredCond P R D x|)
          ∂(worldLaw P π.U Λ) := by
        refine lintegral_mono_ae ?_
        filter_upwards [hadd] with x hx
        rw [hx, ← ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
        exact ENNReal.ofReal_le_ofReal (abs_add_le _ _)
    _ = _ := lintegral_add_left hm _

/-- `‖𝓒_R(Φ₃ - Φ₁)‖₁ ≤ ‖𝓒_R(Φ₂ - Φ₁)‖₁ + ‖𝓒_R(Φ₃ - Φ₂)‖₁` for integrable measurable variables. -/
theorem lintegral_centered_sub_le (F : Measure ℝ≥0) [IsProbabilityMeasure F] (hPF : IsIIDWeights P
  F)
    (π : RoadPair P g n) (R : Set Plane) {Φ₁ Φ₂ Φ₃ : World π.U Λ → ℝ}
    (m₁ : Measurable Φ₁) (m₂ : Measurable Φ₂)
    (i₁ : Integrable Φ₁ (worldLaw P π.U Λ)) (i₂ : Integrable Φ₂ (worldLaw P π.U Λ))
    (i₃ : Integrable Φ₃ (worldLaw P π.U Λ)) :
    ∫⁻ x, ENNReal.ofReal |centeredCond P R (fun w => Φ₃ w - Φ₁ w) x| ∂(worldLaw P π.U Λ) ≤
      ∫⁻ x, ENNReal.ofReal |centeredCond P R (fun w => Φ₂ w - Φ₁ w) x| ∂(worldLaw P π.U Λ) +
        ∫⁻ x, ENNReal.ofReal |centeredCond P R (fun w => Φ₃ w - Φ₂ w) x| ∂(worldLaw P π.U Λ) := by
  have h := lintegral_centered_add_le F hPF π R (Φ := fun w => Φ₂ w - Φ₁ w) (D := fun w =>
    Φ₃ w - Φ₂ w)
    (m₂.sub m₁) (i₂.sub i₁) (i₃.sub i₂)
  have e : (fun w => (Φ₂ w - Φ₁ w) + (Φ₃ w - Φ₂ w)) = fun w => Φ₃ w - Φ₁ w := by
    funext w
    ring
  rw [e] at h
  exact h

/-- Reversing the sign of a variable does not change the `L¹` size of its centered projection. -/
theorem lintegral_centered_swap (π : RoadPair P g n) (R : Set Plane) (Φ₁ Φ₂ : World π.U Λ → ℝ) :
    ∫⁻ x, ENNReal.ofReal |centeredCond P R (fun w => Φ₁ w - Φ₂ w) x| ∂(worldLaw P π.U Λ) =
      ∫⁻ x, ENNReal.ofReal |centeredCond P R (fun w => Φ₂ w - Φ₁ w) x| ∂(worldLaw P π.U Λ) := by
  refine lintegral_congr fun x => ?_
  have e : (fun w => Φ₁ w - Φ₂ w) = fun w => -(Φ₂ w - Φ₁ w) := by
    funext w
    ring
  rw [e, centeredCond_neg, abs_neg]

end AhlbergHoffman.Strict.Improvement.ExteriorProjectionAux
