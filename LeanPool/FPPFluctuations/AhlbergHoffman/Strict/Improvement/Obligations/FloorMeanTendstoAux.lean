/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.FloorMeanTendstoAuxBasic
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.Scale
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.MI.Shape.Radial

/-!
# Floor means of the mean passage time (auxiliary file for `floorMean_tendsto`)

The probabilistic input to `FloorMeanTendstoAuxBasic`, for `G z = E T(0,z)`:

* `G ≥ 0`, subadditivity (translation invariance and the triangle inequality) and the linear bound
  `G z ≤ E τ |z|₁` (a coordinate path), all from `AhlbergHoffman.Strict.MI`;
* `G (n z) / n → μ z` for every lattice point `z`: Fekete's lemma for the subadditive sequence
  `n ↦ G (n z)`, whose limit is the infimum `inf_n G (n z) / n`, the lattice time constant, which
  `latticeTimeConstant_eq_shapeNorm` identifies with the shape norm `μ`;
* the extended-real mean `meanPassage` has `toReal` equal to the Bochner mean.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.Strict.Improvement.FloorMeanAux

variable {P : Measure Config} {F : Measure ℝ≥0}

lemma latticeL1_eq (z : ℤ × ℤ) : latticeL1 z = l1 z := by
  simp [latticeL1, planeL1, l1, toPlane]

/-- The extended mean with `toReal` is the Bochner mean of the passage time. -/
lemma meanPassage_toReal (z : ℤ × ℤ) :
    (meanPassage P z).toReal = meanPassageTime P z := by
  unfold meanPassage meanPassageTime
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun ω => NNReal.coe_nonneg _)
    (Shape.measurable_passageTime_real 0 z).aestronglyMeasurable]
  simp only [ENNReal.ofReal_coe_nnreal]

/-- Fekete: `E T(0, n z) / n → μ z`, `μ` being the shape norm. -/
theorem tendsto_meanPassageTime_nsmul [IsProbabilityMeasure P] [IsProbabilityMeasure F]
    (hPF : IsIIDWeights P F) (hF : Integrable (fun t : ℝ≥0 => (t : ℝ)) F) {μ : PlaneNorm}
    (hμ : IsShapeNorm P μ) (z : ℤ × ℤ) :
    Tendsto (fun n : ℕ => meanPassageTime P (n • z) / n) atTop (𝓝 (μ.val (toPlane z))) := by
  have hs : Subadditive fun n : ℕ => meanPassageTime P (n • z) := fun a b => by
    simpa only [add_nsmul] using MI.meanPassageTime_add_le hPF hF (a • z) (b • z)
  have hb : BddBelow (Set.range fun n : ℕ => meanPassageTime P (n • z) / n) :=
    ⟨0, by
      rintro _ ⟨n, rfl⟩
      exact div_nonneg (integral_nonneg fun _ => NNReal.coe_nonneg _) n.cast_nonneg⟩
  have h := hs.tendsto_lim hb
  have e : hs.lim = μ.val (toPlane z) := by
    rw [← MI.latticeTimeConstant_eq_shapeNorm hPF hF hμ, Shape.latticeTimeConstant_toVertex]
    unfold Subadditive.lim
    rw [Shape.image_Ici_one_eq_range, sInf_range]
    refine iInf_congr fun n => ?_
    push_cast
    rfl
  rwa [e] at h

/-- The floor means of the mean passage time converge to the shape norm. -/
theorem floorMean_tendsto_of_moment [IsProbabilityMeasure P] [IsProbabilityMeasure F]
    (hPF : IsIIDWeights P F) (hF : Integrable (fun t : ℝ≥0 => (t : ℝ)) F) {μ : PlaneNorm}
    (hμ : IsShapeNorm P μ) (x : Plane) :
    Tendsto (fun k : ℕ+ =>
        ((k : ℕ) : ℝ)⁻¹ * (meanPassage P (latticeFloor (((k : ℕ) : ℝ) • x))).toReal)
      atTop (𝓝 (μ.val x)) := by
  simp only [meanPassage_toReal]
  refine floorMean_tendsto_pnat (G := meanPassageTime P) (m := meanWeight F)
    (fun z => integral_nonneg fun _ => NNReal.coe_nonneg _)
    (fun z w => MI.meanPassageTime_add_le hPF hF z w) (fun z => ?_)
    (integral_nonneg fun _ => NNReal.coe_nonneg _) μ
    (tendsto_meanPassageTime_nsmul hPF hF hμ) x
  rw [← latticeL1_eq]
  exact MI.meanPassageTime_le hPF hF z

end AhlbergHoffman.Strict.Improvement.FloorMeanAux
