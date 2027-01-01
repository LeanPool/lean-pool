/-
Copyright (c) 2026 Scott Armstrong, Tuomo Kuusi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Tuomo Kuusi
-/

module

public import LeanPool.HighContrastHomogenization.Support.Sobolev.Fractional.ExactOverlapFinitePAveraging
public import LeanPool.HighContrastHomogenization.Support.Sobolev.Foundations.PoincareW1p.OverlapCubeVectorNormalized

/-!
# Coarse-graining support: Support.Sobolev.Fractional.ExactOverlapFinitePPoincareDepth

Imported from the Apache-2.0 CoarseGraining development at commit
`c7ddd76c08ade64fed1b8d2ca51be14dfee8deb4`.
-/

public section

/-!
# Finite-`p` overlap Poincaré assembly at one depth

This module assembles the normalized vector overlap-cube Poincaré estimate
over one retained depth.  All constants are chosen before the cube, depth,
and vector field.
-/

namespace HCPolySupport

open MeasureTheory
open scoped BigOperators ENNReal

noncomputable section

private theorem finiteLpExponent_ne_zero (q : FiniteLpExponent) : q.exponent ≠ 0 :=
  (zero_lt_one.trans q.one_lt).ne'

private theorem eLpNorm_rpow_eq_lintegral_enorm {α E : Type*}
    [MeasurableSpace α] [NormedAddCommGroup E]
    (q : FiniteLpExponent) (μ : Measure α) (f : α → E)
    (hf : AEStronglyMeasurable f μ) :
    (eLpNorm f q.exponent μ) ^ q.exponent.toReal =
      ∫⁻ x, ‖f x‖ₑ ^ q.exponent.toReal ∂μ := by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (finiteLpExponent_ne_zero q) q.lt_top.ne hf,
    ← ENNReal.rpow_mul]
  have hq : q.exponent.toReal ≠ 0 :=
    ENNReal.toReal_pos (finiteLpExponent_ne_zero q) q.lt_top.ne |>.ne'
  rw [one_div, inv_mul_cancel₀ hq, ENNReal.rpow_one]

private theorem aemeasurable_jacobian_enorm_rpow_parent {d : ℕ}
    {Q : TriadicCube d} (q : FiniteLpExponent) (V : CubeVectorW1pFunction Q q) :
    AEMeasurable (fun x => ‖HilbertMat.ofMat (V.jacobian x)‖ₑ ^ q.exponent.toReal)
      (volume.restrict (cubeSet Q)) := by
  have hjacobian : AEMeasurable (fun x => HilbertMat.ofMat (V.jacobian x))
      (volume.restrict (cubeSet Q)) := by
    have hnorm := V.jacobianHilbertMemLp.aemeasurable
    have hcoeff : ENNReal.ofReal ((cubeVolume Q)⁻¹) ≠ 0 :=
      ENNReal.ofReal_ne_zero_iff.2 (inv_pos.mpr (cubeVolume_pos Q))
    simpa [normalizedCubeMeasure, cubeMeasure] using
      (aemeasurable_smul_measure_iff
        (μ := volume.restrict (cubeSet Q))
        (f := fun x => HilbertMat.ofMat (V.jacobian x)) hcoeff).1 hnorm
  exact ENNReal.continuous_rpow_const.measurable.comp_aemeasurable hjacobian.eNorm

private theorem aemeasurable_jacobian_enorm_rpow_overlap {d : ℕ}
    {Q S : TriadicCube d} {j : ℕ} (q : FiniteLpExponent)
    (hS : S ∈ ScalarOverlap.centersAtDepth Q j) (V : CubeVectorW1pFunction Q q) :
    AEMeasurable (fun x => ‖HilbertMat.ofMat (V.jacobian x)‖ₑ ^ q.exponent.toReal)
      (volume.restrict (ScalarOverlap.cubeSet S)) := by
  have hsub : ScalarOverlap.cubeSet S ⊆ cubeSet Q :=
    ScalarOverlap.cubeSet_subset_cubeSet_of_mem_centersAtDepth hS
  have hparent := aemeasurable_jacobian_enorm_rpow_parent q V
  have hrestricted := hparent.restrict (s := ScalarOverlap.cubeSet S)
  rw [Measure.restrict_restrict_of_subset hsub] at hrestricted
  exact hrestricted

private theorem aestronglyMeasurable_overlap_of_parent {d : ℕ} {E : Type*}
    [TopologicalSpace E] {Q S : TriadicCube d} {j : ℕ}
    (hS : S ∈ ScalarOverlap.centersAtDepth Q j) {f : Vec d → E}
    (hf : AEStronglyMeasurable f (normalizedCubeMeasure Q)) :
    AEStronglyMeasurable f (ScalarOverlap.normalizedCubeMeasure S) := by
  have hsub : ScalarOverlap.cubeSet S ⊆ cubeSet Q :=
    ScalarOverlap.cubeSet_subset_cubeSet_of_mem_centersAtDepth hS
  have hcoeff : ENNReal.ofReal ((cubeVolume Q)⁻¹) ≠ 0 :=
    ENNReal.ofReal_ne_zero_iff.2 (inv_pos.mpr (cubeVolume_pos Q))
  refine hf.mono_ac ?_
  rw [ScalarOverlap.normalizedCubeMeasure, ScalarOverlap.cubeMeasure,
    normalizedCubeMeasure, cubeMeasure]
  exact Measure.smul_absolutelyContinuous.trans
    ((Measure.absolutelyContinuous_of_le (Measure.restrict_mono hsub le_rfl)).trans
      (Measure.absolutelyContinuous_smul hcoeff))

/-- One-depth powered overlap Poincaré assembly for an arbitrary cube-vector
finite-`W¹ᵖ` field. -/
theorem exists_cubeEuclideanPositiveBesovOverlapDepthENorm_rpow_le
    {d : ℕ} [NeZero d] (q : FiniteLpExponent) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧
      ∀ (Q : TriadicCube d) (j : ℕ) (V : CubeVectorW1pFunction Q q),
        (cubeEuclideanPositiveBesovOverlapDepthENorm Q q V.toField j) ^
            q.exponent.toReal ≤
          C * (ENNReal.ofReal (cubeScaleFactor Q / (3 : ℝ) ^ j)) ^
              q.exponent.toReal *
            (eLpNorm (fun x => HilbertMat.ofMat (V.jacobian x))
              q.exponent (normalizedCubeMeasure Q)) ^ q.exponent.toReal := by
  obtain ⟨C, hC_top, hC⟩ :=
    exists_overlapCubeVector_normalized_poincare_constant (d := d) q
  refine ⟨C ^ q.exponent.toReal * (3 ^ d : ℝ≥0∞),
    ENNReal.mul_ne_top
      (ENNReal.rpow_ne_top_of_nonneg ENNReal.toReal_nonneg hC_top)
      (ENNReal.pow_ne_top ENNReal.ofNat_ne_top), ?_⟩
  intro Q j V
  let D : Finset (TriadicCube d) := ScalarOverlap.centersAtDepth Q j
  let ℓ : ℝ := cubeScaleFactor Q / (3 : ℝ) ^ j
  let g : Vec d → ℝ≥0∞ := fun x =>
    ‖HilbertMat.ofMat (V.jacobian x)‖ₑ ^ q.exponent.toReal
  have hlocal : ∀ S ∈ D,
      (eLpNorm (fun x => HilbertVec.ofVec
        (V.toField x - ScalarOverlap.cubeAverageVec S V.toField))
        q.exponent (ScalarOverlap.normalizedCubeMeasure S)) ^ q.exponent.toReal ≤
        (C ^ q.exponent.toReal *
          (ENNReal.ofReal (overlapCubeScaleFactor S)) ^ q.exponent.toReal) *
        ∫⁻ x, g x ∂ScalarOverlap.normalizedCubeMeasure S := by
    intro S hS
    have hS' : S ∈ ScalarOverlap.centersAtDepth Q j := by simpa [D] using hS
    have hres : AEStronglyMeasurable
        (fun x => HilbertVec.ofVec
          (V.toField x - ScalarOverlap.cubeAverageVec S V.toField))
        (ScalarOverlap.normalizedCubeMeasure S) := by
      simpa only [WithLp.toLp_sub] using
        (aestronglyMeasurable_overlap_of_parent hS'
          V.euclideanMemLp.aestronglyMeasurable).fun_sub
          (aestronglyMeasurable_const
            (b := HilbertVec.ofVec (ScalarOverlap.cubeAverageVec S V.toField)))
    have hjac := aestronglyMeasurable_overlap_of_parent hS'
      V.jacobianHilbertMemLp.aestronglyMeasurable
    have hpow := ENNReal.rpow_le_rpow (hC Q j S hS' V)
      (show 0 ≤ q.exponent.toReal from ENNReal.toReal_nonneg)
    rw [ENNReal.mul_rpow_of_nonneg _ _ ENNReal.toReal_nonneg,
      ENNReal.mul_rpow_of_nonneg _ _ ENNReal.toReal_nonneg,
      eLpNorm_rpow_eq_lintegral_enorm _ _ _ hres,
      eLpNorm_rpow_eq_lintegral_enorm _ _ _ hjac] at hpow
    calc
      (eLpNorm (fun x => HilbertVec.ofVec
          (V.toField x - ScalarOverlap.cubeAverageVec S V.toField))
          q.exponent (ScalarOverlap.normalizedCubeMeasure S)) ^ q.exponent.toReal =
          ∫⁻ x, ‖HilbertVec.ofVec
            (V.toField x - ScalarOverlap.cubeAverageVec S V.toField)‖ₑ ^
              q.exponent.toReal ∂ScalarOverlap.normalizedCubeMeasure S :=
            eLpNorm_rpow_eq_lintegral_enorm q _ _ hres
      _ ≤ C ^ q.exponent.toReal *
          (ENNReal.ofReal (overlapCubeScaleFactor S)) ^ q.exponent.toReal *
          ∫⁻ x, ‖HilbertMat.ofMat (V.jacobian x)‖ₑ ^ q.exponent.toReal ∂
            ScalarOverlap.normalizedCubeMeasure S := hpow
      _ = _ := by rfl
  have hscale : ∀ S ∈ D,
      overlapCubeScaleFactor S = ℓ := by
    intro S hS
    simpa [D, ℓ] using
      overlapCubeScaleFactor_eq_cubeScaleFactor_div_pow_of_mem_overlapCentersAtDepth
        (Q := Q) (j := j) hS
  have hassembly :
      ((D.card : ℝ≥0∞)⁻¹) *
        D.sum (fun S => ∫⁻ x, g x ∂ScalarOverlap.normalizedCubeMeasure S) ≤
      (3 ^ d : ℝ≥0∞) * ∫⁻ x, g x ∂normalizedCubeMeasure Q := by
    simpa [D, g] using!
      overlapCentersAtDepth_average_lintegral_normalizedOverlapCubeMeasure_le Q j
        (aemeasurable_jacobian_enorm_rpow_parent q V)
        (fun S hS => aemeasurable_jacobian_enorm_rpow_overlap q hS V)
  rw [cubeEuclideanPositiveBesovOverlapDepthENorm_rpow]
  calc
    ((D.card : ℝ≥0∞)⁻¹) * D.attach.sum (fun S =>
        (eLpNorm (fun x => HilbertVec.ofVec
          (V.toField x - ScalarOverlap.cubeAverageVec S.val V.toField))
          q.exponent (ScalarOverlap.normalizedCubeMeasure S.val)) ^ q.exponent.toReal) ≤
        ((D.card : ℝ≥0∞)⁻¹) * D.sum (fun S =>
          (C ^ q.exponent.toReal * (ENNReal.ofReal ℓ) ^ q.exponent.toReal) *
            ∫⁻ x, g x ∂ScalarOverlap.normalizedCubeMeasure S) := by
          apply mul_le_mul_right
          calc
            D.attach.sum (fun S =>
                (eLpNorm (fun x => HilbertVec.ofVec
                  (V.toField x - ScalarOverlap.cubeAverageVec S.val V.toField))
                  q.exponent (ScalarOverlap.normalizedCubeMeasure S.val)) ^
                  q.exponent.toReal) ≤
                D.attach.sum (fun S =>
                  (C ^ q.exponent.toReal * (ENNReal.ofReal ℓ) ^ q.exponent.toReal) *
                    ∫⁻ x, g x ∂ScalarOverlap.normalizedCubeMeasure S.val) := by
                  exact Finset.sum_le_sum fun S hS => by
                    rw [← hscale S.val S.property]
                    exact hlocal S.val S.property
            _ = D.sum (fun S =>
                (C ^ q.exponent.toReal * (ENNReal.ofReal ℓ) ^ q.exponent.toReal) *
                  ∫⁻ x, g x ∂ScalarOverlap.normalizedCubeMeasure S) := by
                  simpa using (Finset.sum_attach D (fun S =>
                    (C ^ q.exponent.toReal * (ENNReal.ofReal ℓ) ^ q.exponent.toReal) *
                      ∫⁻ x, g x ∂ScalarOverlap.normalizedCubeMeasure S))
    _ = (C ^ q.exponent.toReal * (ENNReal.ofReal ℓ) ^ q.exponent.toReal) *
        (((D.card : ℝ≥0∞)⁻¹) *
          D.sum (fun S => ∫⁻ x, g x ∂ScalarOverlap.normalizedCubeMeasure S)) := by
          rw [← Finset.mul_sum]
          ac_rfl
    _ ≤ (C ^ q.exponent.toReal * (ENNReal.ofReal ℓ) ^ q.exponent.toReal) *
        ((3 ^ d : ℝ≥0∞) * ∫⁻ x, g x ∂normalizedCubeMeasure Q) := by
          exact mul_le_mul_right hassembly _
    _ = (C ^ q.exponent.toReal * (3 ^ d : ℝ≥0∞)) *
        (ENNReal.ofReal ℓ) ^ q.exponent.toReal *
        (eLpNorm (fun x => HilbertMat.ofMat (V.jacobian x))
          q.exponent (normalizedCubeMeasure Q)) ^ q.exponent.toReal := by
          rw [eLpNorm_rpow_eq_lintegral_enorm _ _ _
            V.jacobianHilbertMemLp.aestronglyMeasurable]
          ring
    _ = _ := by rfl

end

end HCPolySupport
