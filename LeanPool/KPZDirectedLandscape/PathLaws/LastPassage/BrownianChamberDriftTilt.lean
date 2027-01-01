/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianChamberSemigroup
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianOrderedBridgeInteriorDensityAux
public import LeanPool.KPZDirectedLandscape.PathLaws.Brownian.BridgeDisintegrationAux
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Tactic

/-! # Finite-horizon Brownian drift tilt -/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace PathLaws

private theorem gaussianReal_drift_tilt (m a : ℝ) (v : ℝ≥0) :
    (gaussianReal m v).withDensity
      (fun z => ENNReal.ofReal (Real.exp (a * (z - m) - a ^ 2 * (v : ℝ) / 2))) =
    gaussianReal (m + a * (v : ℝ)) v := by
  -- Treat the degenerate Gaussian as a point mass.
  by_cases hv : v = 0
  · subst v
    simp only [gaussianReal_zero_var, NNReal.coe_zero, mul_zero, add_zero, zero_div, sub_zero]
    have h : (fun z : ℝ => ENNReal.ofReal (Real.exp (a * (z - m)))) =ᵐ[Measure.dirac m]
        (1 : ℝ → ℝ≥0∞) := by
      simp [Filter.EventuallyEq, ae_dirac_eq]
    exact (withDensity_congr_ae h).trans withDensity_one
  -- Complete the square in the positive-variance Gaussian density.
  have hv' : (v : ℝ) ≠ 0 := by exact_mod_cast hv
  rw [gaussianReal_of_var_ne_zero _ hv, gaussianReal_of_var_ne_zero _ hv,
    ← withDensity_mul _ (measurable_gaussianPDF m v) (by fun_prop)]
  congr 1
  funext z
  rw [Pi.mul_apply, gaussianPDF, gaussianPDF, ← ENNReal.ofReal_mul
    (gaussianPDFReal_nonneg m v z)]
  congr 1
  unfold gaussianPDFReal
  rw [mul_assoc, ← Real.exp_add]
  congr 2
  field_simp
  ring

local notation "Paths" => C(ℝ≥0, ℝ)
local notation "Seg[" T "]" => C(Set.Icc (0 : ℝ) (T : ℝ), ℝ)

private theorem drift_map_density {Ω D : Type*} [MeasurableSpace Ω] [MeasurableSpace D]
    (P : Measure Ω) (f : Ω → D) (hf : Measurable f) (r : D → ℝ≥0∞) (hr : Measurable r) :
    (P.withDensity (fun w => r (f w))).map f = (P.map f).withDensity r := by
  -- Test both measures against arbitrary nonnegative measurable functions.
  apply Measure.ext_of_lintegral
  intro g hg
  rw [lintegral_map hg hf, lintegral_withDensity_eq_lintegral_mul P (f := fun w => r (f w)) (g
    := fun w => g (f w))
    (hr.comp hf) (hg.comp hf)]
  simp only [Pi.mul_apply]
  rw [← lintegral_map (f := fun d => r d * g d) (hr.mul hg) hf,
    lintegral_withDensity_eq_lintegral_mul _ hr hg]
  rfl

private theorem brownianSegment_drift_tilt (W : ProbabilityMeasure Paths)
    (hW : IsBrownianReal (fun u w => w u) (W : Measure Paths))
    (T : ℝ≥0) (hT : (0 : ℝ) < T) (x a : ℝ) :
    let shift : Seg[T] → Seg[T] := fun p => p +
      ⟨fun s => a * s.val, continuous_const.mul continuous_subtypeVal⟩
    let zT : Set.Icc (0 : ℝ) (T : ℝ) := ⟨T, T.val_nonneg, le_rfl⟩
    ((W : Measure Paths).map (brownianSegment T x)).map shift =
      ((W : Measure Paths).map (brownianSegment T x)).withDensity
        (fun p => ENNReal.ofReal (Real.exp (a * (p zT - x) - a ^ 2 * (T : ℝ) / 2))) := by
  intro shift zT
  let B : ℝ × Paths → Seg[T] := fun p => brownianBridgePath hT x p.1 p.2
  let r : ℝ → ℝ≥0∞ := fun z =>
    ENNReal.ofReal (Real.exp (a * (z - x) - a ^ 2 * (T : ℝ) / 2))
  have hB : Measurable B := measurable_bridge_joint hT x
  have hshift : Measurable shift := by dsimp [shift]; fun_prop
  have hr : Measurable r := by dsimp [r]; fun_prop
  -- The bridge has terminal value equal to its endpoint parameter.
  have hend (p : ℝ × Paths) : B p zT = p.1 := by
    have ht : (T : ℝ) ≠ 0 := ne_of_gt hT
    simp only [B, brownianBridgePath, ContinuousMap.coe_mk, zT, sub_zero, div_self ht,
      one_mul]
    change p.2 T - p.2 T + x + (p.1 - x) = p.1
    ring
  -- Adding a linear drift shifts only the bridge endpoint parameter.
  have hshiftB : shift ∘ B = B ∘ Prod.map (fun z => z + a * (T : ℝ)) id := by
    funext p
    ext u
    change (B p) u + a * u.val = B (p.1 + a * (T : ℝ), p.2) u
    simp only [B, brownianBridgePath, ContinuousMap.coe_mk, sub_zero]
    have ht : (T : ℝ) ≠ 0 := ne_of_gt hT
    field_simp
    ring
  -- Disintegrate the segment and tilt the Gaussian endpoint.
  have hsegment : (W : Measure Paths).map (brownianSegment T x) =
      ((gaussianReal x T).prod (W : Measure Paths)).map B := by
    simpa only [BridgeOccupationAux.scaledPathLaw_one, one_mul] using
      map_segment_eq_bridge_product W hW 1 T hT x
  rw [hsegment, Measure.map_map hshift hB, hshiftB, ← Measure.map_map hB (by fun_prop)]
  rw [← Measure.map_prod_map _ _ (by fun_prop) measurable_id,
    Measure.map_id, gaussianReal_map_add_const, ← gaussianReal_drift_tilt,
    prod_withDensity_left hr]
  -- Transfer the endpoint weight back to the path law.
  have hm : (fun p : ℝ × Paths => r p.1) = fun p => r (B p zT) := by
    funext p
    rw [hend]
  rw [hm]
  exact drift_map_density _ B hB (fun p => r (p zT))
    (hr.comp (ContinuousMap.measurable_eval zT))

/-- The independent compact Brownian path law under coordinate drifts, by
`brownianChamberPathsKernel_apply` and the scalar Brownian bridge disintegration. -/
theorem brownianChamberPathsKernel_map_drift {n : ℕ} (T : ℝ≥0)
    (hT : (0 : ℝ) < T) (x ξ : Fin n → ℝ) :
    (brownianChamberPathsKernel n T x).map
      (fun p i => p i + ⟨fun s => ξ i * s.val, continuous_const.mul continuous_subtypeVal⟩) =
    (brownianChamberPathsKernel n T x).withDensity
      (fun p => ENNReal.ofReal (Real.exp (∑ i, (ξ i *
        (p i ⟨T, T.val_nonneg, le_rfl⟩ - x i) - ξ i ^ 2 * (T : ℝ) / 2)))) := by
  classical
  -- The product kernel transforms coordinatewise under the drift shifts.
  rw [brownianChamberPathsKernel_apply]
  have hmap := Measure.pi_map_pi (μ := fun i : Fin n =>
    (DL.standardWienerPathLaw : Measure Paths).map (brownianChamberPath T (x i)))
    (f := fun i (p : Seg[T]) => p +
      ⟨fun s => ξ i * s.val, continuous_const.mul continuous_subtypeVal⟩)
    (fun i => by fun_prop)
  rw [hmap]
  have hs (i : Fin n) :
      ((DL.standardWienerPathLaw : Measure Paths).map (brownianChamberPath T (x i))).map
        (fun p => p + ⟨fun s => ξ i * s.val, continuous_const.mul continuous_subtypeVal⟩) =
      ((DL.standardWienerPathLaw : Measure Paths).map (brownianChamberPath T (x i))).withDensity
        (fun p => ENNReal.ofReal (Real.exp (ξ i * (p ⟨T, T.val_nonneg, le_rfl⟩ - x i) -
          ξ i ^ 2 * (T : ℝ) / 2))) := by
    -- The chamber coordinate is the standard shifted Brownian segment.
    have heq : brownianChamberPath T (x i) = brownianSegment T (x i) := by
      funext w
      ext s
      rfl
    rw [heq]
    exact brownianSegment_drift_tilt DL.standardWienerPathLaw
      DL.standardWienerPathLaw_isBrownian T hT (x i) (ξ i)
  simp_rw [hs]
  -- Independence multiplies the scalar densities; exponentials turn the product into a sum.
  rw [DL.pi_withDensity_coordinates _ _ (fun i => by
    have he : Measurable (fun p : Seg[T] => p ⟨T, T.val_nonneg, le_rfl⟩) :=
        ContinuousMap.measurable_eval
      (⟨T, T.val_nonneg, le_rfl⟩ : Set.Icc (0 : ℝ) (T : ℝ))
    exact Real.measurable_exp.comp ((measurable_const.mul (he.sub measurable_const)).sub
      measurable_const))]
  congr 1
  funext p
  rw [Real.exp_sum, ENNReal.ofReal_prod_of_nonneg]
  intro i hi
  exact Real.exp_nonneg _

end PathLaws
