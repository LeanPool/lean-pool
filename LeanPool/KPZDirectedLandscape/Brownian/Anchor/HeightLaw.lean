/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.Brownian.Grid.Gaussian
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.Typeclasses.SFinite

/-! Lebesgue anchoring on a finite Brownian grid and its one-coordinate marginals. -/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace KPZDirectedLandscape.Brownian

/-- Diffusion-two grid heights obtained from an independent Lebesgue anchor height. -/
@[expose] noncomputable def gridLebesgue (a : ℝ) (J : Finset ℝ) : Measure (J → ℝ) :=
  (volume.prod (gridGaussian 2 a J)).map
    (fun p : ℝ × (J → ℝ) => gridHeights a 0 p.1 J p.2)

theorem measurable_gridHeights_joint (a : ℝ) (J : Finset ℝ) :
    Measurable (fun p : ℝ × (J → ℝ) => gridHeights a 0 p.1 J p.2) := by
  refine Measurable.of_eval fun x => ?_
  have h : Measurable (fun w : J → ℝ => gridBrownian a J w x) := by
    have hm : Measurable (fun w => gridHeights a 0 0 J w x) :=
      (measurable_pi_apply x).comp (measurable_gridHeights a 0 0 J)
    simpa only [gridHeights, zero_add, zero_mul, add_zero] using hm
  have hm : Measurable (fun p : ℝ × (J → ℝ) => p.1 + gridBrownian a J p.2 x) :=
    measurable_fst.add (h.comp measurable_snd)
  simpa only [gridHeights, zero_mul, add_zero] using hm

private theorem gridLebesgue_map_eval (a : ℝ) (J : Finset ℝ) (x : J) :
    (gridLebesgue a J).map (fun h => h x) = volume := by
  let μ := gridGaussian 2 a J
  let ν : Measure ℝ := volume
  let H (p : ℝ × (J → ℝ)) := gridHeights a 0 p.1 J p.2 x
  have : IsProbabilityMeasure μ :=
    inferInstanceAs (IsProbabilityMeasure (Measure.pi fun j : J =>
      gaussianReal 0 (gridIncrementVariance 2 a J j)))
  have hH : Measurable H := (measurable_pi_apply x).comp (measurable_gridHeights_joint a J)
  ext S hS
  change (((ν.prod μ).map (fun p : ℝ × (J → ℝ) => gridHeights a 0 p.1 J p.2)).map
    (fun h => h x)) S = ν S
  rw [Measure.map_map (measurable_pi_apply x) (measurable_gridHeights_joint a J)]
  change ((ν.prod μ).map H) S = ν S
  let f : ℝ → ℝ≥0∞ := S.indicator (fun _ => 1)
  have hf : Measurable f := measurable_const.indicator hS
  calc
    ((ν.prod μ).map H) S = ∫⁻ y, f y ∂((ν.prod μ).map H) :=
      (lintegral_indicator_one hS).symm
    _ = ∫⁻ w, ∫⁻ z, f (H (z, w)) ∂ν ∂μ := by
      rw [lintegral_map hf hH]
      exact lintegral_prod_symm' (f ∘ H) (hf.comp hH)
    _ = ν S := ?_

  have hinner (w : J → ℝ) : (∫⁻ z, f (H (z, w)) ∂ν) = ν S := by
    have htr := (measurePreserving_add_right ν (gridBrownian a J w x)).lintegral_comp hf
    calc
      (∫⁻ z, f (H (z, w)) ∂ν) = ∫⁻ y, f y ∂ν := by
        simpa only [H, gridHeights, zero_mul, add_zero] using htr
      _ = ν S := lintegral_indicator_one hS
  simp only [hinner, lintegral_const, measure_univ, mul_one]

theorem sigmaFinite_gridLebesgue (a : ℝ) {J : Finset ℝ} (hJ : J.Nonempty) :
    SigmaFinite (gridLebesgue a J) := by
  obtain ⟨x, hx⟩ := hJ
  let e (w : J → ℝ) := w ⟨x, hx⟩
  let B (n : ℕ) := e ⁻¹' Icc (-(n : ℝ)) n
  have he : Measurable e := measurable_pi_apply _
  apply Measure.sigmaFinite_of_countable (countable_range B)
  · rintro _ ⟨n, rfl⟩
    change gridLebesgue a J (e ⁻¹' Icc (-(n : ℝ)) n) < ∞
    rw [← Measure.map_apply he measurableSet_Icc, gridLebesgue_map_eval, Real.volume_Icc]
    exact ENNReal.ofReal_lt_top
  · rw [sUnion_range]
    apply eq_univ_of_forall
    intro w
    obtain ⟨n, hn⟩ := exists_nat_ge |e w|
    exact mem_iUnion.mpr ⟨n, abs_le.mp hn⟩

end KPZDirectedLandscape.Brownian
