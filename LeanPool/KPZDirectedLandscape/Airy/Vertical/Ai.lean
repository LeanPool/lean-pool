/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.Airy.Vertical.LineIndependence
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# The real Airy function from vertical lines

Reflection of the integration parameter conjugates the integrand. The vertical
integral is therefore real, and the unit line defines its value on every
positive vertical line.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped BigOperators ComplexConjugate ENNReal Topology

namespace KPZDirectedLandscape.Airy

private theorem airy_vertical_integrand_neg (a : Ioi (0 : ℝ)) (x t : ℝ) :
    airyVerticalIntegrand a x (-t) = conj (airyVerticalIntegrand a x t) := by
  unfold airyVerticalIntegrand
  simp only [map_div₀, ← Complex.exp_conj, map_sub, map_pow, map_ofNat, map_mul, map_add,
    Complex.conj_ofReal, Complex.conj_I, mul_neg, Complex.ofReal_neg, neg_mul]

private theorem airy_vertical_integral_conj (a : Ioi (0 : ℝ)) (x : ℝ) :
    conj (∫ t, airyVerticalIntegrand a x t) = ∫ t, airyVerticalIntegrand a x t := by
  rw [← integral_conj]
  simp_rw [← airy_vertical_integrand_neg]
  exact (Measure.measurePreserving_neg (volume : Measure ℝ)).integral_comp
    (Homeomorph.neg ℝ).measurableEmbedding (airyVerticalIntegrand a x)

/-- The Airy function on the real axis, evaluated on the line with real part one. -/
noncomputable def airyAi (x : ℝ) : ℝ :=
  (∫ t, airyVerticalIntegrand ⟨1, zero_lt_one⟩ x t).re

theorem airyAi_vertical (a : Ioi (0 : ℝ)) (x : ℝ) :
    (∫ t, airyVerticalIntegrand a x t) = (airyAi x : ℂ) := by
  rw [airy_vertical_integral_eq a ⟨1, zero_lt_one⟩ x]
  exact (Complex.conj_eq_iff_re.mp (airy_vertical_integral_conj ⟨1, zero_lt_one⟩ x)).symm

end KPZDirectedLandscape.Airy
