/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.Identification.Geodesics.Regular
public import LeanPool.KPZDirectedLandscape.Identification.Frozen.Defs.DovFieldLaw
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.DL.Headline.IsDirectedLandscapeLaw

import LeanPool.KPZDirectedLandscape.Identification.LandscapeFacts.Shape
import LeanPool.KPZDirectedLandscape.Identification.Transport.Slab
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# The directed landscape is composed and parabolic

Almost every sample of the Dauvergne–Ortmann–Virág landscape satisfies `IsComposedParabolic`:
attained metric composition is clause III of DOV Definition 10.1 (arXiv:1812.00309v7), and the
linearly growing error in the parabolic shape follows from the shape theorem, DOV Corollary 10.7
(`landscape_shape_theorem`), by `log u ≤ 4 u^{1/4}`.
-/

public section

open MeasureTheory Set

namespace KPZIdentification.Geodesics

open KPZDirectedLandscape PathLaws.DL PathLaws.DL.Draft KPZIdentification.LandscapeFacts
  KPZIdentification.Transport

/-- The error of the shape theorem grows at most linearly in `A = 2 + ‖u‖`. -/
private theorem shape_error_le {d A : ℝ} (hd : 0 < d) (hA : 2 ≤ A) (hdA : d ≤ 2 * A) :
    d ^ ((1 : ℝ) / 3) * (Real.log (2 * A / d)) ^ ((4 : ℝ) / 3) * (Real.log A) ^ ((2 : ℝ) / 3) ≤
      32 * A := by
  have hA0 : 0 < A := by linarith
  have hu : 1 ≤ 2 * A / d := (one_le_div hd).2 hdA
  have hu0 : 0 < 2 * A / d := zero_lt_one.trans_le hu
  have hlog : 0 ≤ Real.log (2 * A / d) := Real.log_nonneg hu
  have h1 : Real.log (2 * A / d) ≤ 4 * (2 * A / d) ^ ((1 : ℝ) / 4) := by
    have := Real.log_le_rpow_div hu0.le (by norm_num : (0 : ℝ) < 1 / 4)
    linarith
  have h2 : (Real.log (2 * A / d)) ^ ((4 : ℝ) / 3) ≤
      (4 : ℝ) ^ ((4 : ℝ) / 3) * (2 * A / d) ^ ((1 : ℝ) / 3) := by
    refine (Real.rpow_le_rpow hlog h1 (by norm_num)).trans (le_of_eq ?_)
    rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul hu0.le]
    norm_num
  have h3 : (4 : ℝ) ^ ((4 : ℝ) / 3) ≤ 16 := by
    calc (4 : ℝ) ^ ((4 : ℝ) / 3) ≤ (4 : ℝ) ^ (2 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      _ = 16 := by norm_num
  have h4 : d ^ ((1 : ℝ) / 3) * (2 * A / d) ^ ((1 : ℝ) / 3) = (2 * A) ^ ((1 : ℝ) / 3) := by
    rw [← Real.mul_rpow hd.le hu0.le, mul_div_cancel₀ _ hd.ne']
  have h5 : (2 * A) ^ ((1 : ℝ) / 3) ≤ 2 * A ^ ((1 : ℝ) / 3) := by
    rw [Real.mul_rpow (by norm_num) hA0.le]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    calc (2 : ℝ) ^ ((1 : ℝ) / 3) ≤ (2 : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      _ = 2 := Real.rpow_one 2
  have h6 : (Real.log A) ^ ((2 : ℝ) / 3) ≤ A ^ ((2 : ℝ) / 3) :=
    Real.rpow_le_rpow (Real.log_nonneg (by linarith)) (Real.log_le_self hA0.le) (by norm_num)
  have h7 : A ^ ((1 : ℝ) / 3) * A ^ ((2 : ℝ) / 3) = A := by
    rw [← Real.rpow_add hA0]
    norm_num
  have h8 : d ^ ((1 : ℝ) / 3) * (Real.log (2 * A / d)) ^ ((4 : ℝ) / 3) ≤
      32 * A ^ ((1 : ℝ) / 3) := by
    calc d ^ ((1 : ℝ) / 3) * (Real.log (2 * A / d)) ^ ((4 : ℝ) / 3)
        ≤ d ^ ((1 : ℝ) / 3) * ((4 : ℝ) ^ ((4 : ℝ) / 3) * (2 * A / d) ^ ((1 : ℝ) / 3)) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = (4 : ℝ) ^ ((4 : ℝ) / 3) * (2 * A) ^ ((1 : ℝ) / 3) := by rw [← h4]; ring
      _ ≤ 16 * (2 * A ^ ((1 : ℝ) / 3)) :=
          mul_le_mul h3 h5 (by positivity) (by norm_num)
      _ = 32 * A ^ ((1 : ℝ) / 3) := by ring
  calc _ ≤ 32 * A ^ ((1 : ℝ) / 3) * A ^ ((2 : ℝ) / 3) :=
        mul_le_mul h8 h6 (Real.rpow_nonneg (Real.log_nonneg (by linarith)) _) (by positivity)
    _ = 32 * A := by rw [mul_assoc, h7]

private theorem sqrt_sum_le (x y s t : ℝ) :
    Real.sqrt (x ^ 2 + y ^ 2 + s ^ 2 + t ^ 2) ≤ |x| + |y| + |s| + |t| := by
  rw [Real.sqrt_le_left (by positivity)]
  have := mul_nonneg (abs_nonneg x) (abs_nonneg y)
  have := mul_nonneg (abs_nonneg x) (abs_nonneg s)
  have := mul_nonneg (abs_nonneg x) (abs_nonneg t)
  have := mul_nonneg (abs_nonneg y) (abs_nonneg s)
  have := mul_nonneg (abs_nonneg y) (abs_nonneg t)
  have := mul_nonneg (abs_nonneg s) (abs_nonneg t)
  nlinarith [sq_abs x, sq_abs y, sq_abs s, sq_abs t]

/-- Almost every sample of the directed landscape is composed and parabolic. -/
theorem ae_isComposedParabolic {P : ProbabilityMeasure C(DirectedLandscapeDomain, ℝ)}
    (hP : IsDirectedLandscapeLaw P) :
    ∀ᵐ K ∂(dovFieldLaw P : Measure Field), IsComposedParabolic K := by
  rw [ae_dovFieldLaw_iff]
  obtain ⟨_, _, -, -, R, -, hR0, -, hshape⟩ := landscape_shape_theorem hP
  obtain ⟨_, _, hσP⟩ := id hP
  filter_upwards [hσP.2.2, hshape] with g hcomp hg
  refine ⟨fun hsr hrt x y z => (hcomp x y _ _ _ hsr hrt).1 z, fun hsr hrt x y => ?_, fun T => ?_⟩
  · obtain ⟨z, hz⟩ := (hcomp x y _ _ _ hsr hrt).2
    exact ⟨z, hz.symm⟩
  · refine ⟨R g * (32 * (2 + 2 * max T 0)),
      mul_nonneg (hR0 g) (by have := le_max_right T 0; positivity), fun s t h hs ht x y => ?_⟩
    have hb := hg (continuumMetricPoint x y s t h)
    have hsum : ∑ j, ((continuumMetricPoint x y s t h).val j) ^ 2 =
        x ^ 2 + y ^ 2 + s ^ 2 + t ^ 2 := Fin.sum_univ_four _
    rw [hsum] at hb
    change |g (continuumMetricPoint x y s t h) + (x - y) ^ 2 / (t - s)| ≤
      R g * (t - s) ^ ((1 : ℝ) / 3) *
        (Real.log (2 * (2 + Real.sqrt (x ^ 2 + y ^ 2 + s ^ 2 + t ^ 2)) / (t - s))) ^
          ((4 : ℝ) / 3) *
        (Real.log (2 + Real.sqrt (x ^ 2 + y ^ 2 + s ^ 2 + t ^ 2))) ^ ((2 : ℝ) / 3) at hb
    set n := Real.sqrt (x ^ 2 + y ^ 2 + s ^ 2 + t ^ 2) with hn
    have hn0 : 0 ≤ n := Real.sqrt_nonneg _
    have hsn : |s| ≤ n := Real.abs_le_sqrt (by nlinarith [sq_nonneg x, sq_nonneg y, sq_nonneg t])
    have htn : |t| ≤ n := Real.abs_le_sqrt (by nlinarith [sq_nonneg x, sq_nonneg y, sq_nonneg s])
    have herr := shape_error_le (d := t - s) (A := 2 + n) (sub_pos.2 h) (by linarith)
      (by linarith [neg_abs_le s, le_abs_self t])
    have hA : 2 + n ≤ (2 + 2 * max T 0) * (1 + |x| + |y|) := by
      have h1 := sqrt_sum_le x y s t
      have h2 := le_max_left T 0
      have h3 := mul_nonneg (le_max_right T 0) (add_nonneg (abs_nonneg x) (abs_nonneg y))
      nlinarith [abs_nonneg x, abs_nonneg y]
    change |g (continuumMetricPoint x y s t h) + (x - y) ^ 2 / (t - s)| ≤ _
    calc _ ≤ _ := hb
      _ = R g * ((t - s) ^ ((1 : ℝ) / 3) * (Real.log (2 * (2 + n) / (t - s))) ^ ((4 : ℝ) / 3) *
            (Real.log (2 + n)) ^ ((2 : ℝ) / 3)) := by ring
      _ ≤ R g * (32 * ((2 + 2 * max T 0) * (1 + |x| + |y|))) :=
          mul_le_mul_of_nonneg_left (herr.trans (by linarith)) (hR0 g)
      _ = _ := by ring

end KPZIdentification.Geodesics

end
