/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/-
Adapted from gpartin/LeanMetricDerivation at commit
8b01b216ff3f9ea58f01e04bce61d60f05f3f103.
The upstream source is licensed under the MIT License and is used here under
the permission granted by that license.
-/

module

public import LeanPool.LatticeDiracDerivation.NativeVariation
public import LeanPool.LatticeDiracDerivation.Metric.Dispersion

/-! # Linear observations of two successive layers -/

@[expose] public section
namespace LeanMetric
open LeanGauge LeanDirac
noncomputable section


/-- A linear functional of two time layers in the co-rotating frame.
Its magnitude depends on the normalization of the row (U,V). -/
def score (a b z U V oldU oldV u v : ℂ) :=
  U * (a * z * u - star a * oldU) + V * (b * z * v - star b * oldV)

/-- The row is a left eigenvector of the time update. A nonzero score
therefore detects this phase even for initial data that are not modes. -/
theorem score_step (a b z U V A B C oldU oldV u v nextU nextV : ℂ)
    (hz : unit z)
    (hU : a * (z * U) = A * U + C * V - star a * (star z * U))
    (hV : b * (z * V) = B * V + C * U - star b * (star z * V))
    (hu : a * nextU = A * u + C * v - star a * oldU)
    (hv : b * nextV = B * v + C * u - star b * oldV) :
    score a b z U V u v nextU nextV = z * score a b z U V oldU oldV u v := by
  unfold unit at hz
  unfold score
  linear_combination z*U*hu + z*V*hv - z*u*hU - z*v*hV +
    (star a*U*u + star b*V*v)*hz

theorem unit_circle (x : ℝ) : unit (circle x) := by
  unfold unit
  apply Complex.ext <;> simp [circle, Complex.mul_re, Complex.mul_im]
  · nlinarith [Real.sin_sq_add_cos_sq x]
  · ring

/-- At the middle layer the lab amplitudes are u,v. At the preceding
layer they are q*u and s*v. Conversion to the rotating frame adds a,b. -/
theorem pure_scores (a b z U V q s u v : ℂ) (ha : unit a) (hb : unit b) :
    score a b z U V (a * (q * u)) 0 u 0 = U * u * (a * z - q) ∧
    score a b z U V 0 (b * (s * v)) 0 v = V * v * (b * z - s) := by
  unfold unit at ha hb
  unfold score
  constructor
  · linear_combination -U*q*u*ha
  · linear_combination -V*s*v*hb

/-- Both temporal signs of the vacuum circular profile have the same real part. -/
theorem light_detect (a b U V q u : ℂ) (x : ℝ) (ha : unit a) (hb : unit b)
    (ar : 0 ≤ a.re) (ai : 0 < a.im) (hx : 0 < x) (hpi : x < Real.pi)
    (fast : a.re ≤ q.re) (hU : U ≠ 0) (hu : u ≠ 0) :
    score a b (circle x) U V (a * (q * u)) 0 u 0 ≠ 0 := by
  rw [(pure_scores a b (circle x) U V q 0 u 0 ha hb).1]
  refine mul_ne_zero (mul_ne_zero hU hu) (sub_ne_zero.mpr ?_)
  intro e
  have h := congrArg Complex.re e
  simp only [circle, Complex.mul_re] at h
  nlinarith [mul_pos ai (Real.sin_pos_of_pos_of_lt_pi hx hpi),
    mul_le_mul_of_nonneg_left (Real.cos_le_one x) ar]

/-- The previous layer reconstructed from velocity -i E v has multiplier
1+i h E. Its modulus is greater than one if h E is nonzero. -/
theorem matter_detect (a b z U V v : ℂ) (w : ℝ) (ha : unit a) (hb : unit b)
    (hz : unit z) (hw : w ≠ 0) (hV : V ≠ 0) (hv : v ≠ 0) :
    score a b z U V 0 (b * ((1 + Complex.I * w) * v)) 0 v ≠ 0 := by
  rw [(pure_scores a b z U V 0 (1+Complex.I*w) 0 v ha hb).2]
  refine mul_ne_zero (mul_ne_zero hV hv) (sub_ne_zero.mpr ?_)
  intro e
  have h := congrArg Complex.normSq e
  rw [map_mul, norm_unit hb, norm_unit hz] at h
  simp [Complex.normSq_apply] at h
  aesop

/-- The response to a harmonic drive has the same denominator in both
diagonal entries. Nonzero coupling rules out cancellation at a root. -/
theorem no_cancellation (A B C : ℝ) (hc : C ≠ 0) (h : A * B - C ^ 2 = 0) :
    A ≠ 0 ∧ B ≠ 0 := by
  constructor <;> intro e <;> rw [e] at h <;> nlinarith [sq_pos_of_ne_zero hc]

end
end LeanMetric
