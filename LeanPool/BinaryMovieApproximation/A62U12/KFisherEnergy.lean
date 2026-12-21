/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.BinaryMovieApproximation.A62U12.IGrid
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! Derive the endpoint energy, not just the final grid-algebra implication.
All interval integrals here are actual Lebesgue integrals. -/

@[expose] public section
noncomputable section
namespace A62U12
open MeasureTheory Set
theorem interval_energy {a b : ℝ} (hab : a < b) (z d : ℝ → ℝ)
    (hd : ContinuousOn d (uIcc a b))
    (hz : ∀ t ∈ uIcc a b, HasDerivAt z (d t) t) :
    (z b - z a)^2 ≤ (b-a)*(∫ t in a..b, (d t)^2) := by
  let m := (z b-z a)/(b-a)
  have hv : IntervalIntegrable (fun t => d t^2) volume a b := (hd.pow 2).intervalIntegrable
  have hl : IntervalIntegrable (fun t => (2*m)*d t) volume a b := hd.intervalIntegrable.const_mul _
  have h := intervalIntegral.integral_mono_on hab.le hl
    (hv.add (intervalIntegrable_const (c:=m^2))) (fun t _ => by
      nlinarith [sq_nonneg (d t-m)])
  rw [intervalIntegral.integral_const_mul] at h
  change _ ≤ ∫ t in a..b, d t^2 + m^2 at h
  rw [intervalIntegral.integral_add hv intervalIntegrable_const,intervalIntegral.integral_const,
      smul_eq_mul, intervalIntegral.integral_eq_sub_of_hasDerivAt hz hd.intervalIntegrable] at h
  dsimp [m] at h
  have hpos : 0 < b-a := sub_pos.mpr hab
  field_simp [hpos.ne'] at h
  nlinarith [mul_pos hpos (show 0 < b-a by linarith)]

/-- Square-root slope computed from the density `f` and its supplied derivative `d`. -/
def rootSlope (f d : ℝ → ℝ) (t : ℝ) := (f t+t*d t)/(2*Real.sqrt (t*f t))
/-- Squared score numerator divided by density, evaluated at time `t`. -/
def scoreEnergy (f d : ℝ → ℝ) (t : ℝ) := (f t+t*d t)^2/(f t)

theorem rootSlope_deriv (f d : ℝ → ℝ) {t : ℝ} (ht : 0 < t) (hf : 0 < f t)
    (hd : HasDerivAt f (d t) t) :
    HasDerivAt (fun x => Real.sqrt (x*f x)) (rootSlope f d t) t := by
  have h := ((hasDerivAt_id t).mul hd).sqrt (show (id t)*f t ≠ 0 from (mul_pos ht hf).ne')
  convert h using 1 <;> simp [rootSlope,div_eq_mul_inv,id_eq]

theorem scoreEnergy_eq (f d : ℝ → ℝ) {t : ℝ} (ht : 0 < t) (hf : 0 < f t) :
    scoreEnergy f d t = 4*t*(rootSlope f d t)^2 := by
  unfold scoreEnergy rootSlope
  have hh := Real.sq_sqrt (mul_pos ht hf).le
  have hpos := Real.sqrt_pos.mpr (mul_pos ht hf)
  field_simp; rw [Real.sq_sqrt (mul_pos hf ht).le]; ring

theorem local_fisher_lower (f d : ℝ → ℝ) {a b : ℝ} (ha : 0 < a) (hab : a < b)
    (hpos : ∀ t ∈ uIcc a b, 0 < f t) (hd : ∀ t ∈ uIcc a b, HasDerivAt f (d t) t)
    (hc : ContinuousOn d (uIcc a b)) :
    4*a*(Real.sqrt (b*f b)-Real.sqrt (a*f a))^2 ≤
      (b-a)*(∫ t in a..b, scoreEnergy f d t) := by
  have hs : ContinuousOn f (uIcc a b) := fun t ht => (hd t ht).continuousAt.continuousWithinAt
  have ht (t : ℝ) (h : t ∈ uIcc a b) : 0 < t := ha.trans_le ((uIcc_of_le hab.le ▸ h).1)
  have hj : ContinuousOn (rootSlope f d) (uIcc a b) :=
    (hs.add (continuousOn_id.mul hc)).div (continuousOn_const.mul ((continuousOn_id.mul hs).sqrt))
      (fun t h => mul_ne_zero (by norm_num) (Real.sqrt_pos.mpr (mul_pos (ht t h) (hpos t h))).ne')
  have hg : ContinuousOn (scoreEnergy f d) (uIcc a b) :=
    ((hs.add (continuousOn_id.mul hc)).pow 2).div hs fun t h => (hpos t h).ne'
  have he := interval_energy hab _ _ hj (fun t h => rootSlope_deriv f d (ht t h) (hpos t h)
    (hd t h))
  have hi := intervalIntegral.integral_mono_on (μ:=volume) hab.le
    ((hj.pow 2).intervalIntegrable.const_mul (4*a)) (hg.intervalIntegrable) (fun t h => by
      have hv : t ∈ uIcc a b := uIcc_of_le hab.le ▸ h
      rw [scoreEnergy_eq _ _ (ht t hv) (hpos t hv)]
      exact mul_le_mul_of_nonneg_right (by linarith [h.1]) (sq_nonneg _))
  rw [intervalIntegral.integral_const_mul] at hi
  change 4*a*(∫ t in a..b, (rootSlope f d t)^2) ≤ ∫ t in a..b, scoreEnergy f d t at hi
  nlinarith [mul_le_mul_of_nonneg_left he (show 0 ≤ 4*a by positivity),
    mul_le_mul_of_nonneg_left hi (sub_nonneg.mpr hab.le)]
end A62U12
