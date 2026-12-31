/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic

/-! The translated Mehler kernel in CXS61-09a Pass B, Proposition 6. -/

@[expose] public section

namespace C187.PassB.Mehler

open Real

noncomputable section

/-- Drift factor for one displacement coordinate. -/
def drift (ω t : ℝ) : ℝ := Real.exp (-ω * t)

/-- The difference of the two endpoint Gaussians has variance `2 * scale ω t`. -/
def scale (ω t : ℝ) : ℝ := (1 - Real.exp (-(2 * ω) * t)) / (2 * ω)

theorem drift_hasDerivAt (ω t : ℝ) :
    HasDerivAt (drift ω) (-ω * drift ω t) t := by
  unfold drift
  convert (hasDerivAt_id' t).const_mul (-ω) |>.exp using 1
  ring

theorem scale_pos {ω t : ℝ} (hω : 0 < ω) (ht : 0 < t) : 0 < scale ω t := by
  unfold scale
  apply div_pos _ (by positivity)
  rw [sub_pos, ← Real.exp_zero]
  exact Real.exp_lt_exp.mpr (mul_neg_of_neg_of_pos (neg_neg_of_pos (by positivity)) ht)

theorem scale_hasDerivAt {ω : ℝ} (hω : ω ≠ 0) (t : ℝ) :
    HasDerivAt (scale ω) ((drift ω t) ^ 2) t := by
  unfold scale drift
  have hexp := ((hasDerivAt_id' t).const_mul (-(2 * ω))).exp
  convert ((hasDerivAt_const t (1 : ℝ)).sub hexp).div_const (2 * ω) using 1
  simp only [mul_one, zero_sub]
  rw [← Real.exp_natCast_mul]
  norm_cast
  have harg : (2 : ℝ) * (-ω * t) = -(2 * ω) * t := by ring
  rw [harg]
  field_simp

/-- One axis of the Gaussian, written with its normalized variance-`2*s` prefactor. -/
def density (s q : ℝ) : ℝ :=
  (Real.exp (-(q ^ 2) / (4 * s)) / Real.sqrt s) / (2 * Real.sqrt Real.pi)

/-- The first Gaussian derivative after factoring out the Gaussian. -/
def slope (s q : ℝ) : ℝ := -q / (2 * s)

/-- The second Gaussian derivative after factoring out the Gaussian. -/
def curvature (s q : ℝ) : ℝ := (slope s q) ^ 2 - 1 / (2 * s)

private theorem density_hasDerivAt {s q : ℝ → ℝ} {s' q' t : ℝ}
    (hs : HasDerivAt s s' t) (hq : HasDerivAt q q' t) (hpos : 0 < s t) :
    HasDerivAt (fun x => density (s x) (q x))
      ((curvature (s t) (q t) * s' + slope (s t) (q t) * q') * density (s t) (q t)) t := by
  have hs0 := ne_of_gt hpos
  have hsqrt := ne_of_gt (Real.sqrt_pos.2 hpos)
  have hden : 4 * s t ≠ 0 := mul_ne_zero (by norm_num) hs0
  have hexp := (HasDerivAt.div (hq.pow 2).neg (hs.const_mul 4) hden).exp
  have hroot := hs.sqrt hs0
  have hcalc := (HasDerivAt.div hexp hroot hsqrt).div_const (2 * Real.sqrt Real.pi)
  convert hcalc using 1
  · rfl
  · unfold density curvature slope
    simp only [Pi.neg_apply, Pi.pow_apply, Pi.div_apply, Nat.cast_ofNat]
    generalize Real.exp (-(q t ^ 2) / (4 * s t)) = E
    have hsq := Real.sq_sqrt hpos.le
    generalize Real.sqrt (s t) = R at hsqrt hsq ⊢
    rw [← hsq]
    have hπ := ne_of_gt (Real.sqrt_pos.2 Real.pi_pos)
    field_simp
    ring

/-- One axis of the backwards Mehler kernel at starting coordinate `h` and endpoint `u`. -/
def axis (ω t h u : ℝ) : ℝ := density (scale ω t) (drift ω t * h - u)

private theorem offset_hasDerivAt (a h u : ℝ) :
    HasDerivAt (fun x => a * x - u) a h := by
  simpa only [one_mul, mul_one, sub_zero] using
    ((hasDerivAt_id' h).const_mul a).sub_const u

theorem axis_space_hasDerivAt {ω t : ℝ} (hω : 0 < ω) (ht : 0 < t) (h u : ℝ) :
    HasDerivAt (fun x => axis ω t x u)
      (slope (scale ω t) (drift ω t * h - u) * drift ω t * axis ω t h u) h := by
  simpa only [axis, mul_zero, zero_add] using
    density_hasDerivAt (hasDerivAt_const h (scale ω t))
      (offset_hasDerivAt (drift ω t) h u) (scale_pos hω ht)

theorem axis_space_second_hasDerivAt {ω t : ℝ} (hω : 0 < ω) (ht : 0 < t) (h u : ℝ) :
    HasDerivAt (deriv (fun x => axis ω t x u))
      (curvature (scale ω t) (drift ω t * h - u) * (drift ω t) ^ 2 * axis ω t h u) h := by
  have hd : deriv (fun x => axis ω t x u) =
      (fun x => slope (scale ω t) (drift ω t * x - u) * drift ω t * axis ω t x u) :=
    funext (fun x => (axis_space_hasDerivAt hω ht x u).deriv)
  rw [hd]
  have hlin := (((offset_hasDerivAt (drift ω t) h u).neg).div_const
    (2 * scale ω t)).mul_const (drift ω t)
  have hf := axis_space_hasDerivAt hω ht h u
  convert hlin.mul hf using 1
  · rfl
  · simp only [curvature, slope, Pi.neg_apply]
    ring

/-- The one-axis backwards Kolmogorov equation with diffusion coefficient one. -/
theorem axis_backward {ω t : ℝ} (hω : 0 < ω) (ht : 0 < t) (h u : ℝ) :
    HasDerivAt (fun τ => axis ω τ h u)
      (deriv (deriv (fun x => axis ω t x u)) h
        - ω * h * deriv (fun x => axis ω t x u) h) t := by
  rw [(axis_space_second_hasDerivAt hω ht h u).deriv, (axis_space_hasDerivAt hω ht h u).deriv]
  have hq := ((drift_hasDerivAt ω t).mul_const h).sub_const u
  unfold axis
  convert density_hasDerivAt (scale_hasDerivAt (ne_of_gt hω) t) hq (scale_pos hω ht) using 1
  ring

/-- Gaussian written in the manuscript, with both physical scale parameters. -/
def gaussian (sx sy qx qy : ℝ) : ℝ :=
  Real.exp (-(qx ^ 2) / (4 * sx) - qy ^ 2 / (4 * sy)) /
    (4 * Real.pi * Real.sqrt (sx * sy))

/-- The backwards kernel `Γ_t(A_t(h,z) - (u,v))`. -/
def kernel (ωx ωy t h z u v : ℝ) : ℝ :=
  axis ωx t h u * axis ωy t z v

theorem kernel_eq_gaussian {ωx ωy t : ℝ} (hx : 0 < ωx) (ht : 0 < t) (h z u v : ℝ) :
    kernel ωx ωy t h z u v =
      gaussian (scale ωx t) (scale ωy t)
        (drift ωx t * h - u) (drift ωy t * z - v) := by
  unfold kernel axis density gaussian
  rw [sub_eq_add_neg (_ / _) ((drift ωy t * z - v) ^ 2 / (4 * scale ωy t)), ← neg_div,
    Real.exp_add, Real.sqrt_mul (scale_pos hx ht).le, div_div, div_div, ← mul_div_mul_comm]
  congr 1
  calc
    _ = 4 * (Real.sqrt Real.pi) ^ 2 * (Real.sqrt (scale ωx t) * Real.sqrt (scale ωy t)) := by ring
    _ = _ := by rw [Real.sq_sqrt Real.pi_pos.le]

/-- `∂ₜ Γ_t(A_t(h,z)-(u,v)) = L_(h,z) Γ_t(A_t(h,z)-(u,v))`.
The two unit diffusion coefficients and both anisotropic drift factors are explicit. -/
theorem kernel_backward {ωx ωy t : ℝ} (hx : 0 < ωx) (hy : 0 < ωy) (ht : 0 < t)
    (h z u v : ℝ) :
    HasDerivAt (fun τ => kernel ωx ωy τ h z u v)
      (deriv (deriv (fun x => kernel ωx ωy t x z u v)) h
        + deriv (deriv (fun y => kernel ωx ωy t h y u v)) z
        - ωx * h * deriv (fun x => kernel ωx ωy t x z u v) h
        - ωy * z * deriv (fun y => kernel ωx ωy t h y u v) z) t := by
  unfold kernel
  simp only [deriv_mul_const_field', deriv_const_mul_field']
  convert (axis_backward hx ht h u).mul (axis_backward hy ht z v) using 1
  ring

end

end C187.PassB.Mehler
