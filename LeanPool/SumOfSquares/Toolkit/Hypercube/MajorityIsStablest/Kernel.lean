/-
Copyright (c) 2026 Rares Buhai. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rares Buhai
-/

/-
Adapted for Lean Pool from raresbuhai/sos-lean at 13b34721bc0969efa46f814a7f72c2f7605da988.
Changes include module paths, imports, and proof or lint repairs where needed.
-/

module

public import LeanPool.SumOfSquares.Toolkit.Basic
public import LeanPool.SumOfSquares.Toolkit.Gaussian.Borell

/-!
# Borell's function: derivatives up to order four

Borell's function `J_t(x, y) = x y + ∫₀ᵗ φ_r(Φ⁻¹(x), Φ⁻¹(y)) dr` is
`SoS.Gaussian.Borell.kernel t x y` (`Toolkit/Gaussian/Borell.lean`), with its first and second
derivatives `kernelX`, `kernelXX`, `kernelXY`. Write `z = Φ⁻¹(x)`, `w = Φ⁻¹(y)`,
`σ = √(1 - t²)`, and `v = (w - t z)/σ`, so that `J_x = Φ(v)`,
`J_xx = -(t/σ) φ(v)/φ(z)`, and `J_xy = φ(v)/(σ φ(w))`. This file adds the derivatives of order
three and four used to bound finite differences of `J_t`:

* `J_xxx = -(t/σ) φ(v)/φ(z)² (z + t v/σ)` (`SoS.MIS.kernelXXX`),
* `J_xxxx = -(t/σ) φ(v)/φ(z)³ (1 + 2z² + 3 t z v/σ + t² (v² - 1)/σ²)` (`SoS.MIS.kernelXXXX`),
* `J_xxy = (t/σ²) v φ(v)/(φ(z) φ(w))` (`SoS.MIS.kernelXXY`),
* `J_xxyy = (t/σ²) φ(v)/(φ(z) φ(w)²) (w v + (1 - v²)/σ)` (`SoS.MIS.kernelXXYY`),
* `J_xxxy = (t/σ²) φ(v)/(φ(z)² φ(w)) (z v + t (v² - 1)/σ)` (`SoS.MIS.kernelXXXY`),

as derivatives in `x` at `x ∈ (0, 1)` and in `y` at `y ∈ (0, 1)` (`SoS.MIS.hasDerivAt_kernelXX_x`
and the like, by the chain rule with `(Φ⁻¹)' = 1/φ(Φ⁻¹)`), and the identity
`J_xx(x, y) J_xx(y, x) = t² J_xy(x, y)²` of the Hessian (`SoS.MIS.kernelXX_mul_kernelXX_swap`).
-/

@[expose] public section

namespace SoS

namespace MIS

open Set SoS.Gaussian.Borell

/-- `∂³J_t/∂x³ = -(t/σ) φ(v)/φ(z)² (z + t v/σ)`. -/
noncomputable def kernelXXX (t x y : ℝ) : ℝ :=
  -(t / sigma t) * density (conditionalArg t (quantile x) (quantile y)) /
    density (quantile x) ^ 2 *
      (quantile x + t * conditionalArg t (quantile x) (quantile y) / sigma t)

/-- `∂⁴J_t/∂x⁴ = -(t/σ) φ(v)/φ(z)³ (1 + 2z² + 3 t z v/σ + t² (v² - 1)/σ²)`. -/
noncomputable def kernelXXXX (t x y : ℝ) : ℝ :=
  -(t / sigma t) * density (conditionalArg t (quantile x) (quantile y)) /
    density (quantile x) ^ 3 *
      (1 + 2 * quantile x ^ 2 +
        3 * t * quantile x * conditionalArg t (quantile x) (quantile y) / sigma t +
        t ^ 2 * (conditionalArg t (quantile x) (quantile y) ^ 2 - 1) / sigma t ^ 2)

/-- `∂³J_t/∂x²∂y = (t/σ²) v φ(v)/(φ(z) φ(w))`. -/
noncomputable def kernelXXY (t x y : ℝ) : ℝ :=
  t / sigma t ^ 2 * conditionalArg t (quantile x) (quantile y) *
    density (conditionalArg t (quantile x) (quantile y)) /
      (density (quantile x) * density (quantile y))

/-- `∂⁴J_t/∂x²∂y² = (t/σ²) φ(v)/(φ(z) φ(w)²) (w v + (1 - v²)/σ)`. -/
noncomputable def kernelXXYY (t x y : ℝ) : ℝ :=
  t / sigma t ^ 2 * density (conditionalArg t (quantile x) (quantile y)) /
    (density (quantile x) * density (quantile y) ^ 2) *
      (quantile y * conditionalArg t (quantile x) (quantile y) +
        (1 - conditionalArg t (quantile x) (quantile y) ^ 2) / sigma t)

/-- `∂⁴J_t/∂x³∂y = (t/σ²) φ(v)/(φ(z)² φ(w)) (z v + t (v² - 1)/σ)`. -/
noncomputable def kernelXXXY (t x y : ℝ) : ℝ :=
  t / sigma t ^ 2 * density (conditionalArg t (quantile x) (quantile y)) /
    (density (quantile x) ^ 2 * density (quantile y)) *
      (quantile x * conditionalArg t (quantile x) (quantile y) +
        t * (conditionalArg t (quantile x) (quantile y) ^ 2 - 1) / sigma t)

variable {t x y : ℝ}

/-- Along `x`, `φ(Φ⁻¹(x))` has derivative `-Φ⁻¹(x)`. -/
private theorem hasDerivAt_density_quantile (hx : x ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (fun x ↦ density (quantile x)) (-quantile x) x := by
  refine ((density_deriv (quantile x)).comp x (quantile_deriv hx)).congr_deriv ?_
  rw [mul_assoc, mul_inv_cancel₀ (density_pos (quantile x)).ne', mul_one]

/-- The chain rule for `φ ∘ f`. -/
private theorem hasDerivAt_density_comp {f : ℝ → ℝ} {f' : ℝ} (hf : HasDerivAt f f' x) :
    HasDerivAt (fun x ↦ density (f x)) (-f x * density (f x) * f') x :=
  (density_deriv (f x)).comp x hf

/-- Along `x`, `v = (w - t Φ⁻¹(x))/σ` has derivative `-(t/σ)/φ(Φ⁻¹(x))`. -/
private theorem hasDerivAt_conditionalArg_left (hx : x ∈ Ioo (0 : ℝ) 1) (t w : ℝ) :
    HasDerivAt (fun x ↦ conditionalArg t (quantile x) w)
      (-t / sigma t * (density (quantile x))⁻¹) x :=
  (conditionalArg_deriv_u t (quantile x) w).comp x (quantile_deriv hx)

/-- Along `y`, `v = (Φ⁻¹(y) - t z)/σ` has derivative `(1/σ)/φ(Φ⁻¹(y))`. -/
private theorem hasDerivAt_conditionalArg_right (hy : y ∈ Ioo (0 : ℝ) 1) (t z : ℝ) :
    HasDerivAt (fun y ↦ conditionalArg t z (quantile y))
      (1 / sigma t * (density (quantile y))⁻¹) y :=
  (conditionalArg_deriv_v t z (quantile y)).comp y (quantile_deriv hy)

/-- `J_xx = -(t/σ) φ(v)/φ(z)`. -/
private theorem kernelXX_eq (ht : t ∈ Ioo (-1 : ℝ) 1) (x y : ℝ) :
    kernelXX t x y = -(t / sigma t) * density (conditionalArg t (quantile x) (quantile y)) /
      density (quantile x) := by
  have hs := (sigma_pos ht).ne'
  have hz := (density_pos (quantile x)).ne'
  unfold kernelXX plackett
  field_simp

theorem hasDerivAt_kernelXX_x (ht : t ∈ Ioo (0 : ℝ) 1) (hx : x ∈ Ioo (0 : ℝ) 1) (y : ℝ) :
    HasDerivAt (fun x ↦ kernelXX t x y) (kernelXXX t x y) x := by
  have ht' : t ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [ht.1], ht.2⟩
  have hs := (sigma_pos ht').ne'
  have hz := (density_pos (quantile x)).ne'
  rw [show (fun x ↦ kernelXX t x y) = _ from funext fun x ↦ kernelXX_eq ht' x y]
  have h := ((hasDerivAt_density_comp (hasDerivAt_conditionalArg_left hx t (quantile y))).const_mul
    (-(t / sigma t))).fun_div (hasDerivAt_density_quantile hx) hz
  refine h.congr_deriv ?_
  unfold kernelXXX
  field_simp
  ring

theorem hasDerivAt_kernelXXX_x (ht : t ∈ Ioo (0 : ℝ) 1) (hx : x ∈ Ioo (0 : ℝ) 1) (y : ℝ) :
    HasDerivAt (fun x ↦ kernelXXX t x y) (kernelXXXX t x y) x := by
  have ht' : t ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [ht.1], ht.2⟩
  have hs := (sigma_pos ht').ne'
  have hz := (density_pos (quantile x)).ne'
  have hv := hasDerivAt_conditionalArg_left hx t (quantile y)
  have h := (((hasDerivAt_density_comp hv).const_mul (-(t / sigma t))).fun_div
    ((hasDerivAt_density_quantile hx).fun_pow 2) (pow_ne_zero 2 hz)).fun_mul
      ((quantile_deriv hx).fun_add ((hv.const_mul t).div_const (sigma t)))
  refine h.congr_deriv ?_
  unfold kernelXXXX
  field_simp
  ring

theorem hasDerivAt_kernelXX_y (ht : t ∈ Ioo (0 : ℝ) 1) (x : ℝ) (hy : y ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (fun y ↦ kernelXX t x y) (kernelXXY t x y) y := by
  have ht' : t ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [ht.1], ht.2⟩
  have hs := (sigma_pos ht').ne'
  have hz := (density_pos (quantile x)).ne'
  have hw := (density_pos (quantile y)).ne'
  rw [show (fun y ↦ kernelXX t x y) = _ from funext fun y ↦ kernelXX_eq ht' x y]
  have h := ((hasDerivAt_density_comp
    (hasDerivAt_conditionalArg_right hy t (quantile x))).const_mul (-(t / sigma t))).div_const
      (density (quantile x))
  refine h.congr_deriv ?_
  unfold kernelXXY
  field_simp

theorem hasDerivAt_kernelXXY_y (ht : t ∈ Ioo (0 : ℝ) 1) (x : ℝ) (hy : y ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (fun y ↦ kernelXXY t x y) (kernelXXYY t x y) y := by
  have ht' : t ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [ht.1], ht.2⟩
  have hs := (sigma_pos ht').ne'
  have hz := (density_pos (quantile x)).ne'
  have hw := (density_pos (quantile y)).ne'
  have hv := hasDerivAt_conditionalArg_right hy t (quantile x)
  have h := ((hv.const_mul (t / sigma t ^ 2)).fun_mul (hasDerivAt_density_comp hv)).fun_div
    ((hasDerivAt_density_quantile hy).const_mul (density (quantile x))) (mul_ne_zero hz hw)
  refine h.congr_deriv ?_
  unfold kernelXXYY
  field_simp
  ring

theorem hasDerivAt_kernelXXX_y (ht : t ∈ Ioo (0 : ℝ) 1) (x : ℝ) (hy : y ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (fun y ↦ kernelXXX t x y) (kernelXXXY t x y) y := by
  have ht' : t ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [ht.1], ht.2⟩
  have hs := (sigma_pos ht').ne'
  have hz := (density_pos (quantile x)).ne'
  have hw := (density_pos (quantile y)).ne'
  have hv := hasDerivAt_conditionalArg_right hy t (quantile x)
  have h := (((hasDerivAt_density_comp hv).const_mul (-(t / sigma t))).div_const
    (density (quantile x) ^ 2)).fun_mul (((hv.const_mul t).div_const (sigma t)).const_add
      (quantile x))
  refine h.congr_deriv ?_
  unfold kernelXXXY
  field_simp
  ring

theorem kernelXX_neg (ht : t ∈ Ioo (0 : ℝ) 1) (x y : ℝ) : kernelXX t x y < 0 :=
  div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (neg_neg_of_pos ht.1)
    (plackett_pos ⟨by linarith [ht.1], ht.2⟩ _ _)) (pow_pos (density_pos _) 2)

theorem kernelXY_pos (ht : t ∈ Ioo (-1 : ℝ) 1) (x y : ℝ) : 0 < kernelXY t x y :=
  div_pos (plackett_pos ht _ _) (mul_pos (density_pos _) (density_pos _))

/-- The Hessian identity `J_xx(x, y) J_xx(y, x) = t² J_xy(x, y)²`: the determinant of the matrix
`[[J_xx, t J_xy], [t J_xy, J_yy]]` vanishes. -/
theorem kernelXX_mul_kernelXX_swap (t x y : ℝ) :
    kernelXX t x y * kernelXX t y x = t ^ 2 * kernelXY t x y ^ 2 := by
  unfold kernelXX kernelXY
  rw [plackett_symm t (quantile y) (quantile x)]
  field_simp [(density_pos (quantile x)).ne', (density_pos (quantile y)).ne']

end MIS

end SoS
