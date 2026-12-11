/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module

public import Mathlib.Probability.HasLaw
public import LeanPool.C173.C173StaticScalarGaussianMoments
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Gaussian norm of the initial fourth-order contrast in C173, Eq. (30). -/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal Nat NNReal

namespace C173.SpringProfile

/-- The dimensionless spring factor in the static coefficient. -/
def staticFactor (q : ℝ) : ℝ := q / ((1 + 4 * q) * (1 + 8 * q))

/-- The coefficient of the quadratic Hermite polynomial. -/
def staticH2Weight (q : ℝ) : ℝ := 1944 * staticFactor q ^ 6 * q / (1 + 8 * q)

/-- The coefficient of the quartic Hermite polynomial. -/
def staticH4Weight (q : ℝ) : ℝ := (81 / 2) * staticFactor q ^ 6

/-- The Hermite combination of Eq. (30) on the normalized scalar observation. -/
def staticHermiteContrast (q x : ℝ) : ℝ :=
  staticH2Weight q * (x ^ 2 - 1) + staticH4Weight q * (x ^ 4 - 6 * x ^ 2 + 3)

private theorem integrable_even_gaussian (n : ℕ) :
    Integrable (fun x : ℝ ↦ x ^ (2 * n)) (gaussianReal 0 1) := by
  have h :=
    (memLp_id_gaussianReal' (μ := 0) (v := 1) (↑(2 * n : ℕ))
      (ENNReal.natCast_ne_top _)).integrable_norm_pow'
  simpa only [id_eq, Real.norm_eq_abs, pow_mul, sq_abs] using h

private theorem even_gaussian_moment (n : ℕ) :
    (∫ x : ℝ, x ^ (2 * n) ∂gaussianReal 0 1) = (2 * n - 1 : ℕ)‼ := by
  simpa using C173.centered_gaussian_even_moment 1 n

private theorem integral_add_gaussian {f g : ℝ → ℝ}
    (hf : Integrable f (gaussianReal 0 1)) (hg : Integrable g (gaussianReal 0 1)) :
    integral (gaussianReal 0 1) (f + g) =
      integral (gaussianReal 0 1) f + integral (gaussianReal 0 1) g := by
  exact integral_add hf hg

/-- The second and fourth Hermite terms have squared norms 2 and 24 and are orthogonal. -/
theorem integral_sq_hermite_pair (a b : ℝ) :
    (∫ x : ℝ, (a * (x ^ 2 - 1) + b * (x ^ 4 - 6 * x ^ 2 + 3)) ^ 2 ∂gaussianReal 0 1) =
      2 * a ^ 2 + 24 * b ^ 2 := by
  let p₈ (x : ℝ) := b ^ 2 * x ^ 8
  let p₆ (x : ℝ) := (2 * b * (a - 6 * b)) * x ^ 6
  let p₄ (x : ℝ) := ((a - 6 * b) ^ 2 + 2 * b * (3 * b - a)) * x ^ 4
  let p₂ (x : ℝ) := (2 * (a - 6 * b) * (3 * b - a)) * x ^ 2
  let p₀ : ℝ → ℝ := fun _ ↦ (3 * b - a) ^ 2
  have h₂ := integrable_even_gaussian 1
  have h₄ := integrable_even_gaussian 2
  have h₆ := integrable_even_gaussian 3
  have h₈ := integrable_even_gaussian 4
  have hpoly : (fun x : ℝ ↦ (a * (x ^ 2 - 1) + b * (x ^ 4 - 6 * x ^ 2 + 3)) ^ 2) =
      p₈ + p₆ + p₄ + p₂ + p₀ := by
    funext x
    simp only [Pi.add_apply, p₈, p₆, p₄, p₂, p₀]
    ring
  have hi₈ : Integrable p₈ (gaussianReal 0 1) := h₈.const_mul _
  have hi₆ : Integrable p₆ (gaussianReal 0 1) := h₆.const_mul _
  have hi₄ : Integrable p₄ (gaussianReal 0 1) := h₄.const_mul _
  have hi₂ : Integrable p₂ (gaussianReal 0 1) := h₂.const_mul _
  have hi₀ : Integrable p₀ (gaussianReal 0 1) := integrable_const _
  rw [hpoly, integral_add_gaussian (((hi₈.add hi₆).add hi₄).add hi₂) hi₀,
    integral_add_gaussian ((hi₈.add hi₆).add hi₄) hi₂,
    integral_add_gaussian (hi₈.add hi₆) hi₄, integral_add_gaussian hi₈ hi₆]
  simp only [p₈, p₆, p₄, p₂, p₀, integral_const_mul, integral_const, measureReal_def,
    measure_univ, ENNReal.toReal_one, one_smul]
  have m₂ := even_gaussian_moment 1
  have m₄ := even_gaussian_moment 2
  have m₆ := even_gaussian_moment 3
  have m₈ := even_gaussian_moment 4
  norm_num [Nat.doubleFactorial] at m₂ m₄ m₆ m₈
  rw [m₂, m₄, m₆, m₈]
  ring

/-- The exact physical initial coefficient has positive second moment under
the common harmonic law once the normalized initial observation has its native law. -/
theorem physical_static_contrast_sq {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω}
    {z : Ω → ℝ} (hz : HasLaw z (gaussianReal 0 1) Q)
    {α κ T : ℝ} (hα : 0 < α) (hκ : 0 < κ) (hT : 0 < T) :
    (∫ w, ((T / α ^ 2) ^ 4 * staticHermiteContrast (κ / α) (z w)) ^ 2 ∂Q) =
      (T / α ^ 2) ^ 8 * (2 * staticH2Weight (κ / α) ^ 2 + 24 * staticH4Weight (κ / α) ^ 2) ∧
    0 < (T / α ^ 2) ^ 8 * (2 * staticH2Weight (κ / α) ^ 2 + 24 * staticH4Weight (κ / α) ^ 2) := by
  have hfactor : 0 < staticFactor (κ / α) := by
    unfold staticFactor
    positivity
  have hb : 0 < staticH4Weight (κ / α) := by
    unfold staticH4Weight
    positivity
  refine ⟨?_, by positivity⟩
  simp only [mul_pow, ← pow_mul, show 4 * 2 = 8 by decide, integral_const_mul]
  have hmeas : AEStronglyMeasurable (fun x ↦ staticHermiteContrast (κ / α) x ^ 2)
      (gaussianReal 0 1) := by
    unfold staticHermiteContrast
    fun_prop
  have hmap : (∫ w, staticHermiteContrast (κ / α) (z w) ^ 2 ∂Q) =
      ∫ x, staticHermiteContrast (κ / α) x ^ 2 ∂gaussianReal 0 1 := by
    simpa only [Function.comp_apply] using hz.integral_comp hmeas
  rw [hmap]
  exact congrArg _ (integral_sq_hermite_pair (staticH2Weight (κ / α)) (staticH4Weight (κ / α)))

/-- The exact static profile represents a nonzero L² coefficient. -/
theorem static_coefficient_ne_zero {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω}
    {z : Ω → ℝ} (hz : HasLaw z (gaussianReal 0 1) Q)
    {α κ T : ℝ} (hα : 0 < α) (hκ : 0 < κ) (hT : 0 < T)
    {qInitial : Lp ℝ 2 Q}
    (hq : (qInitial : Ω → ℝ) =ᵐ[Q]
      (fun w ↦ (T / α ^ 2) ^ 4 * staticHermiteContrast (κ / α) (z w))) :
    qInitial ≠ 0 := by
  intro hzero
  have hq0 : (fun w ↦ (T / α ^ 2) ^ 4 * staticHermiteContrast (κ / α) (z w)) =ᵐ[Q]
      (0 : Ω → ℝ) := by
    rw [hzero] at hq
    exact hq.symm.trans (Lp.coeFn_zero ℝ 2 Q)
  have hInt : (∫ w, ((T / α ^ 2) ^ 4 * staticHermiteContrast (κ / α) (z w)) ^ 2 ∂Q) = 0 := by
    calc
      _ = ∫ _ : Ω, (0 : ℝ) ∂Q := by
        apply integral_congr_ae
        filter_upwards [hq0] with w hw
        change (T / α ^ 2) ^ 4 * staticHermiteContrast (κ / α) (z w) = 0 at hw
        simp only [hw, zero_pow (by decide : (2 : ℕ) ≠ 0)]
      _ = 0 := integral_zero _ _
  obtain ⟨hEq, hPos⟩ := physical_static_contrast_sq hz hα hκ hT
  rw [hInt] at hEq
  exact hPos.ne' hEq.symm

end C173.SpringProfile
