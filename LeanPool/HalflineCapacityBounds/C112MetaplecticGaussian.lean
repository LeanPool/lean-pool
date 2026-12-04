/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/
module

public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform

/-! Supporting results for the continuum fermionic backflow model. -/

@[expose] public section

noncomputable section
open MeasureTheory FourierTransform
open Complex

namespace C112.Hermite

/-- The generating function of the physicists' Hermite Gaussians. -/
def coherent (z : ℂ) (y : ℝ) : ℂ :=
  Complex.exp (-(y : ℂ) ^ 2 / 2 + 2 * (y : ℂ) * z - z ^ 2)

/-- The chirp coefficient in the x′ coordinate at the two endpoints. -/
def chirp (τ : ℝ) : ℂ := (τ / Real.sqrt 3 : ℝ) * Complex.I

/-- The oscillator phase per quantum for the rotation of angle τ·2π/3. -/
def phase (τ : ℝ) : ℂ := -(1 + 3 * chirp τ) / 2

private lemma chirp_square (τ : ℝ) (hτ : τ ^ 2 = 1) : 3 * (chirp τ) ^ 2 = -1 := by
  have h₃ : Real.sqrt (3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hk : (Real.sqrt (3 : ℝ) : ℂ) ^ 2 = 3 := by exact_mod_cast h₃
  have hk' : (Real.sqrt (3 : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)).ne'
  have hτ' : (τ : ℂ) ^ 2 = 1 := by exact_mod_cast hτ
  rw [chirp, ofReal_div, mul_pow, div_pow, I_sq, hτ', hk]
  norm_num

private lemma chirp_real (τ : ℝ) : (chirp τ).re = 0 := by
  simp [chirp, Complex.mul_re]

/-- The scalar Gaussian integration in the two physical rotations. The
input chirp, inverse-Fourier cross term and output chirp are all explicit.
The common scalar is the unnormalized Gaussian kernel prefactor. -/
theorem coherent_chirp_integral (τ : ℝ) (hτ : τ ^ 2 = 1) (z : ℂ) (y : ℝ) :
    Complex.exp (-chirp τ * (y : ℂ) ^ 2 / 2) *
        (∫ x : ℝ, Complex.exp (-chirp τ * (x : ℂ) ^ 2 / 2 -
          2 * chirp τ * (x : ℂ) * (y : ℂ)) * coherent z x) =
      ((Real.pi : ℂ) / ((1 + chirp τ) / 2)) ^ (1 / 2 : ℂ) * coherent (phase τ * z) y := by
  let g := chirp τ
  let b := -(1 + g) / 2
  let c := 2 * z - 2 * g * (y : ℂ)
  have hg : 3 * g ^ 2 = -1 := chirp_square τ hτ
  have hbre : b.re < 0 := by
    dsimp [b,g]
    norm_num [Complex.div_re, chirp_real]
  have hb : b ≠ 0 := fun hb => by rw [hb, Complex.zero_re] at hbre; exact (lt_irrefl 0) hbre
  have h1 : 1 + g ≠ 0 := by
    intro h
    apply hb
    simp [b,h]
  have he :
      (fun x : ℝ => Complex.exp (-g * (x : ℂ) ^ 2 / 2 - 2 * g * (x : ℂ) * (y : ℂ)) * coherent z x) =
        fun x : ℝ => Complex.exp (b * (x : ℂ) ^ 2 + c * (x : ℂ) + (-z ^ 2)) := by
    funext x
    rw [coherent, ← Complex.exp_add]
    congr 1
    dsimp [b,c]
    ring
  change Complex.exp (-g * (y : ℂ) ^ 2 / 2) * (∫ x : ℝ, _) = _
  rw [he, integral_cexp_quadratic hbre, coherent]
  have hminus : -b = (1 + g) / 2 := by dsimp [b]; ring
  rw [hminus]
  rw [mul_left_comm, ← Complex.exp_add]
  congr 2
  change - g * (y : ℂ) ^ 2 / 2 + (-z ^ 2 - c ^ 2 / (4 * b)) =
    -(y : ℂ) ^ 2 / 2 + 2 * (y : ℂ) * (-(1 + 3 * g) / 2 * z) - (-(1 + 3 * g) / 2 * z) ^ 2
  dsimp [b,c]
  field_simp [h1]
  linear_combination
    ((12 * g + 20) * z ^ 2 + 16 * (y : ℂ) * z + 8 * (y : ℂ) ^ 2) * hg

/-- The scaling of x′ relative to the dimensionless original momentum. -/
def momentumScale : ℝ := Real.sqrt (2 * Real.sqrt 3)

/-- The inverse-Fourier output coordinate for positive rotated position.
Its sign is reversed at the positive time endpoint. -/
def rotatedFourierCoordinate (τ y : ℝ) : ℝ :=
  -(τ * momentumScale * y) / (Real.pi * Real.sqrt 3)

theorem coherent_physical_kernel (τ : ℝ) (u y : ℝ) :
    ((-(τ * u ^ 2) : ℝ) : ℂ) * Complex.I +
        (2 * Real.pi * u * rotatedFourierCoordinate τ y : ℝ) * Complex.I =
      -chirp τ * ((momentumScale * u : ℝ) : ℂ) ^ 2 / 2 -
        2 * chirp τ * ((momentumScale * u : ℝ) : ℂ) * (y : ℂ) := by
  have hscale : momentumScale ^ 2 = 2 * Real.sqrt 3 := Real.sq_sqrt (by positivity)
  have hscale' : (momentumScale : ℂ) ^ 2 = 2 * (Real.sqrt 3 : ℝ) := by exact_mod_cast hscale
  have hπ : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_pos.ne'
  have h3 : (Real.sqrt 3 : ℝ) ≠ 0 := by positivity
  have h3' : (Real.sqrt 3 : ℝ) ≠ (0 : ℂ) := by exact_mod_cast h3
  unfold rotatedFourierCoordinate chirp
  push_cast
  rw [mul_pow, hscale']
  field_simp
  ring

theorem rotatedFourierCoordinate_forward_left (y : ℝ) :
    rotatedFourierCoordinate 1 y < 0 ↔ 0 < y := by
  have ha : 0 < momentumScale := by unfold momentumScale; positivity
  have h : 0 < Real.pi * Real.sqrt 3 := by positivity
  rw [rotatedFourierCoordinate, one_mul, div_lt_iff₀ h, zero_mul, neg_lt_zero,
    mul_pos_iff_of_pos_left ha]

theorem rotatedFourierCoordinate_backward_right (y : ℝ) :
    0 < rotatedFourierCoordinate (-1) y ↔ 0 < y := by
  have ha : 0 < momentumScale := by unfold momentumScale; positivity
  have h : 0 < Real.pi * Real.sqrt 3 := by positivity
  rw [rotatedFourierCoordinate, neg_mul, neg_mul, neg_neg, one_mul,
    div_pos_iff_of_pos_right h, mul_pos_iff_of_pos_left ha]

/-- The endpoint inverse Fourier integral after the x′ change of variable. -/
theorem physical_kernel_fourierInv (τ : ℝ) (f : ℝ → ℂ) (y : ℝ) :
    𝓕⁻ (fun u : ℝ => Complex.exp ((-(τ * u ^ 2) : ℝ) * Complex.I) *
        f (momentumScale * u)) (rotatedFourierCoordinate τ y) =
      (momentumScale⁻¹ : ℝ) •
        ∫ x : ℝ, Complex.exp (-chirp τ * (x : ℂ) ^ 2 / 2 - 2 * chirp τ * (x : ℂ) * (y : ℂ)) * f
          x := by
  let G := fun x : ℝ => Complex.exp (-chirp τ * (x : ℂ) ^ 2 / 2 -
    2 * chirp τ * (x : ℂ) * (y : ℂ)) * f x
  rw [Real.fourierInv_eq']
  have he : (∫ u : ℝ, Complex.exp
      ((2 * Real.pi * inner ℝ u (rotatedFourierCoordinate τ y) : ℝ) * Complex.I) •
          (Complex.exp ((-(τ * u ^ 2) : ℝ) * Complex.I) * f (momentumScale * u))) =
      ∫ u, G (momentumScale * u) := by
    apply integral_congr_ae
    apply Filter.Eventually.of_forall
    intro u
    dsimp only
    have h := coherent_physical_kernel τ u y
    have hinner : inner ℝ u (rotatedFourierCoordinate τ y) = u * rotatedFourierCoordinate τ y := by
      simp [RCLike.inner_apply, mul_comm]
    rw [smul_eq_mul, ← mul_assoc, ← Complex.exp_add, hinner,
      ← mul_assoc (2 * Real.pi) u (rotatedFourierCoordinate τ y), add_comm, h]
  rw [he, Measure.integral_comp_mul_left]
  have ha : 0 < momentumScale := by unfold momentumScale; positivity
  rw [abs_of_pos (inv_pos.mpr ha)]

/-- The literal inverse Fourier integral of the free-propagated generating
wavefunction, evaluated in the rotated endpoint coordinate. -/
theorem coherent_free_fourierInv (τ : ℝ) (hτ : τ ^ 2 = 1) (z : ℂ) (y : ℝ) :
    Complex.exp (-chirp τ * (y : ℂ) ^ 2 / 2) *
      𝓕⁻ (fun u : ℝ => Complex.exp ((-(τ * u ^ 2) : ℝ) * Complex.I) *
        coherent z (momentumScale * u)) (rotatedFourierCoordinate τ y) =
      (momentumScale⁻¹ : ℝ) •
        (((Real.pi : ℂ) / ((1 + chirp τ) / 2)) ^ (1 / 2 : ℂ) * coherent (phase τ * z) y) := by
  rw [physical_kernel_fourierInv, mul_smul_comm]
  exact congrArg ((momentumScale⁻¹ : ℝ) • ·) (coherent_chirp_integral τ hτ z y)

/-- The phase from the actual two-angle kernel is a primitive cube root. -/
theorem phase_cube (τ : ℝ) (hτ : τ ^ 2 = 1) : (phase τ) ^ 3 = 1 := by
  unfold phase
  linear_combination (-9 / 8 * (chirp τ + 1)) * chirp_square τ hτ

theorem phase_ne_one (τ : ℝ) : phase τ ≠ 1 := by
  intro h
  have hre := congrArg Complex.re h
  unfold phase at hre
  norm_num [Complex.div_re, chirp_real] at hre


end C112.Hermite
