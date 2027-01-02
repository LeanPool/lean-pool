/-
Copyright (c) 2027 Contributors to arturfse/math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: arturfse/math contributors with OpenAI Codex
-/
module

public import LeanPool.Gichev.Angular.Sphere
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-! The two rows of the matrix C, their determinant moment and the
inverse angular derivative, with the integration in both variables. -/

@[expose] public section
noncomputable section
open Real Polynomial Finset
namespace ForgetDB.Harmonics.Angular

variable {n : ℕ}

/-- Rotate the cosine-sine coefficient vector a quarter turn clockwise. -/
def turn (a : Coeff) : Coeff := ⟨a.b, -a.a⟩

/-- The coefficient of the Cartesian coordinate X in the linear factorization of a harmonic. -/
def rowX (A : Fin n → Coeff) (z t : ℝ) : ℝ := wave A 0 (amplitude 0 z) t
/-- The Y coefficient of the factored harmonic, computed with rotated Fourier coefficients. -/
def rowY (A : Fin n → Coeff) (z t : ℝ) : ℝ := wave (turn ∘ A) 0 (amplitude 0 z) t

/-- The determinant of the X and Y coefficients for the two harmonics at a sphere point. -/
def determinant (A B : Fin n → Coeff) (z t : ℝ) : ℝ :=
  rowX A z t * rowY B z t - rowY A z t * rowX B z t

/-- The determinant integral in the definition on lines 89–92. -/
def moment (A B : Fin n → Coeff) : ℝ := sphere (determinant A B)

theorem mode_factor (a : Coeff) (k : ℕ) (t : ℝ) :
    mode a (k + 1) t = mode a k t * cos t + mode (turn a) k t * sin t := by
  unfold mode turn
  rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, cos_add, sin_add]
  ring

/-- Pointwise matrix factorization. The two coordinates of the point
are X = √(1−z²)cos t and Y = √(1−z²)sin t. -/
theorem factor (A : Fin n → Coeff) (z t : ℝ) :
    harmonic A z t = rowX A z t * (radius z * cos t) + rowY A z t * (radius z * sin t) := by
  unfold harmonic rowX rowY wave
  rw [sum_mul, sum_mul, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  simp only [amplitude, radialPart, mode_factor, pow_succ, Nat.add_zero, Function.comp_apply]
  ring

/-- Mixed angular orders vanish. At i=0 it is the constant mode. -/
theorem determinant_average (A B : Fin n → Coeff) (z : ℝ) :
    average (determinant A B z) =
      ∑ i, amplitude 0 z i ^ 2 * det (A i) (B i) := by
  unfold determinant rowX rowY
  rw [average_sub (by fun_prop) (by fun_prop), wave_product, wave_product, ← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  simp only [diagonal, Function.comp_apply, turn, det]
  split <;> ring

theorem moment_formula (A B : Fin n → Coeff) : moment A B = N n * T A B := by
  unfold moment sphere T
  simp only [determinant_average]
  rw [integrate_diagonal, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [Nat.add_zero, q_integral]
  ring

/-- Coefficients of the angular primitive at frequency `i + 1` with zero constant term. -/
def invCoeff (i : Fin n) (a : Coeff) : Coeff :=
  ⟨-a.b / order i, a.a / order i⟩

/-- The primitive of a nonzonal harmonic in azimuth, with mean zero at each height. -/
def inverse (A : Fin n → Coeff) : ℝ → ℝ → ℝ :=
  harmonic fun i => invCoeff i (A i)

theorem inverse_mode (a : Coeff) (i : Fin n) (t : ℝ) :
    HasDerivAt (mode (invCoeff i a) (i.val + 1)) (mode a (i.val + 1) t) t := by
  have hm : HasDerivAt (fun t => order i * t) (order i) t := by
    simpa using (hasDerivAt_id' t).const_mul (order i)
  have he : (((i.val + 1 : ℕ) : ℝ)) = order i := by simp [order]
  have h := (hm.cos.const_mul (-a.b / order i)).add (hm.sin.const_mul (a.a / order i))
  unfold mode invCoeff
  rw [he]
  convert h using 1
  have hn := (order_pos i).ne'
  field_simp
  ring

theorem inverse_derivative (A : Fin n → Coeff) (z t : ℝ) :
    HasDerivAt (inverse A z) (harmonic A z t) t := by
  unfold inverse harmonic wave
  exact HasDerivAt.fun_sum fun i _ => (inverse_mode (A i) i t).const_mul (amplitude 1 z i)

theorem inverse_zero_mean (A : Fin n → Coeff) (z : ℝ) : average (inverse A z) = 0 :=
  average_wave _ _

theorem inverse_pairing (A B : Fin n → Coeff) :
    inner (inverse A) (harmonic B) = T A B := by
  rw [inverse, inner_harmonic]
  refine sum_congr rfl fun i _ => ?_
  unfold dot invCoeff det
  ring

end ForgetDB.Harmonics.Angular
