/-
Copyright (c) 2027 Contributors to arturfse/math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: arturfse/math contributors with OpenAI Codex
-/
module

public import LeanPool.Gichev.Angular.Generator
import Mathlib.Tactic.FinCases

/-! The shared probability area integral from Signed.Forms agrees with
the height and azimuth integral on all homogeneous ternary polynomials. -/

@[expose] public section
noncomputable section
open Real MvPolynomial
open scoped Polynomial
namespace ForgetDB.Harmonics.Angular.Cartesian

theorem mean_rho (p : R) : Signed.average (rho * p) = Signed.average p := by
  have he : Signed.value (rho * p) = Signed.value p := by
    funext u
    obtain ⟨h, hh, t, ht⟩ := covers u
    rw [Signed.value, Signed.value, ht, map_mul, rho_eval hh, one_mul]
  rw [Signed.average, he]
  rfl

theorem mean_rho_pow (b : ℕ) (p : R) : Signed.average (rho ^ b * p) = Signed.average p := by
  induction b with
  | zero => rw [pow_zero, one_mul]
  | succ b ih => rw [pow_succ', mul_assoc, mean_rho, ih]

theorem height_recurrence (j : ℕ) :
    ((j : ℝ) + 3) * Signed.average (z ^ (j + 2)) = ((j : ℝ) + 1) * Signed.average (z ^ j) := by
  have he : Signed.average (z ^ j) =
      Signed.average (x ^ 2 * z ^ j) + Signed.average (y ^ 2 * z ^ j) +
        Signed.average (z ^ (j + 2)) := by
    rw [← mean_add, ← mean_add, ← mean_rho (z ^ j)]
    congr 1
    unfold rho
    rw [pow_add]
    ring
  have h₁ := mean_vertical_step (by decide : (0 : Fin 3) ≠ 2) j
  have h₂ := mean_vertical_step (by decide : (1 : Fin 3) ≠ 2) j
  rw [he]
  unfold x y
  linarith

theorem height_moment (j : ℕ) :
    ((j : ℝ) + 1) * Signed.average (z ^ j) = (1 - (-1 : ℝ) ^ (j + 1)) / 2 := by
  induction j using Nat.twoStepInduction with
  | zero => norm_num [mean_one]
  | one =>
    have h := mean_generator (by decide : (0 : Fin 3) ≠ 2) x
    have hz : Signed.average z = 0 := by
      simpa [generator, x, z, pderiv_X] using h
    norm_num [hz]
  | more j ih _ =>
    rw [Nat.cast_add, Nat.cast_ofNat, show j + 2 + 1 = j + 1 + 2 by omega, pow_add (-1 : ℝ)]
    linarith [height_recurrence j]

theorem vertical_integral (j : ℕ) : Signed.average (z ^ j) = I (Polynomial.X ^ j) / 2 := by
  have he := I_derivative (Polynomial.X ^ (j + 1))
  rw [Polynomial.derivative_pow_succ, Polynomial.derivative_X, mul_one, I_const,
    Polynomial.eval_pow, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_X, one_pow] at he
  apply mul_left_cancel₀ (show (j : ℝ) + 1 ≠ 0 by positivity)
  linarith [height_moment j]

/-- Restrict a Cartesian polynomial to the sphere. -/
def trace (p : R) (h t : ℝ) : ℝ := eval (point h t) p

@[fun_prop]
theorem trace_continuous (p : R) (h : ℝ) : Continuous (trace p h) := by
  apply (MvPolynomial.continuous_eval p).comp
  apply continuous_pi
  intro i
  fin_cases i <;> dsimp [point] <;> fun_prop

/-- The azimuthal mean is polynomial in height. Half its integral gives the sphere mean. -/
def Matches (p : R) : Prop :=
  ∃ q : ℝ[X], (∀ h ∈ Set.Icc (-1 : ℝ) 1, average (trace p h) = q.eval h) ∧
    Signed.average p = I q / 2

theorem matches_atom (m j b : ℕ) (a : Coeff) : Matches (atom m j b a) := by
  have he (h : ℝ) (hh : h ∈ Set.Icc (-1 : ℝ) 1) :
      average (trace (atom m j b a) h) = h ^ j * (radius h ^ m * average (mode a m)) := by
    have he : trace (atom m j b a) h = fun t => h ^ j * (radius h ^ m * mode a m t) :=
      funext (atom_eval m j b a hh)
    rw [he, average_mul, average_mul]
  cases m with
  | zero =>
    refine ⟨Polynomial.C a.a * Polynomial.X ^ j, ?_, ?_⟩
    · intro h hh
      have hm : mode a 0 = fun _ => a.a := by funext t; simp [mode]
      rw [he h hh, hm, average_const, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X]
      ring
    · rw [atom, mean_rho_pow, solid_zero, mul_comm, mean_const, I_const, vertical_integral]
      ring
  | succ m =>
    refine ⟨0, ?_, ?_⟩
    · intro h hh
      rw [he h hh, average_mode _ _ (by omega), mul_zero, mul_zero, Polynomial.eval_zero]
    · rw [atom, mean_rho_pow, mean_horizontal]
      simp [I]

theorem matches_all {n : ℕ} {p : R} (hp : p.IsHomogeneous n) : Matches p := by
  have hs := span_all hp
  clear hp
  induction hs using Submodule.span_induction with
  | mem p hp =>
    obtain ⟨m, j, b, a, rfl, rfl⟩ := hp
    exact matches_atom _ _ _ _
  | zero =>
    refine ⟨0, ?_, ?_⟩
    · intro h _
      unfold trace; simp [average_const]
    · simp [mean_zero, I]
  | add p q _ _ hp hq =>
    obtain ⟨a, ha, ea⟩ := hp
    obtain ⟨b, hb, eb⟩ := hq
    refine ⟨a + b, ?_, ?_⟩
    · intro h hh
      have he : trace (p + q) h = fun t => trace p h t + trace q h t := funext
        (fun t => map_add _ _ _)
      rw [he, average_add (trace_continuous p h) (trace_continuous q h), ha h hh, hb h hh,
        Polynomial.eval_add]
    · rw [mean_add, ea, eb, I_add, add_div]
  | smul r p _ hp =>
    obtain ⟨a, ha, ea⟩ := hp
    refine ⟨Polynomial.C r * a, ?_, ?_⟩
    · intro h hh
      have he : trace (r • p) h = fun t => r * trace p h t := by
        funext t
        rw [trace, smul_eq_C_mul, map_mul, eval_C]
        rfl
      rw [he, average_mul, ha h hh, Polynomial.eval_mul, Polynomial.eval_C]
    · rw [smul_eq_C_mul, mean_const, ea, I_const]
      ring

/-- The probability-area integral and the coordinate integral agree for
every homogeneous polynomial, in particular every determinant of Rows. -/
theorem sphere_average {n : ℕ} {p : R} (hp : p.IsHomogeneous n) :
    Signed.average p = sphere (trace p) := by
  obtain ⟨q, hq, he⟩ := matches_all hp
  rw [he, I, sphere]
  congr 1
  apply intervalIntegral.integral_congr
  rw [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
  exact fun h hh => (hq h hh).symm

theorem chart_average {n : ℕ} {p : R} {f : ℝ → ℝ → ℝ} (hp : p.IsHomogeneous n)
    (hf : ∀ h ∈ Set.Icc (-1 : ℝ) 1, ∀ t, eval (point h t) p = f h t) :
    Signed.average p = sphere f := by
  rw [sphere_average hp, sphere, sphere]
  congr 1
  apply intervalIntegral.integral_congr
  rw [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
  exact fun h hh => congrArg average (funext (hf h hh))

end ForgetDB.Harmonics.Angular.Cartesian
