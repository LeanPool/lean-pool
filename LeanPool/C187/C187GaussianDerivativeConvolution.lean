/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C187.C187HermiteGaussianDerivatives
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Calculus.Deriv.Shift

/-! # Gaussian derivative convolution -/

@[expose] public section

open Filter MeasureTheory Set
open scoped Topology

namespace C187.PassB

noncomputable section

private theorem density_convolution_value {s : ℝ} (hs : 0 < s) (d : ℝ) :
    (∫ z, Mehler.density (s/2) (d - z) * Mehler.density (s/2) z) = Mehler.density s d := by
  let σ := Real.sqrt s
  let C := (σ * Real.sqrt (2 * Real.pi))⁻¹
  have hσ : 0 < σ := Real.sqrt_pos.mpr hs
  have hcomp (z : ℝ) :
      Mehler.density (s/2) (d - z) * Mehler.density (s/2) z =
        (C^2 * Real.exp (-(d ^ 2) / (4 * s))) * Real.exp (-(1/s) * (z - d/2)^2) := by
    rw [← singleMehlerDensity_eq_density hs]
    unfold singleMehlerDensity C
    calc
      _ = ((σ * Real.sqrt (2 * Real.pi))⁻¹)^2 *
          Real.exp (-((d-z)^2)/(2*s) + -(z^2)/(2*s)) := by rw [Real.exp_add]; ring
      _ = _ := by
        rw [show -((d-z)^2)/(2*s) + -(z^2)/(2*s) =
          -(d^2)/(4*s) + -(1/s)*(z-d/2)^2 by ring, Real.exp_add]
        ring
  simp_rw [hcomp]
  rw [integral_const_mul, integral_sub_right_eq_self (fun z : ℝ => Real.exp
      (-(1/s)*z^2)), integral_gaussian]
  unfold C Mehler.density
  rw [div_div, show Real.pi / (1 / s) = Real.pi * s by simp [div_eq_mul_inv],
    Real.sqrt_mul Real.pi_pos.le, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
  change ((σ * (Real.sqrt 2 * Real.sqrt Real.pi))⁻¹ ^ 2 * Real.exp (-(d ^ 2) / (4*s))) *
    (Real.sqrt Real.pi * σ) = Real.exp (-(d ^ 2) / (4*s)) / (σ * (2 * Real.sqrt Real.pi))
  have hpi := Real.sqrt_ne_zero'.mpr Real.pi_pos
  have h2 := Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 2)
  field_simp [hσ.ne', hpi, h2]
  nlinarith only [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]

private theorem hasDerivAt_derivativeDensity (k : ℕ) (s z : ℝ) :
    HasDerivAt (iteratedDeriv k (Mehler.density s))
      (iteratedDeriv (k+1) (Mehler.density s) z) z := by
  rw [iteratedDeriv_succ]
  apply DifferentiableAt.hasDerivAt
  exact ((smooth_density s).differentiable_iteratedDeriv k (by simp)).differentiableAt

/-- Fixed-positive-scale convolution commutes with every finite derivative
on either Gaussian factor. -/
theorem integral_density_derivatives_convolution (n m : ℕ) {s : ℝ} (hs : 0 < s) (d : ℝ) :
    (∫ z, iteratedDeriv n (Mehler.density (s/2)) (d-z) *
      iteratedDeriv m (Mehler.density (s/2)) z) = iteratedDeriv (n+m) (Mehler.density s) d := by
  let f (k : ℕ) := iteratedDeriv k (Mehler.density (s/2))
  let C (k l : ℕ) (a : ℝ) := ∫ z, f k (a-z) * f l z
  have hs₂ : 0 < s/2 := half_pos hs
  have hC (k l : ℕ) (a : ℝ) : HasDerivAt (C k l) (C (k+1) l a) a := by
    obtain ⟨B, _hB, hb⟩ := exists_bound_iteratedDeriv_density k hs₂
    obtain ⟨B', _hB', hb'⟩ := exists_bound_iteratedDeriv_density (k+1) hs₂
    have hc (j : ℕ) : Continuous (f j) :=
      (smooth_density _).continuous_iteratedDeriv j le_top
    let F (j : ℕ) (x z : ℝ) := f j (x-z) * f l z
    have hm (j : ℕ) (x : ℝ) : AEStronglyMeasurable (F j x) volume :=
      (((hc j).comp (continuous_const.sub continuous_id)).mul (hc l)).aestronglyMeasurable
    have hfl := integrable_iteratedDeriv_density l hs₂
    have hI : Integrable (F k a) :=
      (hfl.abs.const_mul B).mono' (hm k a) (ae_of_all _ fun z => by
        change ‖f k (a-z) * f l z‖ ≤ _
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul_of_nonneg_right (hb (a-z)) (abs_nonneg _))
    apply (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (s := (univ : Set ℝ)) (F := F k) (F' := F (k+1)) univ_mem
      (Eventually.of_forall (hm k)) hI (hm (k+1) a)
      (bound := fun z => B' * |f l z|) ?_ (hfl.abs.const_mul B') ?_).2
    · exact ae_of_all _ fun z x _ => by
        unfold F
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul_of_nonneg_right (hb' (x-z)) (abs_nonneg _)
    · exact ae_of_all _ fun z x _ => by
        have h := HasDerivAt.comp_sub_const x z (hasDerivAt_derivativeDensity k (s/2) (x-z))
        change HasDerivAt (fun x => f k (x-z) * f l z) (f (k+1) (x-z) * f l z) x
        exact h.mul_const (f l z)
  have hzero (a : ℝ) : C 0 0 a = Mehler.density s a := by
    simpa only [C, f, iteratedDeriv_zero] using density_convolution_value hs a
  have hone (k : ℕ) (a : ℝ) : C k 0 a = iteratedDeriv k (Mehler.density s) a := by
    induction k generalizing a with
    | zero => simpa only [iteratedDeriv_zero] using hzero a
    | succ k ih =>
      rw [iteratedDeriv_succ, ← show C k 0 = _ from funext ih]
      exact (hC k 0 a).deriv.symm
  have hcomm (k l : ℕ) (a : ℝ) : C k l a = C l k a := by
    unfold C
    rw [← integral_sub_left_eq_self (fun z => f l (a-z) * f k z) (volume : Measure ℝ) a]
    apply integral_congr_ae
    exact ae_of_all _ fun z => by dsimp only; rw [show a - (a - z) = z by ring, mul_comm]
  change C n m d = _
  induction n generalizing d with
  | zero => simpa only [zero_add, hcomm 0 m d] using hone m d
  | succ n ih =>
    rw [show n + 1 + m = (n + m) + 1 by omega, iteratedDeriv_succ,
      ← show C n m = _ from funext ih]
    exact (hC n m d).deriv.symm

end

end C187.PassB
