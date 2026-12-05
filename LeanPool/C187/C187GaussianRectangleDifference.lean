/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C187.C187HermiteGaussianDerivatives
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! # Gaussian rectangle difference -/

@[expose] public section

open MeasureTheory Set

namespace C187.PassB

noncomputable section

private theorem density_hasDerivAt (k : ℕ) (s z : ℝ) :
    HasDerivAt (iteratedDeriv k (Mehler.density s))
      (iteratedDeriv (k+1) (Mehler.density s) z) z := by
  rw [iteratedDeriv_succ]
  exact (((smooth_density s).differentiable_iteratedDeriv k (by simp)).differentiableAt).hasDerivAt

/-- A rectangular finite difference of the pair density equals a signed
rectangle integral of the second density derivative, with exact drift factors. -/
theorem gaussian_transverse_rectangle_difference (s drift shift a b c d : ℝ)
    (hab : a ≤ b) (hcd : c ≤ d) :
    (Mehler.density s (shift + drift*(b-d)) - Mehler.density s (shift + drift*(a-d))) -
      (Mehler.density s (shift + drift*(b-c)) - Mehler.density s (shift + drift*(a-c))) =
      -drift^2 * (∫ u in Icc a b, ∫ v in Icc c d,
        iteratedDeriv 2 (Mehler.density s) (shift + drift*(u-v))) := by
  let f := Mehler.density s
  let f1 := iteratedDeriv 1 f
  let f2 := iteratedDeriv 2 f
  let G (u v : ℝ) := shift + drift * (u-v)
  have c1 : Continuous f1 := (smooth_density s).continuous_iteratedDeriv 1 le_top
  have c2 : Continuous f2 := (smooth_density s).continuous_iteratedDeriv 2 le_top
  have hU (v u : ℝ) : HasDerivAt (fun u' => G u' v) drift u := by
    unfold G
    convert (((hasDerivAt_id u).sub_const v).const_mul drift).const_add shift using 1
    · funext z; rfl
    · ring
  have hV (u v : ℝ) : HasDerivAt (fun v' => G u v') (-drift) v := by
    unfold G
    convert (((hasDerivAt_const v u).sub (hasDerivAt_id v)).const_mul drift).const_add shift using 1
    · funext z
      simp only [Pi.sub_apply, id_eq]
    · ring
  have hrow (u : ℝ) :
      -drift * (∫ v in Icc c d, f2 (G u v)) = f1 (G u d) - f1 (G u c) := by
    rw [← integral_const_mul, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hcd]
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt
    · intro v _
      have h := (density_hasDerivAt 1 s (G u v)).comp v (hV u v)
      change HasDerivAt (fun v' => f1 (G u v')) ((-drift) * f2 (G u v)) v
      rw [mul_comm]
      exact h
    · exact ((c2.comp (by unfold G; fun_prop : Continuous (G u))).const_mul
          _).intervalIntegrable _ _
  have hcol (v : ℝ) :
      drift * (∫ u in Icc a b, f1 (G u v)) = f (G b v) - f (G a v) := by
    rw [← integral_const_mul, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab]
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt
    · intro u _
      have h := (density_hasDerivAt 0 s (G u v)).comp u (hU v u)
      change HasDerivAt (fun u' => f (G u' v)) (drift * f1 (G u v)) u
      simp only [iteratedDeriv_zero] at h
      rw [mul_comm]
      exact h
    · exact ((c1.comp (by unfold G; fun_prop : Continuous (fun u => G u v))).const_mul
          _).intervalIntegrable _ _
  change (f (G b d) - f (G a d)) - (f (G b c) - f (G a c)) =
    -drift ^ 2 * (∫ u in Icc a b, ∫ v in Icc c d, f2 (G u v))
  rw [← hcol d, ← hcol c, ← mul_sub, show -drift^2 = drift * (-drift) by ring,
    mul_assoc, ← integral_const_mul]
  simp_rw [hrow]
  congr 1
  rw [integral_sub]
  · exact (c1.comp (by unfold G; fun_prop : Continuous (fun u => G u
        d))).continuousOn.integrableOn_compact isCompact_Icc
  · exact (c1.comp (by unfold G; fun_prop : Continuous (fun u => G u
        c))).continuousOn.integrableOn_compact isCompact_Icc

end

end C187.PassB
