/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C187.C187HermiteBasis

/-! Gaussian integration by parts for the scalar Mehler action on polynomials. -/

@[expose] public section

open MeasureTheory Polynomial

namespace C187.PassB

noncomputable section

/-- The unnormalized standard Gaussian weight for the Hermite integral. -/
def hermiteMehlerGaussian (z : ℝ) : ℝ := Real.exp (-z ^ 2 / 2)

theorem integrable_polynomial_hermiteMehlerGaussian (p : ℝ[X]) :
    Integrable (fun z : ℝ => p.eval z * hermiteMehlerGaussian z) := by
  convert C112.Hermite.integrable_polynomial_mul_gaussian
    (a := 1 / 2) (by norm_num) p using 1
  funext z
  simp only [hermiteMehlerGaussian]
  congr 2
  ring

/-- The exact unnormalized Gaussian has the standard normal Stein identity. -/
theorem integral_mul_hermiteMehlerGaussian (p : ℝ[X]) :
    (∫ z : ℝ, z * p.eval z * hermiteMehlerGaussian z) =
      ∫ z : ℝ, p.derivative.eval z * hermiteMehlerGaussian z := by
  have hg (z : ℝ) : HasDerivAt hermiteMehlerGaussian (-z * hermiteMehlerGaussian z) z := by
    have hx : HasDerivAt (fun y : ℝ => -y ^ 2 / 2) (-z) z := by
      convert ((hasDerivAt_id z).pow 2).const_mul (-1 : ℝ) |>.div_const 2 using 1
      all_goals dsimp
      all_goals ring_nf
    exact (mul_comm (-z) (hermiteMehlerGaussian z)) ▸ hx.exp
  have hp (z : ℝ) := p.hasDerivAt z
  have hWeighted : Integrable (fun z : ℝ => z * p.eval z * hermiteMehlerGaussian z) := by
    refine (integrable_polynomial_hermiteMehlerGaussian (X * p)).congr ?_
    refine ae_of_all volume fun z => ?_
    change (X * p).eval z * hermiteMehlerGaussian z = _
    rw [eval_mul, eval_X]
  have hNeg : Integrable (fun z : ℝ => p.eval z * (-z * hermiteMehlerGaussian z)) := by
    convert hWeighted.neg using 1
    funext z
    simp only [Pi.neg_apply]
    ring
  have h := integral_mul_deriv_eq_deriv_mul_of_integrable (u := p.eval) (v := hermiteMehlerGaussian)
      (u' := p.derivative.eval) (v' := fun z => -z * hermiteMehlerGaussian z)
      (fun z _ => hp z) (fun z _ => hg z) hNeg
        (integrable_polynomial_hermiteMehlerGaussian p.derivative)
      (integrable_polynomial_hermiteMehlerGaussian p)
  have hNegInt : (∫ z : ℝ, p.eval z * (-z * hermiteMehlerGaussian z)) =
      -(∫ z : ℝ, z * p.eval z * hermiteMehlerGaussian z) := by
    rw [← integral_neg]
    apply integral_congr_ae (ae_of_all volume fun _ => by ring)
  exact neg_inj.mp (hNegInt.symm.trans h)

end

end C187.PassB
