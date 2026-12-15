/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C187.C187HermitePolynomialSpan
public import LeanPool.C187.C187HarmonicMehlerAxis

/-! # Backward Hermite transport -/

@[expose] public section

open MeasureTheory Polynomial
open scoped BigOperators

namespace C187.PassB

noncomputable section

/-- The finite inverse Ornstein–Uhlenbeck transform of a centered monomial. -/
def inverseMehlerMonomial (ω t ξ : ℝ) (n : ℕ) (y : ℝ) : ℝ :=
  ((Real.sqrt (Mehler.scale ω t) / Mehler.drift ω t) ^ n) *
    mehlerHermiteValue n ((y - Mehler.drift ω t * ξ) / Real.sqrt (Mehler.scale ω t))

private theorem integral_hermiteMehlerGaussian_mass :
    (∫ z : ℝ, hermiteMehlerGaussian z) = Real.sqrt (2 * Real.pi) := by
  have h := integral_gaussian (1 / 2 : ℝ)
  convert h using 1
  · apply integral_congr_ae
    refine ae_of_all _ fun z => ?_
    change Real.exp (-z ^ 2 / 2) = Real.exp (-(1 / 2 : ℝ) * z ^ 2)
    congr 1
    ring
  · congr 1
    ring

/-- The inverse polynomial is sent to the literal centered power by positive-time
Mehler integration, with the ground-state energy factor. -/
theorem integral_harmonicMehler_inverseMonomial {ω t : ℝ} (hω : 0 < ω) (ht : 0 < t)
    (ξ x : ℝ) (n : ℕ) :
    (∫ y, harmonicMehlerAxis ω t x y *
      (inverseMehlerMonomial ω t ξ n y * Real.exp (-ω / 2 * y ^ 2))) =
      Real.exp (-ω * t / 2) * (Real.exp (-ω / 2 * x ^ 2) * (x - ξ) ^ n) := by
  let q := Mehler.drift ω t
  let σ := Real.sqrt (Mehler.scale ω t)
  let C := Real.exp (-ω * t / 2 - ω * x ^ 2 / 2) / (σ * Real.sqrt (2 * Real.pi))
  let B := (σ / q) ^ n
  let c := q * (x - ξ) / σ
  let F (y : ℝ) := harmonicMehlerAxis ω t x y *
    (inverseMehlerMonomial ω t ξ n y * Real.exp (-ω / 2 * y ^ 2))
  have hσ : 0 < σ := Real.sqrt_pos.mpr (Mehler.scale_pos hω ht)
  have hq : 0 < q := Real.exp_pos _
  have hSub (z : ℝ) : F (q * x + σ * z) =
      B * C * (mehlerHermiteValue n (c + 1 * z) * hermiteMehlerGaussian z) := by
    have hArg : (q * x + σ * z - q * ξ) / σ = c + 1 * z := by
      unfold c
      field_simp [hσ.ne']
      ring
    have hground := harmonicMehlerAxis_ground_subst hω ht x z
    change harmonicMehlerAxis ω t x (q * x + σ * z) *
      Real.exp (-ω / 2 * (q * x + σ * z) ^ 2) = C * hermiteMehlerGaussian z at hground
    change harmonicMehlerAxis ω t x (q * x + σ * z) *
      (B * mehlerHermiteValue n ((q * x + σ * z - q * ξ) / σ) *
        Real.exp (-ω / 2 * (q * x + σ * z) ^ 2)) = _
    rw [hArg]
    calc
      _ = (harmonicMehlerAxis ω t x (q * x + σ * z) *
          Real.exp (-ω / 2 * (q * x + σ * z) ^ 2)) *
          (B * mehlerHermiteValue n (c + 1 * z)) := by ring
      _ = _ := by rw [hground]; ring
  have hChange : (∫ z, F (q * x + σ * z)) = σ⁻¹ * ∫ y, F y := by
    rw [Measure.integral_comp_mul_left (fun y => F (q * x + y)) σ,
      integral_add_left_eq_self, abs_of_pos (inv_pos.mpr hσ), smul_eq_mul]
  have hApply : (∫ z, F (q * x + σ * z)) = (B * C) * mehlerHermiteMoment c 1 n := by
    rw [mehlerHermiteMoment, ← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ hSub)
  change (∫ y, F y) = _
  calc
    _ = σ * (σ⁻¹ * (∫ y, F y)) := by rw [← mul_assoc, mul_inv_cancel₀ hσ.ne', one_mul]
    _ = σ * (B * C * mehlerHermiteMoment c 1 n) := congrArg (σ * ·) (hChange.symm.trans hApply)
    _ = _ := by
      rw [mehlerHermiteMoment_unit_shift, integral_hermiteMehlerGaussian_mass]
      have hBc : B * c ^ n = (x - ξ) ^ n := by
        unfold B c
        rw [← mul_pow]
        congr 1
        field_simp [hσ.ne', hq.ne']
      calc
        _ = (σ * C * Real.sqrt (2 * Real.pi)) * (B * c ^ n) := by ring
        _ = _ := by
          rw [hBc]
          unfold C
          rw [Real.exp_sub]
          rw [show ω * x ^ 2 / 2 = -(-ω / 2 * x ^ 2) by ring, Real.exp_neg]
          field_simp [hσ.ne', Real.sqrt_ne_zero'.mpr (by positivity : 0 < 2 * Real.pi),
            Real.exp_ne_zero]

private theorem inverseMehlerMonomial_polynomial (ω t : ℝ)
    (ξ : ℝ) (n : ℕ) :
    ∃ P : ℝ[X], P.natDegree ≤ n ∧ ∀ z, P.eval z = inverseMehlerMonomial ω t ξ n z := by
  let q := Mehler.drift ω t
  let σ := Real.sqrt (Mehler.scale ω t)
  let B := (σ / q) ^ n
  let P := Polynomial.C B * realScaledHermitePolynomial (-(q * ξ) / σ) σ⁻¹ n
  refine ⟨P, ?_, ?_⟩
  · unfold P
    apply natDegree_mul_le.trans
    rw [natDegree_C, zero_add]
    exact natDegree_realScaledHermitePolynomial_le _ _ _
  · intro z
    unfold P inverseMehlerMonomial mehlerHermiteValue
    rw [eval_mul, eval_C, eval_realScaledHermitePolynomial]
    rw [show -(q * ξ) / σ + σ⁻¹ * z = (z - q * ξ) / σ by ring]

/-- The finite backward oscillator evolution of an occupied expansion of
the centered power is exactly the translated Hermite weighted Gaussian. -/
theorem backward_occupied_expansion_eq_inverseMonomial {n : ℕ} {ω t : ℝ}
    (hω : 0 < ω) (ht : 0 < t) (ξ A : ℝ) (c : Fin (n + 1) → ℝ)
    (hc : ∀ x, (∑ j, c j * normalizedHermiteOrbital ω j x) =
      A * (Real.exp (-ω / 2 * x ^ 2) * (x - ξ) ^ n)) (z : ℝ) :
    (∑ j, c j * Real.exp (t * ((j : ℕ) : ℝ) * ω) * normalizedHermiteOrbital ω j z) =
      A * (inverseMehlerMonomial ω t ξ n z * Real.exp (-ω / 2 * z ^ 2)) := by
  obtain ⟨P, hP, hEval⟩ := inverseMehlerMonomial_polynomial ω t ξ n
  obtain ⟨d, hd⟩ := polynomialGaussian_mem_occupiedSpan (n := n) hω (Polynomial.C A * P)
    (natDegree_mul_le.trans (by rw [natDegree_C, zero_add]; exact hP))
  have hD (y : ℝ) : (∑ j, d j * normalizedHermiteOrbital ω j y) =
      A * (inverseMehlerMonomial ω t ξ n y * Real.exp (-ω / 2 * y ^ 2)) := by
    rw [hd, Polynomial.eval_mul, Polynomial.eval_C, hEval, mul_assoc]
  let e (j : Fin (n + 1)) := Real.exp (-t * (((j : ℕ) : ℝ) + 1 / 2) * ω)
  let E := Real.exp (-ω * t / 2)
  have hE : E ≠ 0 := Real.exp_ne_zero _
  have hpair (x : ℝ) : (∑ j, (d j * e j) * normalizedHermiteOrbital ω j x) =
      E * (∑ j, c j * normalizedHermiteOrbital ω j x) := by
    let K := harmonicMehlerAxis ω t x
    have hrow (j : Fin (n + 1)) := harmonicMehlerAxis_normalizedHermite hω ht j x
    have hterm (j : Fin (n + 1)) : (d j * e j) * normalizedHermiteOrbital ω j x =
        ∫ y, d j * (K y * normalizedHermiteOrbital ω j y) := by
      rw [integral_const_mul, (hrow j).2]
      unfold e
      ring_nf
    simp_rw [hterm]
    rw [← integral_finsetSum _ fun j _ => (hrow j).1.const_mul (d j)]
    have hfun (y : ℝ) : (∑ j, d j * (K y * normalizedHermiteOrbital ω j y)) =
        A * (K y * (inverseMehlerMonomial ω t ξ n y * Real.exp (-ω / 2 * y ^ 2))) := by
      simp_rw [mul_left_comm (d _) (K y), ← Finset.mul_sum, hD, mul_left_comm (K y) A]
    change (∫ y, ∑ j, d j * (K y * normalizedHermiteOrbital ω j y)) = _
    simp_rw [hfun]
    rw [integral_const_mul, integral_harmonicMehler_inverseMonomial hω ht ξ x n, hc]
    dsimp only [E]
    ring
  have heq : (fun j => d j * e j) = fun j => E * c j :=
    occupiedOrbital_coefficients_unique hω _ _ fun x => by
      simpa only [mul_assoc, ← Finset.mul_sum] using hpair x
  rw [← hD]
  apply Finset.sum_congr rfl
  intro j _
  have hj := congrFun heq j
  have hExp : e j * Real.exp (t * ((j : ℕ) : ℝ) * ω) = E := by
    unfold e E
    rw [← Real.exp_add]
    congr 1
    ring
  have hEq : d j = c j * Real.exp (t * ((j : ℕ) : ℝ) * ω) := by
    apply mul_right_cancel₀ (show e j ≠ 0 from Real.exp_ne_zero _)
    rw [show d j * e j = E * c j from hj, mul_assoc, mul_comm (Real.exp _) (e j), hExp, mul_comm]
  rw [hEq]

end

end C187.PassB
