/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.CyclicCompressionKMS.C126FullChargeInduction
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Topology.Algebra.InfiniteSum.Ring

/-!
# C126 full-charge polynomial and exponential separation

Compilation and ordinary axiom-audit evidence are recorded in the adjacent
private compiler packet. This focused bridge is not a whole-LVE verdict.

The input is separation of EVERY power of the FULL matrix Q. For any finite
complex polynomial, sandwich its coefficient sum term by term. For the entire
exponential, use the convergent series in the finite complex matrix algebra;
continuous left and right multiplication carry its HasSum to the cross block.
Every summand vanishes, so uniqueness of the sum gives zero.

No statement replaces Q^n by a power of a compression. There is no hypothesis
that recurrent support P commutes with Q. The analytic bridge itself works for
any finite complex Q; Hermiticity remains in the upstream physical hypotheses.
One full generator/exponential is treated at a time. No product of compressed
local exponentials, represented-group identification or residual-output theorem
is asserted here.

The L-infinity operator norm supplies a submultiplicative NormedRing and
NormedAlgebra on finite matrices. Completeness comes from the finite product of
complete complex spaces. The exponential is Mathlib's full matrix exponential
`NormedSpace.exp`, whose definition is independent of the selected matrix norm.
No Nonempty C assumption is added: the inspected operator NormedRing and
NormedAlgebra instances, and the HasSum exponential theorem, do not require it.
-/

@[expose] public section

open scoped BigOperators Matrix.Norms.Operator

namespace C126FullChargeFunctionalCalculus

variable {C : Type*} [Fintype C] [DecidableEq C]

/-- Any finite coefficient sum in the FULL Q has vanishing cross block.
The n=0 hypothesis includes the constant term. -/
theorem full_finite_sum_separation
    (Pa Q Pb : Matrix C C ℂ)
    (hm : ∀ n : ℕ, Pa * Q ^ n * Pb = 0)
    (s : Finset ℕ) (a : ℕ → ℂ) :
    Pa * (∑ n ∈ s, a n • Q ^ n) * Pb = 0 := by
  simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul,
    hm, smul_zero, Finset.sum_const_zero]

/-- Usual polynomial evaluation occurs in the FULL matrix algebra. -/
theorem full_polynomial_separation
    (Pa Q Pb : Matrix C C ℂ)
    (hm : ∀ n : ℕ, Pa * Q ^ n * Pb = 0)
    (p : Polynomial ℂ) :
    Pa * Polynomial.aeval Q p * Pb = 0 := by
  rw [Polynomial.aeval_eq_sum_range]
  exact full_finite_sum_separation Pa Q Pb hm _ _

/-- Scaling the full charge preserves every full-power separation. -/
theorem full_scaled_power_separation
    (Pa Q Pb : Matrix C C ℂ)
    (hm : ∀ n : ℕ, Pa * Q ^ n * Pb = 0)
    (z : ℂ) :
    ∀ n : ℕ, Pa * (z • Q) ^ n * Pb = 0 := by
  intro n
  simp only [smul_pow, Matrix.mul_smul, Matrix.smul_mul, hm, smul_zero]

/-- The entire exponential bridge, via an actual convergent FULL-matrix series.
Neither a convergence premise nor the desired exponential separation is assumed. -/
theorem full_exponential_separation
    (Pa Q Pb : Matrix C C ℂ)
    (hm : ∀ n : ℕ, Pa * Q ^ n * Pb = 0)
    (z : ℂ) :
    Pa * NormedSpace.exp (z • Q) * Pb = 0 := by
  have hs :
      HasSum (fun n : ℕ => ((Nat.factorial n : ℂ)⁻¹) • (z • Q) ^ n)
        (NormedSpace.exp (z • Q)) :=
    NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) (z • Q)
  have hcross := (hs.mul_left Pa).mul_right Pb
  have hscaled := full_scaled_power_separation Pa Q Pb hm z
  have hzero : HasSum (fun _ : ℕ => (0 : Matrix C C ℂ))
      (Pa * NormedSpace.exp (z • Q) * Pb) := by
    simpa only [Matrix.mul_smul, Matrix.smul_mul, hscaled, smul_zero] using hcross
  exact hzero.unique hasSum_zero

/-- Physical one-parameter specialization. Q is still the full charge matrix. -/
theorem full_charge_one_parameter_separation
    (Pa Q Pb : Matrix C C ℂ)
    (hm : ∀ n : ℕ, Pa * Q ^ n * Pb = 0)
    (t : ℝ) :
    Pa * NormedSpace.exp (((-Complex.I) * (t : ℂ)) • Q) * Pb = 0 :=
  full_exponential_separation Pa Q Pb hm ((-Complex.I) * (t : ℂ))

section JoinAcceptedInduction

variable {E : Type*} [Fintype E] [DecidableEq E]
variable (h : C126FullChargeInduction.Hypotheses (C := C) (E := E))

/-- Direct polynomial consequence of the exact accepted physical interfaces. -/
theorem full_charge_polynomial_of_induction (p : Polynomial ℂ) :
    h.Pa * Polynomial.aeval h.Q p * h.Pb = 0 :=
  full_polynomial_separation h.Pa h.Q h.Pb
    (C126FullChargeInduction.full_charge_offSector_all_moments h) p

/-- Direct entire-exponential consequence of the accepted all-power induction.
All original physical hypotheses remain in h; no compressed-support invariance
or exponential conclusion is added as an interface. -/
theorem full_charge_exponential_of_induction (z : ℂ) :
    h.Pa * NormedSpace.exp (z • h.Q) * h.Pb = 0 :=
  full_exponential_separation h.Pa h.Q h.Pb
    (C126FullChargeInduction.full_charge_offSector_all_moments h) z

/-- Original Lemma 1, Eq. (2), conditional on the exact accepted h interfaces. -/
theorem full_charge_one_parameter_of_induction (t : ℝ) :
    h.Pa * NormedSpace.exp (((-Complex.I) * (t : ℂ)) • h.Q) * h.Pb = 0 :=
  full_charge_exponential_of_induction h ((-Complex.I) * (t : ℂ))

end JoinAcceptedInduction

end C126FullChargeFunctionalCalculus
