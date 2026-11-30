/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Const
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.Calculus.FDeriv.Mul

/-!
# The analytic derivative of multivariate polynomial evaluation

Source: `literature/source/Hilbert16_PowerLowerBound_Proof.tex`, §2.2, lines 209–213,
and §2.4, line 280; `coord/PROOF_ROUTE.md`, Section 2, item 5.
DAG node: `G14D_EvalPDeriv`.

The source's algebraic partial derivatives describe the actual Fréchet derivative
of evaluation. This scalar identity supplies the coordinate derivatives needed by
the polynomial Jacobian and cofactor calculations.
-/

@[expose] public section

noncomputable section

namespace Hilbert16

/-- Evaluation of a real multivariate polynomial has the derivative given by its
formal partials, both as a continuous linear map and on every direction.

Source: §2.2, lines 209–213, and §2.4, line 280 of
`literature/source/Hilbert16_PowerLowerBound_Proof.tex`; DAG node `G14D_EvalPDeriv`.

Proof:

1. Give sigma a Fintype enumeration and work classically for decidable equality. Put E=sigma→ℝ
   with its existing finite Pi norm. For each p and z define L_p(z) locally as the finite sum of
   eval z (pderiv j p) times the continuous linear coordinate projection proj j. Finite addition
   and real scalar multiplication preserve continuous linear maps, so this is already an element
   of E→L[ℝ]ℝ. On a vector v its value is sum_j eval z (pderiv j p)*v j. This follows by
   evaluating sums and scalar multiples and using proj j v=v j; no norm or gradient is redefined.

2. Use the motive P(p): for every z:E, HasFDerivAt (fun w↦eval w p) (L_p(z)) z.
   M_G14D_PolynomialInduction reduces this to constants, addition and right multiplication by X k.
   The following cases prove this motive, so their hypotheses apply at the arbitrary z currently
   fixed in each case. No nonempty-index hypothesis or restriction to points with nonzero
   coordinates is introduced.

3. For p=C a, evaluation is the constant function a by MvPolynomial.eval_C, and pderiv j (C a)=0
   by pderiv_C. Every coefficient in L_(C a)(z) is zero, so L_(C a)(z)=0. M_G14D_ConstantFDeriv
   gives the desired derivative. This handles a=0 as well.

4. For every j, additivity of the derivation pderiv j gives pderiv j (p+q)=pderiv j p+pderiv j q.
   Evaluation is a ring homomorphism, so the coefficient becomes eval z (pderiv j p)+eval z
   (pderiv j q). Distribute scalar multiplication and the finite sum, or evaluate both linear maps
   on arbitrary v, to obtain L_(p+q)(z)=L_p(z)+L_q(z). Also eval w (p+q)=eval w p+eval w q for
   every w.

5. At arbitrary z use the two induction hypotheses and M_G14D_AddFDeriv. It gives the derivative
   L_p(z)+L_q(z) of the sum of evaluations. The two identities in step 4 identify both the
   function and derivative with those prescribed for p+q, completing the addition case.

6. For p*X k, the formal product rule pderiv_mul gives pderiv j(p*X k)=(pderiv j p)*X k+p*pderiv
   j(X k). Using eval_X and pderiv_X, its value at z is eval z(pderiv j p)*z k+eval z
   p*delta_(j,k), where delta is 1 when j=k and 0 otherwise. The pinned pderiv_X formula is
   Pi.single j 1 k; the two equality cases give precisely this delta. Therefore for every v,
   L_(p*X k)(z)(v) equals z k*sum_j(eval z(pderiv j p)*v j)+eval z p*v k. The delta sum is
   evaluated over univ, which contains k; all other terms vanish. By continuous-linear-map
   extensionality this is z k • L_p(z)+eval z p • proj k. Commuting the two summands gives eval z
   p • proj k+z k • L_p(z), the order used in the analytic product rule. The calculation uses only
   the formal derivation rules and finite real ring algebra; it never divides by z k.

7. At arbitrary z the induction hypothesis gives the derivative L_p(z) of eval p.
   M_G14D_CoordinateFDeriv gives the derivative proj k of w↦w k. Apply M_G14D_MulFDeriv to get the
   derivative eval z p • proj k+z k • L_p(z) for their product. MvPolynomial.eval_mul and eval_X
   identify that product with eval(p*X k), and step 6 identifies the derivative with L_(p*X k)(z).
   This completes the last induction case.

8. The induction yields HasFDerivAt for every p,z. M_G14D_FDerivIdentification gives fderiv ℝ (fun
   w↦eval w p) z=L_p(z) as continuous linear maps. Apply both sides to any v and use the value
   computed in step 1. This proves the stated sum of partial-derivative evaluations times v j. The
   HasFDerivAt conclusion is retained to let PolynomialJacobian assemble output coordinates using
   hasFDerivAt_pi; no global analyticity result or vector-field Jacobian theorem is needed for
   this scalar proof.

The finite index type may be empty. The ambient space has its existing Pi norm;
no inner product, nonempty-index assumption or nonzero-coordinate assumption is used.
For the vector-field application take `σ = Fin 2` and `p = X i`; the summation index
is the input coordinate, while `i` is the output coordinate of the field.
-/
theorem evalPDeriv {σ : Type*} [Fintype σ] (p : MvPolynomial σ ℝ) (z : σ → ℝ) :
    let L : (σ → ℝ) →L[ℝ] ℝ :=
      ∑ j : σ, MvPolynomial.eval z (MvPolynomial.pderiv j p) •
        (ContinuousLinearMap.proj j : (σ → ℝ) →L[ℝ] ℝ)
    HasFDerivAt (fun w ↦ MvPolynomial.eval w p) L z ∧
      ∀ v : σ → ℝ, (fderiv ℝ (fun w ↦ MvPolynomial.eval w p) z) v =
        ∑ j : σ, MvPolynomial.eval z (MvPolynomial.pderiv j p) * v j := by
  classical
  let L (q : MvPolynomial σ ℝ) : (σ → ℝ) →L[ℝ] ℝ :=
    ∑ j : σ, MvPolynomial.eval z (MvPolynomial.pderiv j q) •
      (ContinuousLinearMap.proj j : (σ → ℝ) →L[ℝ] ℝ)
  have h (q : MvPolynomial σ ℝ) :
      HasFDerivAt (fun w ↦ MvPolynomial.eval w q) (L q) z := by
    induction q using MvPolynomial.induction_on with
    | C a =>
      simpa [L, MvPolynomial.pderiv_C] using (hasFDerivAt_const (𝕜 := ℝ) a z)
    | add q r hq hr =>
      simpa [L, Pi.add_def, add_smul, Finset.sum_add_distrib] using hq.add hr
    | mul_X q k hq =>
      have hL : L (q * MvPolynomial.X k) =
          MvPolynomial.eval z q • ContinuousLinearMap.proj k + z k • L q := by
        ext v
        simp [L, sum_apply, smul_apply, Pi.single_apply,
          apply_ite, mul_add, Finset.sum_add_distrib,
          Finset.mul_sum, mul_comm, mul_left_comm]
      rw [hL]
      simpa only [map_mul, MvPolynomial.eval_X, Pi.mul_def] using
        hq.mul (hasFDerivAt_apply (𝕜 := ℝ) k z)
  refine ⟨h p, fun v ↦ ?_⟩
  rw [(h p).fderiv]
  simp only [L, sum_apply, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]

end Hilbert16
