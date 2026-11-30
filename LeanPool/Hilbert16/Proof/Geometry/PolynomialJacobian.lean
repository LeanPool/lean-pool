/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import LeanPool.Hilbert16.Target
public import LeanPool.Hilbert16.Analysis.Calculus.MvPolynomialEvalPDeriv
public import Mathlib.Analysis.Analytic.Polynomial
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-!
# The analytic Jacobian of a planar polynomial vector field

Source: `literature/source/Hilbert16_PowerLowerBound_Proof.tex`, §2.4, the final sentence
of `thm:host` (line 280); `coord/PROOF_ROUTE.md`, Section 2, item 5.
DAG node: `G14D_PolynomialJacobian`.

This is the polynomial-calculus bridge needed to interpret the source's return multiplier
using the frozen divergence integral. The vector field and divergence are exactly those
of `Hilbert16Target`. All derivative and matrix data below are explicit local expressions.
-/

@[expose] public section

noncomputable section

open scoped ContDiff

namespace Hilbert16

/-- Every planar polynomial field is smooth, its analytic Jacobian has the formal partial
derivatives as entries, and its trace is the frozen polynomial divergence. The divergence
is continuous and the field has a finite Lipschitz constant on each compact convex set,
in particular on every closed ball.

Source: §2.4, line 280 of `literature/source/Hilbert16_PowerLowerBound_Proof.tex`;
`coord/PROOF_ROUTE.md`, Section 2, item 5; DAG node `G14D_PolynomialJacobian`.
This supplies the calculus underlying the source's final return-map-to-orbit implication.

Proof:

1. For every output index `i`, `AnalyticOnNhd.eval_mvPolynomial` applied to `X i`
   gives real analyticity on the full plane. `AnalyticOnNhd.contDiff` at order infinity
   gives smoothness of this coordinate function. The componentwise `contDiff_pi` theorem
   assembles these conclusions into smoothness of the existing `fieldValue X`.

2. Apply `G14D_EvalPDeriv` to each scalar polynomial `X i` at `z`. It gives derivative
   `sum_j eval z (pderiv j (X i)) • proj j`. That scalar bridge is proved by polynomial
   induction: constants have derivative zero; addition adds derivatives; for `p * X k`
   the product rule gives `eval z p • proj k + z k • L_p(z)`, exactly the formal product
   rule after summing the Kronecker delta from `pderiv j (X k)`. Thus it works even on
   coordinate axes. `hasFDerivAt_pi` assembles the two coordinate derivatives into `J z`.
   `HasFDerivAt.fderiv` identifies the canonical derivative with this explicit map.
   Evaluating its finite sum at `v` and taking coordinate `i` gives the displayed formula.

3. The standard-basis vector `Pi.single j 1` has only its `j` coordinate nonzero.
   Substituting it into the derivative formula gives `J z (Pi.single j 1) i = A z i j`.
   By `LinearMap.toMatrix'_apply` this is the `(i,j)` entry of the matrix of the
   underlying linear map. Matrix extensionality gives the matrix equality. Unfolding
   `Matrix.trace` sums `A z i i`, which is definitionally `Hilbert16Target.divergence X z`.

4. Each `pderiv i (X i)` is itself a real multivariate polynomial. The analytic-to-smooth
   argument of step 1 gives continuity of its evaluation. Continuity of finite sums
   therefore gives continuity of the frozen divergence.

5. Restrict the global smoothness from step 1 to any compact convex set `C` and apply
   `ContDiffOn.exists_lipschitzOnWith` at the nonzero order infinity. This supplies the
   asserted `NNReal` constant without any additional hypothesis on the field. The plane
   `Fin 2 → ℝ` is proper as a finite product of proper real spaces, so `isCompact_closedBall`
   applies. Together with `convex_closedBall`, the compact-convex conclusion gives the
   final closed-ball conclusion for every real radius.

Edge cases: zero and constant fields have zero Jacobian and divergence. For `(x², xy)`,
the matrix is `[[2x, 0], [y, x]]`, with trace `3x`; for `(-y, x)` it is
`[[0, -1], [1, 0]]`, with trace zero. The row index is the output coordinate and the
column index is the differentiated variable. Negative-radius balls are empty and
zero-radius balls are singletons, so both are allowed. Constants may have Lipschitz
constant zero. No global Lipschitz bound or completeness of polynomial flows is asserted.
-/
theorem polynomialJacobian (X : Hilbert16Target.PolynomialVectorField) :
    let A : Hilbert16Target.Plane → Matrix (Fin 2) (Fin 2) ℝ :=
      fun z i j ↦ MvPolynomial.eval z (MvPolynomial.pderiv j (X i))
    let J : Hilbert16Target.Plane →
        (Hilbert16Target.Plane →L[ℝ] Hilbert16Target.Plane) :=
      fun z ↦ ContinuousLinearMap.pi (fun i ↦
        ∑ j : Fin 2, A z i j • (ContinuousLinearMap.proj j :
          Hilbert16Target.Plane →L[ℝ] ℝ))
    ContDiff ℝ ∞ (Hilbert16Target.fieldValue X) ∧
    (∀ z : Hilbert16Target.Plane,
      HasFDerivAt (Hilbert16Target.fieldValue X) (J z) z ∧
      fderiv ℝ (Hilbert16Target.fieldValue X) z = J z ∧
      (∀ (v : Hilbert16Target.Plane) (i : Fin 2),
        (fderiv ℝ (Hilbert16Target.fieldValue X) z v) i =
          ∑ j : Fin 2, MvPolynomial.eval z (MvPolynomial.pderiv j (X i)) * v j) ∧
      LinearMap.toMatrix' (fderiv ℝ (Hilbert16Target.fieldValue X) z).toLinearMap = A z ∧
      Matrix.trace (A z) = Hilbert16Target.divergence X z) ∧
    Continuous (Hilbert16Target.divergence X) ∧
    (∀ C : Set Hilbert16Target.Plane, IsCompact C → Convex ℝ C →
      ∃ K : NNReal, LipschitzOnWith K (Hilbert16Target.fieldValue X) C) ∧
    (∀ (c : Hilbert16Target.Plane) (r : ℝ),
      ∃ K : NNReal, LipschitzOnWith K (Hilbert16Target.fieldValue X) (Metric.closedBall c r)) := by
  dsimp only
  have heval (p : MvPolynomial (Fin 2) ℝ) :
      ContDiff ℝ ∞ (fun z ↦ MvPolynomial.eval z p) :=
    (AnalyticOnNhd.eval_mvPolynomial p).contDiff
  have hsmooth : ContDiff ℝ ∞ (Hilbert16Target.fieldValue X) :=
    contDiff_pi.mpr (fun i ↦ heval (X i))
  have hLip (C : Set Hilbert16Target.Plane) (hC : IsCompact C) (hc : Convex ℝ C) :
      ∃ K : NNReal, LipschitzOnWith K (Hilbert16Target.fieldValue X) C :=
    hsmooth.contDiffOn.exists_lipschitzOnWith (by simp) hc hC
  refine ⟨hsmooth, ?_, ?_, hLip, ?_⟩
  · intro z
    have hD : HasFDerivAt (Hilbert16Target.fieldValue X)
        (ContinuousLinearMap.pi (fun i ↦
          ∑ j : Fin 2, MvPolynomial.eval z (MvPolynomial.pderiv j (X i)) •
            (ContinuousLinearMap.proj j : Hilbert16Target.Plane →L[ℝ] ℝ))) z :=
      hasFDerivAt_pi.mpr (fun i ↦ (evalPDeriv (X i) z).1)
    refine ⟨hD, hD.fderiv, ?_, ?_, rfl⟩
    · intro v i
      rw [hD.fderiv]
      simp only [ContinuousLinearMap.pi_apply, sum_apply, smul_apply,
        ContinuousLinearMap.proj_apply, smul_eq_mul]
    · ext i j
      rw [LinearMap.toMatrix'_apply]
      change (fderiv ℝ (Hilbert16Target.fieldValue X) z (Pi.single j 1)) i = _
      rw [hD.fderiv]
      fin_cases j <;> simp [ContinuousLinearMap.pi_apply, smul_apply]
  · exact continuous_finsetSum _ (fun i _ ↦ (heval (MvPolynomial.pderiv i (X i))).continuous)
  · intro c r
    exact hLip (Metric.closedBall c r) (isCompact_closedBall c r) (convex_closedBall c r)

end Hilbert16
