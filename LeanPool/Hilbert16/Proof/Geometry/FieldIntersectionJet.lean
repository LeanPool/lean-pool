/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import LeanPool.Hilbert16.Proof.Geometry.PerturbationAlgebra

/-!
# The full perturbed first jet at a component intersection

Source: `literature/source/Hilbert16_PowerLowerBound_Proof.tex`, §2.3, lines 229–237.
DAG node: `G05_FieldIntersectionJet`. The base field only needs to vanish at the point;
no hyperbolicity, positivity, or source-grid hypothesis is needed for this algebraic identity.
-/

@[expose] public section

noncomputable section
namespace Hilbert16.PerturbationFamily
open Hilbert16Target
variable {E : Type*} (d : Data E)

/-- At an intersection equilibrium, the entire perturbed field has the first jet of
`h_T X0`, for every splitting parameter and every real time parameter.

Source: §2.3, lines 229–237; DAG node `G05_PerturbationAlgebra`.
Proof: every direction and its derivative vanish by `intersection_zero_jet`. The finite
weighted sum therefore has zero first jet. In the product rule for `h_T X0`, the term
containing the derivative of `h_T` vanishes because `X0(z)=0`. The remaining term is
exactly `h_T(z)` times the derivative of `X0`. No positivity or saddle assumption is needed.
-/
theorem field_intersection_jet [Fintype E] (X0 : PolynomialVectorField)
    (T : ℝ) (q : E → ℝ) (z : Plane) (i j : Component) (hij : i ≠ j)
    (hi : MvPolynomial.eval z (componentPolynomial d i) = 0)
    (hj : MvPolynomial.eval z (componentPolynomial d j) = 0)
    (hX : fieldValue X0 z = 0) :
    fieldValue (field d X0 T q) z = 0 ∧
      fderiv ℝ (fieldValue (field d X0 T q)) z =
        MvPolynomial.eval z (timeFactor d T) • fderiv ℝ (fieldValue X0) z := by
  classical
  have hd (P : PolynomialVectorField) : DifferentiableAt ℝ (fieldValue P) z := by
    apply differentiableAt_pi.mpr
    intro k
    exact ((AnalyticOnNhd.eval_mvPolynomial (P k)) z (Set.mem_univ z)).differentiableAt
  have hY (e : E) := intersection_zero_jet d z i j hij hi hj e
  have heq : fieldValue (field d X0 T q) =
      fun x ↦ MvPolynomial.eval x (timeFactor d T) • fieldValue X0 x +
        ∑ e, q e • fieldValue (direction d e) x := by
    funext x k
    simp [fieldValue, field, Finset.sum_apply]
  rw [heq]
  constructor
  · simp [hX, fun e ↦ (hY e).1]
  · have htime :=
      ((AnalyticOnNhd.eval_mvPolynomial (timeFactor d T)) z (Set.mem_univ z)).differentiableAt
    have hbase : HasFDerivAt
        (fun x ↦ MvPolynomial.eval x (timeFactor d T) • fieldValue X0 x)
        (MvPolynomial.eval z (timeFactor d T) • fderiv ℝ (fieldValue X0) z) z := by
      simpa [hX] using htime.hasFDerivAt.smul (hd X0).hasFDerivAt
    have hsum : HasFDerivAt (fun x ↦ ∑ e, q e • fieldValue (direction d e) x)
        (0 : Plane →L[ℝ] Plane) z := by
      have he (e : E) : HasFDerivAt (fun x ↦ q e • fieldValue (direction d e) x)
          (0 : Plane →L[ℝ] Plane) z := by
        simpa [(hY e).2] using ((hd (direction d e)).hasFDerivAt.const_smul (q e))
      simpa using (HasFDerivAt.sum (u := Finset.univ) (fun e _ ↦ he e))
    simpa only [Pi.add_def, add_zero] using (hbase.add hsum).fderiv

end Hilbert16.PerturbationFamily
