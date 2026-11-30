/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import LeanPool.Hilbert16.Algebra.MvPolynomial.ThreeFactorCofactors
public import LeanPool.Hilbert16.Proof.Geometry.CofactorFlowInvariance
public import LeanPool.Hilbert16.Proof.Geometry.PolynomialJacobian
public import Mathlib.Analysis.ODE.Basic

/-! # Flow invariance of the three polynomial zero curves

Source: `literature/source/Hilbert16_PowerLowerBound_Proof.tex`, §2.2, lines 205–209.
DAG node: `G03_ThreeFactorPolynomialInvariance`.
This module does not import InvariantSaddles, so that the source theorem can use it.
-/

@[expose] public section

noncomputable section
open Set
open Hilbert16Target

namespace Hilbert16

/-- Each factor zero set is preserved along every actual solution of the weighted field.

Source: §2.2, line 209. Obtain the exact polynomial cofactors from
`threeFactorCofactors`. Polynomial evaluation is analytic and hence smooth. Apply
`polynomialJacobian` to a vector field with both entries equal to a scalar factor,
then compose with pair coordinates and a coordinate projection. Its derivative formula
identifies the genuine derivative of that scalar factor with its two formal partials.
Evaluating the polynomial cofactor identity therefore gives DF[V]=KF. Finally apply
`cofactorFlowInvariance`, converting within derivatives on the open solution interval
to ordinary derivatives. No positivity of weights, regular zero level, or completeness
of the ambient flow is required. Singular intersections and either time direction are
included. The existing polynomialJacobian proof obligation remains a dependency. -/
theorem threeFactorPolynomialInvariance (A B C : MvPolynomial (Fin 2) ℝ)
    (w : Fin 3 → MvPolynomial (Fin 2) ℝ) :
    let X : PolynomialVectorField := fun i ↦
      w 0 * B * C * ![-MvPolynomial.pderiv 1 A, MvPolynomial.pderiv 0 A] i +
      w 1 * A * C * ![-MvPolynomial.pderiv 1 B, MvPolynomial.pderiv 0 B] i +
      w 2 * A * B * ![-MvPolynomial.pderiv 1 C, MvPolynomial.pderiv 0 C] i
    let V := fun p : ℝ × ℝ ↦
      (fieldValue X ![p.1, p.2] 0, fieldValue X ![p.1, p.2] 1)
    ∀ (i : Fin 3) (I : Set ℝ), IsOpen I → OrdConnected I →
      ∀ γ : ℝ → ℝ × ℝ, IsIntegralCurveOn γ (fun _ ↦ V) I →
        ∀ t₀ ∈ I, MvPolynomial.eval ![(γ t₀).1, (γ t₀).2] (![A, B, C] i) = 0 →
          ∀ t ∈ I, MvPolynomial.eval ![(γ t).1, (γ t).2] (![A, B, C] i) = 0 := by
  dsimp only
  let X : PolynomialVectorField := fun i ↦
    w 0 * B * C * ![-MvPolynomial.pderiv 1 A, MvPolynomial.pderiv 0 A] i +
    w 1 * A * C * ![-MvPolynomial.pderiv 1 B, MvPolynomial.pderiv 0 B] i +
    w 2 * A * B * ![-MvPolynomial.pderiv 1 C, MvPolynomial.pderiv 0 C] i
  let E := ContinuousLinearEquiv.finTwoArrow ℝ ℝ
  let ev := fun (P : MvPolynomial (Fin 2) ℝ) (p : ℝ × ℝ) ↦
    MvPolynomial.eval (E.symm p) P
  let V := fun p : ℝ × ℝ ↦ E (fieldValue X (E.symm p))
  have hpoly (P : MvPolynomial (Fin 2) ℝ) : ContDiff ℝ 1 (ev P) :=
    (AnalyticOnNhd.eval_mvPolynomial P).contDiff.comp E.symm.contDiff
  have hV : Continuous V :=
    E.continuous.comp ((polynomialJacobian X).1.continuous.comp E.symm.continuous)
  have hderiv (P : MvPolynomial (Fin 2) ℝ) (p v : ℝ × ℝ) :
      fderiv ℝ (ev P) p v =
        MvPolynomial.eval (E.symm p) (MvPolynomial.pderiv 0 P) * v.1 +
          MvPolynomial.eval (E.symm p) (MvPolynomial.pderiv 1 P) * v.2 := by
    have hJ := (polynomialJacobian (fun _ ↦ P)).2.1 (E.symm p)
    have hD := ((hasFDerivAt_apply (0 : Fin 2) (fieldValue (fun _ ↦ P) (E.symm p))).comp
      (E.symm p) hJ.1).comp p
      E.symm.hasFDerivAt
    change HasFDerivAt (ev P) _ p at hD
    rw [hD.fderiv]
    simp [ContinuousLinearMap.comp_apply, Fin.sum_univ_two, E]
  obtain ⟨K, hK⟩ := threeFactorCofactors A B C w
  intro i I hI hIord γ hγ t₀ ht₀ hz
  apply cofactorFlowInvariance (ev (![A, B, C] i)) V (ev (K i))
    (hpoly _) hV (hpoly _).continuous _ I hI hIord γ _ t₀ ht₀ hz
  · intro p
    rw [hderiv]
    have h := congrArg (MvPolynomial.eval (E.symm p)) (hK i)
    change MvPolynomial.eval (E.symm p) (MvPolynomial.pderiv 0 (![A, B, C] i)) *
      MvPolynomial.eval (E.symm p) (X 0) +
      MvPolynomial.eval (E.symm p) (MvPolynomial.pderiv 1 (![A, B, C] i)) *
      MvPolynomial.eval (E.symm p) (X 1) =
      MvPolynomial.eval (E.symm p) (K i) * MvPolynomial.eval (E.symm p) (![A, B, C] i)
    simpa only [X, map_add, map_mul] using h
  · intro t ht
    exact (hγ t ht).hasDerivAt (hI.mem_nhds ht)

end Hilbert16
