/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import LeanPool.Hilbert16.Algebra.MvPolynomial.ThreeFactorCofactors
public import LeanPool.Hilbert16.Analysis.Calculus.MvPolynomialEvalPDeriv
public import LeanPool.Hilbert16.Proof.Geometry.HostSourceAlgebra

/-! # Continuous cofactors of the nominal source field

Source: §2.2, line 209. The exact polynomial identity is transferred to the
actual defining factors on the frozen target's plane.
-/

@[expose] public section

noncomputable section
namespace Hilbert16.HostSourceFamily
open Hilbert16Target

/-- Each actual defining factor satisfies a cofactor identity for the nominal field.
Source: §2.2, line 209, and §2.3, lines 234–237.

Proof: Absorb the polynomial time factor into all three source weights. Apply the
three-factor polynomial identity, evaluate it, and use the formal-partial formula
for the Fréchet derivative of polynomial evaluation. Identify the evaluated source
polynomials with A, B, C by eval_component and the standard plane equivalence.
The coefficients are polynomial evaluations, hence continuous. No sign assumption
on T or the weights is required for this tangency identity. -/
theorem nominalFactorCofactors {s : ℕ} (d : Data s) (T : ℝ) :
    ∃ K : Fin 3 → Plane → ℝ, (∀ i, Continuous (K i)) ∧
      ∀ (i : Fin 3) (z : Plane),
        fderiv ℝ (fun y ↦ ChebyshevGeometry.factor s i ((finTwoArrowEquiv ℝ) y)) z
          (parameterField d T 0 z) =
        K i z * ChebyshevGeometry.factor s i ((finTwoArrowEquiv ℝ) z) := by
  let p := perturbationData d
  let F : Fin 3 → MvPolynomial (Fin 2) ℝ := ![p.A, p.B, p.C]
  let w : Fin 3 → MvPolynomial (Fin 2) ℝ :=
    fun i ↦ PerturbationFamily.timeFactor p T *
      (![weight d .A 0, weight d .B 0, weight d .C 0] i)
  obtain ⟨K, hK⟩ := threeFactorCofactors p.A p.B p.C w
  have hfield (j : Fin 2) : polynomialField d T 0 0 j =
      w 0 * p.B * p.C * ![-MvPolynomial.pderiv 1 p.A, MvPolynomial.pderiv 0 p.A] j +
      w 1 * p.A * p.C * ![-MvPolynomial.pderiv 1 p.B, MvPolynomial.pderiv 0 p.B] j +
      w 2 * p.A * p.B * ![-MvPolynomial.pderiv 1 p.C, MvPolynomial.pderiv 0 p.C] j := by
    fin_cases j <;>
      simp [polynomialField, PerturbationFamily.field, unperturbedField,
        PerturbationFamily.complementProduct, rotatedGradient, PerturbationFamily.gradient,
        w, p] <;> ring
  have hcofactor (i : Fin 3) (z : Plane) :
      fderiv ℝ (fun y ↦ MvPolynomial.eval y (F i)) z (parameterField d T 0 z) =
        MvPolynomial.eval z (K i) * MvPolynomial.eval z (F i) := by
    rw [(evalPDeriv _ z).2]
    have hi := congrArg (MvPolynomial.eval z) (hK i)
    simpa only [F, Fin.sum_univ_two, parameterField, field, fieldValue, Prod.fst_zero,
      Prod.snd_zero, hfield, map_add, map_mul] using hi
  have hcoords (z : Plane) :
      InvariantSaddles.coordinates ((finTwoArrowEquiv ℝ) z) = z := by
    ext j
    fin_cases j <;> rfl
  have heval (i : Fin 3) (z : Plane) :
      MvPolynomial.eval z (F i) =
        ChebyshevGeometry.factor s i ((finTwoArrowEquiv ℝ) z) := by
    let c : Fin 3 → PerturbationFamily.Component := ![.A, .B, .C]
    have h := eval_component d (c i) ((finTwoArrowEquiv ℝ) z)
    rw [hcoords] at h
    fin_cases i <;> simpa [F, c, p, PerturbationFamily.componentPolynomial,
      ChebyshevGeometry.factor, SamplingData.componentValue] using h
  refine ⟨fun i z ↦ MvPolynomial.eval z (K i),
    fun i ↦ (AnalyticOnNhd.eval_mvPolynomial (K i)).continuous, ?_⟩
  intro i z
  rw [← funext (heval i), hcofactor, heval]

end Hilbert16.HostSourceFamily
