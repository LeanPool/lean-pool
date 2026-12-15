/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import LeanPool.Hilbert16.Proof.Geometry.PerturbationFamily
public import Mathlib.Analysis.Analytic.Polynomial

/-!
# Algebra and zero first jets of the source perturbation formula

Source: `literature/source/Hilbert16_PowerLowerBound_Proof.tex`, §2.3, lines 224–237.
DAG node: `G05_PerturbationAlgebra`. These identities hold for arbitrary polynomial
inputs, including empty edge types, constant factors and vanishing sampler polynomials.
-/

@[expose] public section

noncomputable section

namespace Hilbert16.PerturbationFamily

open Hilbert16Target

variable {E : Type*} (d : Data E)

/-- The concentration factor is a product of three nonnegative sums of squares. -/
theorem concentration_nonneg (z : Plane) :
    0 ≤ MvPolynomial.eval z
      (concentrationPolynomial d.A d.B d.C d.heightProductA d.heightProductB) := by
  simp only [concentrationPolynomial, map_mul, map_add, map_pow, MvPolynomial.eval_X]
  positivity

/-- The source's nonnegative time parameter gives a time factor at least one. -/
theorem timeFactor_one_le (T : ℝ) (hT : 0 ≤ T) (z : Plane) :
    1 ≤ MvPolynomial.eval z (timeFactor d T) := by
  simp only [timeFactor, map_add, map_one, map_mul, MvPolynomial.eval_C]
  exact le_add_of_nonneg_right (mul_nonneg hT (concentration_nonneg d z))

/-- A complementary product vanishes on either of its other components. -/
theorem complement_zero {i c : Component} {z : Plane}
    (hz : MvPolynomial.eval z (componentPolynomial d i) = 0) (hc : c ≠ i) :
    MvPolynomial.eval z (complementProduct d c) = 0 := by
  cases i <;> cases c <;>
    simp_all [componentPolynomial, complementProduct, map_mul]

/-- The square in the source direction kills its value and full real first derivative.
Proof: polynomial evaluation is analytic. Apply the product rule to K*K*P*∂F;
every differential term contains K(z), which vanishes. This avoids identifying formal
partial derivatives with analytic derivatives: ∂F is simply another polynomial here. -/
theorem direction_zero_jet (e : E) (z : Plane)
    (hK : MvPolynomial.eval z (complementProduct d (d.component e)) = 0) :
    fieldValue (direction d e) z = 0 ∧
      fderiv ℝ (fieldValue (direction d e)) z = 0 := by
  have hd (P : MvPolynomial (Fin 2) ℝ) :
      DifferentiableAt ℝ (fun x : Plane ↦ MvPolynomial.eval x P) z :=
    ((AnalyticOnNhd.eval_mvPolynomial P) z (Set.mem_univ z)).differentiableAt
  have hcoord (j : Fin 2) :
      HasFDerivAt (𝕜 := ℝ) (fun x : Plane ↦ fieldValue (direction d e) x j)
        (0 : Plane →L[ℝ] ℝ) z := by
    have hKder := (hd (complementProduct d (d.component e))).hasFDerivAt
    have hPder := (hd (d.P e)).hasFDerivAt
    have hFder := (hd (gradient (componentPolynomial d (d.component e)) j)).hasFDerivAt
    have h := ((hKder.mul hKder).mul hPder).mul hFder
    simpa only [fieldValue, direction, map_mul, map_pow, pow_two, Pi.mul_def, hK,
      zero_mul, zero_smul, add_zero, zero_add, smul_zero] using h
  constructor
  · ext j
    simp [fieldValue, direction, hK]
  · have h : HasFDerivAt (𝕜 := ℝ) (fieldValue (direction d e)) 0 z := by
      simpa using (hasFDerivAt_pi.mpr hcoord)
    exact h.fderiv

/-- All source directions vanish to first order at every component intersection. -/
theorem intersection_zero_jet (z : Plane) (i j : Component) (hij : i ≠ j)
    (hi : MvPolynomial.eval z (componentPolynomial d i) = 0)
    (hj : MvPolynomial.eval z (componentPolynomial d j) = 0) (e : E) :
    fieldValue (direction d e) z = 0 ∧
      fderiv ℝ (fieldValue (direction d e)) z = 0 := by
  apply direction_zero_jet
  by_cases hc : d.component e = i
  · exact complement_zero d hj (hc ▸ hij)
  · exact complement_zero d hi hc

/-- On a component, every direction assigned to another component has zero first jet. -/
theorem offComponent_zero_jet (i : Component) (e : E) (z : Plane)
    (hi : MvPolynomial.eval z (componentPolynomial d i) = 0) (he : d.component e ≠ i) :
    fieldValue (direction d e) z = 0 ∧
      fderiv ℝ (fieldValue (direction d e)) z = 0 :=
  direction_zero_jet d e z (complement_zero d hi he)

/-- The normal forcing is the complementary square times the sampler and the Euclidean
sum of gradient squares. It makes no assertion about the default sup norm on `Plane`. -/
theorem direction_normal (e : E) (z : Plane) :
    (∑ j : Fin 2, MvPolynomial.eval z
      (MvPolynomial.pderiv j (componentPolynomial d (d.component e))) *
      fieldValue (direction d e) z j) =
    MvPolynomial.eval z (complementProduct d (d.component e)) ^ 2 *
      MvPolynomial.eval z (d.P e) *
        ∑ j : Fin 2, MvPolynomial.eval z
          (MvPolynomial.pderiv j (componentPolynomial d (d.component e))) ^ 2 := by
  simp only [fieldValue, direction, gradient, map_mul, map_pow, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- Setting the active parameters to zero preserves the entire field on that component. -/
theorem field_on_component [Fintype E] (X0 : PolynomialVectorField)
    (i : Component) (T : ℝ) (q : E → ℝ) (z : Plane)
    (hi : MvPolynomial.eval z (componentPolynomial d i) = 0)
    (hq : ∀ e, d.component e = i → q e = 0) :
    fieldValue (field d X0 T q) z =
      MvPolynomial.eval z (timeFactor d T) • fieldValue X0 z := by
  classical
  ext j
  simp only [fieldValue, field, map_add, map_mul, map_sum, MvPolynomial.eval_C,
    Pi.smul_apply, smul_eq_mul]
  suffices (∑ e, q e * MvPolynomial.eval z (direction d e j)) = 0 by rw [this, add_zero]
  apply Finset.sum_eq_zero
  intro e _
  by_cases he : d.component e = i
  · simp [hq e he]
  · have hz := congrFun (offComponent_zero_jet d i e z hi he).1 j
    change MvPolynomial.eval z (direction d e j) = 0 at hz
    rw [hz, mul_zero]

/-- The algebraic conclusions of source §2.3, lines 224–237, for any finite set of
polynomial perturbation directions. This packages positivity, fixed first jets,
normal forcing, and the exact field restriction without geometric hypotheses. -/
theorem perturbationAlgebra [Fintype E] :
    (∀ z : Plane,
      0 ≤ MvPolynomial.eval z
      (concentrationPolynomial d.A d.B d.C d.heightProductA d.heightProductB)) ∧
    (∀ T : ℝ, 0 ≤ T → ∀ z : Plane, 1 ≤ MvPolynomial.eval z (timeFactor d T)) ∧
    (∀ (z : Plane) (i j : Component), i ≠ j →
      MvPolynomial.eval z (componentPolynomial d i) = 0 →
      MvPolynomial.eval z (componentPolynomial d j) = 0 → ∀ e : E,
        fieldValue (direction d e) z = 0 ∧ fderiv ℝ (fieldValue (direction d e)) z = 0) ∧
    (∀ (i : Component) (e : E) (z : Plane),
      MvPolynomial.eval z (componentPolynomial d i) = 0 → d.component e ≠ i →
        fieldValue (direction d e) z = 0 ∧ fderiv ℝ (fieldValue (direction d e)) z = 0) ∧
    (∀ (e : E) (z : Plane),
      (∑ j : Fin 2, MvPolynomial.eval z
        (MvPolynomial.pderiv j (componentPolynomial d (d.component e))) *
        fieldValue (direction d e) z j) =
      MvPolynomial.eval z (complementProduct d (d.component e)) ^ 2 *
        MvPolynomial.eval z (d.P e) * ∑ j : Fin 2, MvPolynomial.eval z
          (MvPolynomial.pderiv j (componentPolynomial d (d.component e))) ^ 2) ∧
    (∀ (X0 : PolynomialVectorField) (i : Component) (T : ℝ) (q : E → ℝ) (z : Plane),
      MvPolynomial.eval z (componentPolynomial d i) = 0 →
      (∀ e, d.component e = i → q e = 0) →
        fieldValue (field d X0 T q) z =
          MvPolynomial.eval z (timeFactor d T) • fieldValue X0 z) :=
  ⟨concentration_nonneg d, timeFactor_one_le d, intersection_zero_jet d,
    offComponent_zero_jet d, direction_normal d, field_on_component d⟩

end Hilbert16.PerturbationFamily
