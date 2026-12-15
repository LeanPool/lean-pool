/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import LeanPool.Hilbert16.Proof.Geometry.HostSourceAlgebra
public import LeanPool.Hilbert16.Proof.Geometry.PolynomialJacobian

/-!
# Positivity of the source normal prefactor on open edges

Source: `literature/source/Hilbert16_PowerLowerBound_Proof.tex`, §2.3, lines 244–250.
DAG node: `G05_HostNormalPrefactor`.
-/

@[expose] public section

noncomputable section
namespace Hilbert16.HostSourceFamily
open Hilbert16Target

/-- The component labels of the perturbation constructor in geometric factor order. -/
def factorLabel (i : Fin 3) : PerturbationFamily.Component :=
  ![.A, .B, .C] i

/-- The source polynomial evaluations agree with the geometric factors, in their order. -/
theorem eval_factor {s : ℕ} (d : Data s) (i : Fin 3) (x : ℝ × ℝ) :
    MvPolynomial.eval (InvariantSaddles.coordinates x)
      (PerturbationFamily.componentPolynomial (perturbationData d) (factorLabel i)) =
        ChebyshevGeometry.factor s i x := by
  fin_cases i <;> simpa [factorLabel, ChebyshevGeometry.factor,
    SamplingData.componentValue] using eval_component d _ x

/-- The active perturbation label is the label of the geometry's active factor. -/
theorem component_factorLabel {s : ℕ} (d : Data s) (e : Edge s) :
    (perturbationData d).component e = factorLabel (d.labeling.geometry.active e) := by
  change component d.labeling.geometry e = _
  unfold component
  generalize d.labeling.geometry.active e = i
  fin_cases i <;> rfl

/-- Vanishing formal partial derivatives force the geometric gradient to vanish.
Source: the polynomial gradient used in §§2.1–2.3. Apply `polynomialJacobian` to the
constant-output field with both coordinates equal to the selected factor. Compose its
zero derivative with the pair-coordinate map, then project the first output coordinate.
The resulting zero derivative is that of the original scalar factor by `eval_factor`. -/
theorem gradient_zero_of_partials_zero {s : ℕ} (d : Data s) (i : Fin 3) (x : ℝ × ℝ)
    (h : ∀ j : Fin 2, MvPolynomial.eval (InvariantSaddles.coordinates x)
      (MvPolynomial.pderiv j
        (PerturbationFamily.componentPolynomial (perturbationData d) (factorLabel i))) = 0) :
    ChebyshevGeometry.gradient s i x = 0 := by
  let F := PerturbationFamily.componentPolynomial (perturbationData d) (factorLabel i)
  let C : (ℝ × ℝ) →L[ℝ] Plane := ContinuousLinearMap.pi
    ![ContinuousLinearMap.fst ℝ ℝ ℝ, ContinuousLinearMap.snd ℝ ℝ ℝ]
  have hC (y : ℝ × ℝ) : C y = InvariantSaddles.coordinates y := by
    ext j
    fin_cases j <;> rfl
  have hJ := ((polynomialJacobian (fun _ : Fin 2 ↦ F)).2.1
    (InvariantSaddles.coordinates x)).1
  have hzero : HasFDerivAt (𝕜 := ℝ) (fieldValue (fun _ : Fin 2 ↦ F)) 0
      (InvariantSaddles.coordinates x) := by
    simpa [h, F] using hJ
  have hcoords : HasFDerivAt InvariantSaddles.coordinates C x := by
    simpa only [show (fun y ↦ C y) = InvariantSaddles.coordinates from funext hC]
      using C.hasFDerivAt (x := x)
  have hcomp := hzero.comp x hcoords
  have hscalar := ((ContinuousLinearMap.proj (0 : Fin 2) : Plane →L[ℝ] ℝ).hasFDerivAt).comp x hcomp
  have heq : (fun y : ℝ × ℝ ↦ fieldValue (fun _ : Fin 2 ↦ F) (InvariantSaddles.coordinates y) 0) =
      ChebyshevGeometry.factor s i := by
    funext y
    exact eval_factor d i y
  have hs : HasFDerivAt (𝕜 := ℝ) (ChebyshevGeometry.factor s i) 0 x := by
    simpa only [Function.comp_def, ContinuousLinearMap.zero_comp,
      ContinuousLinearMap.comp_zero, ContinuousLinearMap.proj_apply, heq] using hscalar
  simp [ChebyshevGeometry.gradient, hs.fderiv]

/-- The squared complementary product times the sum of squared partials is positive
on every open source edge. Source: §2.3, lines 244–250.

Proof: the two inactive scalar factors are strictly negative by the oriented geometry,
so their product is nonzero. If the sum of squares of formal partials were zero, both
partials would vanish, hence so would the actual geometric gradient. Its rotation times
the positive orientation speed is the edge derivative, contradicting edge regularity.
This proof uses the coordinate sum of squares and makes no claim about the Plane norm. -/
theorem normalPrefactor_pos {s : ℕ} (d : Data s) (e : Edge s) (z : Plane)
    (hz : z ∈ InvariantSaddles.coordinates '' edgeSet d.labeling.geometry e) :
    0 < MvPolynomial.eval z
      (PerturbationFamily.complementProduct (perturbationData d)
        ((perturbationData d).component e)) ^ 2 *
      ∑ j : Fin 2, MvPolynomial.eval z
        (MvPolynomial.pderiv j (PerturbationFamily.componentPolynomial
          (perturbationData d) ((perturbationData d).component e))) ^ 2 := by
  obtain ⟨x, ⟨t, ht, rfl⟩, rfl⟩ := hz
  let g := d.labeling.geometry
  have ht' : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2.le⟩
  rw [component_factorLabel]
  have hnegative := g.edge_other_negative e t ht
  have hK : MvPolynomial.eval (InvariantSaddles.coordinates (g.edge e t))
      (PerturbationFamily.complementProduct (perturbationData d)
        (factorLabel (g.active e))) ≠ 0 := by
    have hA := eval_component d .A (g.edge e t)
    have hB := eval_component d .B (g.edge e t)
    have hC := eval_component d .C (g.edge e t)
    simp only [PerturbationFamily.componentPolynomial] at hA hB hC
    generalize hi : g.active e = i at *
    fin_cases i
    · change MvPolynomial.eval _ ((perturbationData d).B * (perturbationData d).C) ≠ 0
      rw [map_mul, hB, hC]
      exact mul_ne_zero (ne_of_lt (hnegative 1 (by decide)))
        (ne_of_lt (hnegative 2 (by decide)))
    · change MvPolynomial.eval _ ((perturbationData d).A * (perturbationData d).C) ≠ 0
      rw [map_mul, hA, hC]
      exact mul_ne_zero (ne_of_lt (hnegative 0 (by decide)))
        (ne_of_lt (hnegative 2 (by decide)))
    · change MvPolynomial.eval _ ((perturbationData d).A * (perturbationData d).B) ≠ 0
      rw [map_mul, hA, hB]
      exact mul_ne_zero (ne_of_lt (hnegative 0 (by decide)))
        (ne_of_lt (hnegative 1 (by decide)))
  apply mul_pos (sq_pos_of_ne_zero hK)
  have hgrad : ChebyshevGeometry.gradient s (g.active e) (g.edge e t) ≠ 0 := by
    intro hzero
    obtain ⟨a, _, ha⟩ := g.edge_oriented e t ht'
    apply g.edge_regular e t ht'
    simpa [hzero, ChebyshevData.J, Prod.mk_zero_zero] using ha
  by_contra hnot
  apply hgrad
  apply gradient_zero_of_partials_zero d
  intro j
  apply sq_eq_zero_iff.mp
  apply le_antisymm _ (sq_nonneg _)
  exact (Finset.single_le_sum (fun k _ ↦ sq_nonneg
    (MvPolynomial.eval (InvariantSaddles.coordinates (g.edge e t))
      (MvPolynomial.pderiv k (PerturbationFamily.componentPolynomial
        (perturbationData d) (factorLabel (g.active e)))))) (Finset.mem_univ j)).trans
    (le_of_not_gt hnot)

end Hilbert16.HostSourceFamily
