/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import LeanPool.Hilbert16.Proof.Geometry.HostSourceAlgebra
public import LeanPool.Hilbert16.Analysis.Calculus.MvPolynomialEvalPDeriv

/-! # Nominal edge tangency for an arbitrary time factor
Source: manuscript §§2.2–2.3, lines 205–237.
-/

@[expose] public section

noncomputable section
namespace Hilbert16.HostSourceFamily
open Set

/-- The nominal field is a scalar multiple of the actual oriented edge tangent.
Source: §§2.2–2.3, lines 205–237. On an edge the active factor vanishes, so only
its rotated-gradient summand survives. The supplied edge orientation identifies
that rotated gradient with a positive multiple of the edge derivative. The scalar
may have either sign or vanish; no positivity of the time factor is assumed.
DAG: G05_NominalEdgeTangency. -/
theorem nominalEdgeTangency {s : ℕ} (d : Data s) (T : ℝ) (e : Edge s)
    {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) :
    ∃ a : ℝ, InvariantSaddles.pairValue (polynomialField d T 0 0)
      (d.labeling.geometry.edge e r) = a • deriv (d.labeling.geometry.edge e) r := by
  let g := d.labeling.geometry
  let c := g.edge e
  let V := InvariantSaddles.pairValue (polynomialField d T 0 0)
  let E := ContinuousLinearEquiv.finTwoArrow ℝ ℝ
  let C : Fin 3 → PerturbationFamily.Component :=
    ![PerturbationFamily.Component.A, .B, .C]
  let p := c r
  let z := InvariantSaddles.coordinates p
  let F := fun i ↦ PerturbationFamily.componentPolynomial (perturbationData d) (C i)
  have heval (i : Fin 3) (x : ℝ × ℝ) :
      MvPolynomial.eval (InvariantSaddles.coordinates x) (F i) =
        ChebyshevGeometry.factor s i x := by
    have h := eval_component d (C i) x
    fin_cases i <;> simpa [F, C, ChebyshevGeometry.factor, SamplingData.componentValue] using h
  have hrot (i : Fin 3) :
      InvariantSaddles.pairValue (rotatedGradient (F i)) p =
        ChebyshevData.J (ChebyshevGeometry.gradient s i p) := by
    have hd := (evalPDeriv (F i) z).1.comp p E.symm.hasFDerivAt
    change HasFDerivAt
      (fun x ↦ MvPolynomial.eval (InvariantSaddles.coordinates x) (F i)) _ p at hd
    have hf : (fun x ↦ MvPolynomial.eval (InvariantSaddles.coordinates x) (F i)) =
        ChebyshevGeometry.factor s i := funext (heval i)
    rw [hf] at hd
    rw [ChebyshevGeometry.gradient, hd.fderiv]
    simp [InvariantSaddles.pairValue, Hilbert16Target.fieldValue, rotatedGradient,
      PerturbationFamily.gradient, ChebyshevData.J, ContinuousLinearMap.comp_apply,
      Fin.sum_univ_two, E, InvariantSaddles.coordinates, z]
  have hzero : MvPolynomial.eval z (F (g.active e)) = 0 :=
    (heval _ p).trans (g.edge_factor_zero e r hr)
  let k := MvPolynomial.eval z (PerturbationFamily.timeFactor (perturbationData d) T) *
    MvPolynomial.eval z (weight d (C (g.active e)) 0) *
    MvPolynomial.eval z (PerturbationFamily.complementProduct (perturbationData d)
      (C (g.active e)))
  have hfield : V p = k • ChebyshevData.J (ChebyshevGeometry.gradient s (g.active e) p) := by
    rw [← hrot]
    generalize ha : g.active e = i at hzero ⊢
    fin_cases i <;>
      dsimp [F, C, z, PerturbationFamily.componentPolynomial] at hzero ⊢ <;>
      apply Prod.ext <;>
      simp [V, k, ha, C, InvariantSaddles.pairValue, polynomialField,
        PerturbationFamily.field, Hilbert16Target.fieldValue, unperturbedField,
        PerturbationFamily.complementProduct, z, hzero, mul_assoc]
  obtain ⟨b, hb, hbt⟩ := g.edge_oriented e r hr
  refine ⟨k / b, ?_⟩
  change V p = (k / b) • deriv (g.edge e) r
  rw [hbt, smul_smul, div_mul_cancel₀ k hb.ne', hfield]

end Hilbert16.HostSourceFamily
