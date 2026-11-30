/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import LeanPool.Hilbert16.Proof.Geometry.HostWeightInterpolation
public import LeanPool.Hilbert16.Proof.Geometry.PolynomialJacobian
public import LeanPool.Hilbert16.Proof.Geometry.RegularArcSpeed

/-! # The positive tangent speed of each specified source edge

Source: `literature/source/Hilbert16_PowerLowerBound_Proof.tex`, §§2.2–2.3,
lines 205–237. DAG node: `G05_HostEdgeSpeed`.
-/

@[expose] public section

noncomputable section
namespace Hilbert16.HostSourceFamily
open Set

/-- Finite-order regularity and the actual scalar tangent speed needed by RegularArcOrbit.

Source: §§2.2–2.3, lines 205–237. Proof: At every point of [0,1], downgrade the
geometry's ContDiffAt infinity to order two and take a C2 open neighborhood of that
point. Their union Uc contains [0,1] and the same original total edge c is C2 on Uc.
Its derivative is continuous there; restrict to Ua={r∈Uc | c'(r)≠0}, still an open
neighborhood of [0,1]. Put V=pairValue(polynomialField d T 0 τ) and
a(r)=(V(c(r)).1*c'(r).1+V(c(r)).2*c'(r).2)/(c'(r).1^2+c'(r).2^2).
The denominator is positive on Ua; polynomial smoothness and C2 regularity of c
make a C1 there. No common C∞ neighborhood of the original total edge is claimed.

For 0<r<1 the active source factor vanishes and the other two factors are negative.
In the unperturbed sum only the active summand survives; its coefficient is the
product of two negative factors and the strictly positive active weight from
sourceWeightInterpolation. At q=0 the field is exactly h_T times this summand,
where timeFactor_one_le gives h_T≥1. The formal polynomial rotated gradient equals
the geometric Jgrad of the active scalar factor by eval_component and
polynomialJacobian. Geometry.edge_oriented says c'=b Jgrad with b>0. Hence
V(c)=α c' for α>0; substituting into the quotient gives a=α. This proves both
the tangent identity and strict positivity. At r=0,1 the field vanishes by
vertex_jet and the geometric endpoint identities. The quotient is therefore zero,
and the tangent identity holds there too. The conclusion uses precisely the same
source curve, source weights and field, without assuming an existing orbit. -/
theorem hostEdgeSpeed {s : ℕ} (d : Data s) (T : ℝ) (hT : 0 ≤ T)
    (τ : ℝ) (hτ : |τ| < ratioRadius d) (e : Edge s) :
    ∃ (a : ℝ → ℝ) (Uc Ua : Set ℝ),
      IsOpen Uc ∧ IsOpen Ua ∧ Icc (0 : ℝ) 1 ⊆ Uc ∧ Icc (0 : ℝ) 1 ⊆ Ua ∧
      ContDiffOn ℝ 2 (d.labeling.geometry.edge e) Uc ∧ ContDiffOn ℝ 1 a Ua ∧
      a 0 = 0 ∧ a 1 = 0 ∧ (∀ r ∈ Ioo (0 : ℝ) 1, 0 < a r) ∧
      (∀ r ∈ Icc (0 : ℝ) 1,
        InvariantSaddles.pairValue (polynomialField d T 0 τ) (d.labeling.geometry.edge e r) =
          a r • deriv (d.labeling.geometry.edge e) r) := by
  classical
  let g := d.labeling.geometry
  let c := g.edge e
  let V := InvariantSaddles.pairValue (polynomialField d T 0 τ)
  let E := ContinuousLinearEquiv.finTwoArrow ℝ ℝ
  have hV : ContDiff ℝ 1 V := by
    exact E.contDiff.comp (((polynomialJacobian (polynomialField d T 0 τ)).1.of_le
      (by simp)).comp E.symm.contDiff)
  have hvertex (k : Edge s) : V (g.vertex k) = 0 := by
    have h := (vertex_jet d T τ 0 k).1
    exact Prod.ext (congrFun h 0) (congrFun h 1)
  apply regularArcSpeed c V
    (fun r hr ↦ (g.edge_smooth e r hr).of_le (by simp))
    (g.edge_regular e) hV
    (by simpa [c, g.edge_start] using hvertex e)
    (by simpa [c, g.edge_finish] using hvertex (ChebyshevGeometry.next e))
  intro r hr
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
    have hj := (polynomialJacobian (fun _ ↦ F i)).2.1 z
    have hd := (hasFDerivAt_pi.mp hj.1 0).comp p E.symm.hasFDerivAt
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
    (heval _ p).trans (g.edge_factor_zero e r ⟨hr.1.le, hr.2.le⟩)
  have hneg (i : Fin 3) (hi : i ≠ g.active e) : MvPolynomial.eval z (F i) < 0 := by
    rw [heval i p]
    exact g.edge_other_negative e r hr i hi
  let k := MvPolynomial.eval z (PerturbationFamily.timeFactor (perturbationData d) T) *
    MvPolynomial.eval z (weight d (C (g.active e)) τ) *
    MvPolynomial.eval z (PerturbationFamily.complementProduct (perturbationData d)
      (C (g.active e)))
  have hk : 0 < k := by
    have ht := PerturbationFamily.timeFactor_one_le (perturbationData d) T hT z
    have hw := (sourceWeightInterpolation d τ hτ (C (g.active e))).1 z
    have hcomp : 0 < MvPolynomial.eval z
        (PerturbationFamily.complementProduct (perturbationData d) (C (g.active e))) := by
      generalize ha : g.active e = i at *
      fin_cases i
      · simpa [F, C, PerturbationFamily.complementProduct,
          PerturbationFamily.componentPolynomial] using
          mul_pos_of_neg_of_neg (hneg 1 (by decide)) (hneg 2 (by decide))
      · simpa [F, C, PerturbationFamily.complementProduct,
          PerturbationFamily.componentPolynomial] using
          mul_pos_of_neg_of_neg (hneg 0 (by decide)) (hneg 2 (by decide))
      · simpa [F, C, PerturbationFamily.complementProduct,
          PerturbationFamily.componentPolynomial] using
          mul_pos_of_neg_of_neg (hneg 0 (by decide)) (hneg 1 (by decide))
    exact mul_pos (mul_pos (lt_of_lt_of_le zero_lt_one ht) hw) hcomp
  have hfield : V p = k • ChebyshevData.J (ChebyshevGeometry.gradient s (g.active e) p) := by
    rw [← hrot]
    generalize ha : g.active e = i at hzero ⊢
    fin_cases i <;>
      dsimp [F, C, z, PerturbationFamily.componentPolynomial] at hzero ⊢ <;>
      apply Prod.ext <;>
      simp [V, k, ha, C, InvariantSaddles.pairValue, polynomialField,
        PerturbationFamily.field, Hilbert16Target.fieldValue, unperturbedField,
        PerturbationFamily.complementProduct, z, hzero, mul_assoc]
  obtain ⟨b, hb, hbt⟩ := g.edge_oriented e r ⟨hr.1.le, hr.2.le⟩
  refine ⟨k / b, div_pos hk hb, ?_⟩
  change V p = (k / b) • deriv (g.edge e) r
  rw [hbt, smul_smul, div_mul_cancel₀ k hb.ne', hfield]

end Hilbert16.HostSourceFamily
