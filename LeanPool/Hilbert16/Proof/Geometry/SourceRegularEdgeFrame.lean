/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import LeanPool.Hilbert16.Proof.Geometry.HostSectionGaps
public import LeanPool.Hilbert16.Proof.Geometry.HostNormalPrefactor
public import LeanPool.Hilbert16.Proof.Geometry.HostWeightInterpolation
public import LeanPool.Hilbert16.Proof.Geometry.PerturbationAlgebra
public import LeanPool.Hilbert16.Proof.Geometry.SourceSamplerPartition

/-!
# The actual source field and a transverse perturbation on an open edge

Source: `literature/source/Hilbert16_PowerLowerBound_Proof.tex`, §§2.1–2.3,
lines 179–250, and the regular section transitions at lines 269–274;
`coord/PROOF_ROUTE.md`, Section 2, items 1–4.
DAG node: `G08_SourceRegularEdgeFrame`.

This auxiliary statement makes explicit a regular-edge calculation implicit in the source.
Every polynomial, weight and sampler is that of the specified source data. The positive
rotation coefficient is its exact evaluation, and the transverse direction is one of the
actual perturbations. No sampling specification or field independence is a hypothesis.
The component gradient uses its two formal partials, not an identification of the Plane
norm with the Euclidean norm. All existing definitions are reused.
-/

@[expose] public section

noncomputable section

namespace Hilbert16.HostSectionGaps

open Set HostSourceFamily
open Hilbert16Target (Plane fieldValue)

/-- On every open source edge the zero-parameter field is a positive multiple of the
rotated active gradient, and an actual same-component perturbation is transverse to it.

Source: §§2.1–2.3, lines 179–250, and lines 269–274 of the source TeX;
DAG `G08_SourceRegularEdgeFrame`. This is an expansion of an omitted algebraic detail,
with the source's host, component labels, sections and perturbations unchanged.

Proof relative to the named DAG dependencies:
1. The inverse `finTwoArrow` map defining `edgePoint` agrees with
   `InvariantSaddles.coordinates`. Thus C p is exactly the geometric edge point.
   `geometry.edge_factor_zero` gives F(p) = 0, and `geometry.edge_other_negative`
   gives strict negativity for every inactive factor. The identities `eval_factor`
   and `component_factorLabel` from `G05_HostNormalPrefactor`, based on
   `G05_HostSourceAlgebra`, identify P with the active factor. In each of the three
   component cases Q(p) is the product of precisely the two inactive factor values,
   so Q(p) > 0.
2. The point p belongs to the coordinate image of the actual open edge. Apply
   `normalPrefactor_pos` there and expand the sum over Fin 2 to obtain
   Q(p)^2 * (g(p)(0)^2 + g(p)(1)^2) > 0. In particular g(p) is not zero;
   otherwise both squares and hence this strictly positive product would vanish.
3. The source ratio radius is d.ratio(last s)/2 > 0 by `d.ratio_pos`, so zero is
   an admissible ratio parameter. `sourceWeightInterpolation` at zero proves
   eval p (weight d c 0) > 0. `timeFactor_one_le` gives eval p (timeFactor ... T)
   at least one, including when T = 0. Multiplying these two positive quantities
   by Q(p) proves that the displayed exact coefficient kappa is positive.
4. Unfold `parameterField`, `field`, `polynomialField`, `PerturbationFamily.field`
   and `unperturbedField` at parameters (0,0). The perturbation sum is zero.
   Each inactive tangent summand contains the active factor P, whose evaluation
   at p is zero, so only the active summand remains. Evaluating its formal
   rotated gradient in the two coordinates gives X(p) = kappa * J(g(p)), with
   J(g) = (-g(1),g(0)) exactly as in the source.
5. Obtain a genuine `EdgeSampling.Specification s` using `exists_edgeSamples s d.two_le`
   from `G04_EdgeSamples`. Apply `source_sampler_nonzero d S j p` from
   `G08_SourceSamplerPartition` to obtain b in the same component as j with
   eval p (sampler d b) nonzero. The component map in `perturbationData` is
   definitionally the same one. Unfold `PerturbationFamily.direction`, its gradient
   and `fieldValue`; multiplicativity of evaluation gives
   Y_b(p) = (Q(p)^2 * eval p (sampler d b)) * g(p).
6. In the two coordinates det(J(g),g) = -(g(0)^2 + g(1)^2). Substitute steps 4
   and 5 and distribute the real scalar multiplications to get the displayed
   exact determinant. It is nonzero because kappa is positive, the sampler
   value is nonzero, and Q(p)^2 * (g(p)(0)^2 + g(p)(1)^2) is positive by step 2.

Edge cases: all three components, including the bottom C edge, and T = 0 are included.
The edge parameter is strictly interior; no assertion is made at a saddle endpoint,
where the complementary product can vanish. The sampler b may differ from j and its
value may be negative. The determinant order is (X,Y), accounting for the minus sign.
-/
theorem source_regular_edge_frame {s : ℕ} (d : HostSourceFamily.Data s)
    (T : ℝ) (hT : 0 ≤ T) (j : Edge s) (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) :
    let p := edgePoint d j t
    let C : Plane ≃L[ℝ] (ℝ × ℝ) := ContinuousLinearEquiv.finTwoArrow ℝ ℝ
    let a := d.labeling.geometry.active j
    let c := (perturbationData d).component j
    let P := PerturbationFamily.componentPolynomial (perturbationData d) c
    let F : Plane → ℝ := fun z ↦ ChebyshevGeometry.factor s a (C z)
    let g : Plane → Plane := fun z i ↦ MvPolynomial.eval z (MvPolynomial.pderiv i P)
    let Q : Plane → ℝ := fun z ↦
      MvPolynomial.eval z (PerturbationFamily.complementProduct (perturbationData d) c)
    let X : Plane → Plane := parameterField d T (0, 0)
    let Y : Edge s → Plane → Plane := fun b ↦
      fieldValue (PerturbationFamily.direction (perturbationData d) b)
    let J : Plane → Plane := fun v ↦ ![-v 1, v 0]
    let det : Plane → Plane → ℝ := fun v w ↦ v 0 * w 1 - v 1 * w 0
    let κ := MvPolynomial.eval p (PerturbationFamily.timeFactor (perturbationData d) T) *
      MvPolynomial.eval p (weight d c 0) * Q p
    F p = 0 ∧
      (∀ i : Fin 3, i ≠ a → ChebyshevGeometry.factor s i (C p) < 0) ∧
      0 < Q p ∧ g p ≠ 0 ∧ 0 < κ ∧ X p = κ • J (g p) ∧
      ∃ b : Edge s, (perturbationData d).component b = c ∧
        MvPolynomial.eval p (sampler d b) ≠ 0 ∧
        Y b p = (Q p ^ 2 * MvPolynomial.eval p (sampler d b)) • g p ∧
        det (X p) (Y b p) =
          -κ * Q p ^ 2 * MvPolynomial.eval p (sampler d b) *
            ((g p 0) ^ 2 + (g p 1) ^ 2) ∧
        det (X p) (Y b p) ≠ 0 := by
  classical
  let p := edgePoint d j t
  let C : Plane ≃L[ℝ] (ℝ × ℝ) := ContinuousLinearEquiv.finTwoArrow ℝ ℝ
  let a := d.labeling.geometry.active j
  let c := (perturbationData d).component j
  let P := PerturbationFamily.componentPolynomial (perturbationData d) c
  let F : Plane → ℝ := fun z ↦ ChebyshevGeometry.factor s a (C z)
  let g : Plane → Plane := fun z i ↦ MvPolynomial.eval z (MvPolynomial.pderiv i P)
  let Q : Plane → ℝ := fun z ↦
    MvPolynomial.eval z (PerturbationFamily.complementProduct (perturbationData d) c)
  let X : Plane → Plane := parameterField d T (0, 0)
  let Y : Edge s → Plane → Plane := fun b ↦
    fieldValue (PerturbationFamily.direction (perturbationData d) b)
  let J : Plane → Plane := fun v ↦ ![-v 1, v 0]
  let det : Plane → Plane → ℝ := fun v w ↦ v 0 * w 1 - v 1 * w 0
  let κ := MvPolynomial.eval p (PerturbationFamily.timeFactor (perturbationData d) T) *
    MvPolynomial.eval p (weight d c 0) * Q p
  change F p = 0 ∧
    (∀ i : Fin 3, i ≠ a → ChebyshevGeometry.factor s i (C p) < 0) ∧
    0 < Q p ∧ g p ≠ 0 ∧ 0 < κ ∧ X p = κ • J (g p) ∧
    ∃ b : Edge s, (perturbationData d).component b = c ∧
      MvPolynomial.eval p (sampler d b) ≠ 0 ∧
      Y b p = (Q p ^ 2 * MvPolynomial.eval p (sampler d b)) • g p ∧
      det (X p) (Y b p) =
        -κ * Q p ^ 2 * MvPolynomial.eval p (sampler d b) *
          ((g p 0) ^ 2 + (g p 1) ^ 2) ∧
      det (X p) (Y b p) ≠ 0
  have hCp : C p = d.labeling.geometry.edge j t := rfl
  have hcoords : InvariantSaddles.coordinates (C p) = p := by
    ext i
    fin_cases i <;> rfl
  have hzero : F p = 0 := d.labeling.geometry.edge_factor_zero j t ⟨ht.1.le, ht.2.le⟩
  have hinactive : ∀ i : Fin 3, i ≠ a → ChebyshevGeometry.factor s i (C p) < 0 := by
    rw [hCp]
    exact d.labeling.geometry.edge_other_negative j t ht
  have heval (i : Fin 3) :
      MvPolynomial.eval p
        (PerturbationFamily.componentPolynomial (perturbationData d) (factorLabel i)) =
          ChebyshevGeometry.factor s i (C p) := by
    simpa only [hcoords] using eval_factor d i (C p)
  have hlabel : c = factorLabel a := component_factorLabel d j
  have hPzero : MvPolynomial.eval p P = 0 := by
    change MvPolynomial.eval p (PerturbationFamily.componentPolynomial _ c) = 0
    rw [hlabel, heval]
    exact hzero
  have hQ : 0 < Q p := by
    have hn (i : Fin 3) (hi : i ≠ a) :
        MvPolynomial.eval p
          (PerturbationFamily.componentPolynomial (perturbationData d) (factorLabel i)) < 0 := by
      rw [heval]
      exact hinactive i hi
    change 0 < MvPolynomial.eval p
      (PerturbationFamily.complementProduct (perturbationData d) c)
    rw [hlabel]
    generalize ha : a = k at hn ⊢
    fin_cases k
    · change 0 < MvPolynomial.eval p ((perturbationData d).B * (perturbationData d).C)
      rw [map_mul]
      exact mul_pos_of_neg_of_neg (hn 1 (by decide)) (hn 2 (by decide))
    · change 0 < MvPolynomial.eval p ((perturbationData d).A * (perturbationData d).C)
      rw [map_mul]
      exact mul_pos_of_neg_of_neg (hn 0 (by decide)) (hn 2 (by decide))
    · change 0 < MvPolynomial.eval p ((perturbationData d).A * (perturbationData d).B)
      rw [map_mul]
      exact mul_pos_of_neg_of_neg (hn 0 (by decide)) (hn 1 (by decide))
  have hp : p ∈ InvariantSaddles.coordinates '' edgeSet d.labeling.geometry j := by
    refine ⟨C p, ?_, hcoords⟩
    exact ⟨t, ht, hCp.symm⟩
  have hnormal : 0 < Q p ^ 2 * ((g p 0) ^ 2 + (g p 1) ^ 2) := by
    simpa only [Q, g, P, c, Fin.sum_univ_two] using normalPrefactor_pos d j p hp
  have hg : g p ≠ 0 := by
    intro hz
    simp [hz] at hnormal
  have hτ : |(0 : ℝ)| < ratioRadius d := by
    simpa only [abs_zero, ratioRadius] using half_pos (d.ratio_pos (last s))
  have hw := (sourceWeightInterpolation d 0 hτ c).1 p
  have hh := PerturbationFamily.timeFactor_one_le (perturbationData d) T hT p
  have hκ : 0 < κ := mul_pos (mul_pos (lt_of_lt_of_le zero_lt_one hh) hw) hQ
  have hrot : X p = κ • J (g p) := by
    have hz := hPzero
    change MvPolynomial.eval p (PerturbationFamily.componentPolynomial
      (perturbationData d) (component d.labeling.geometry j)) = 0 at hz
    ext i
    fin_cases i <;> cases he : component d.labeling.geometry j <;>
      simp only [he, perturbationData, PerturbationFamily.componentPolynomial] at hz <;>
      simp [X, κ, Q, J, g, P, c, parameterField, field, polynomialField,
        PerturbationFamily.field, fieldValue, unperturbedField, rotatedGradient,
        PerturbationFamily.gradient, perturbationData, he,
        PerturbationFamily.complementProduct, PerturbationFamily.componentPolynomial, hz] <;> ring
  obtain ⟨S⟩ := EdgeSampling.exists_edgeSamples s d.two_le
  obtain ⟨β, hβ, hsample⟩ := source_sampler_nonzero d S j p
  have hβ' : (perturbationData d).component β = c := hβ
  have hY : Y β p = (Q p ^ 2 * MvPolynomial.eval p (sampler d β)) • g p := by
    ext i
    simp only [Y, fieldValue, PerturbationFamily.direction, hβ', map_mul, map_pow,
      PerturbationFamily.gradient, Pi.smul_apply, smul_eq_mul]
    rfl
  have hdet : det (X p) (Y β p) =
      -κ * Q p ^ 2 * MvPolynomial.eval p (sampler d β) *
        ((g p 0) ^ 2 + (g p 1) ^ 2) := by
    rw [hrot, hY]
    simp only [det, J, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  refine ⟨hzero, hinactive, hQ, hg, hκ, hrot, β, hβ', hsample, hY, hdet, ?_⟩
  rw [hdet]
  have hid : -κ * Q p ^ 2 * MvPolynomial.eval p (sampler d β) *
      ((g p 0) ^ 2 + (g p 1) ^ 2) =
      -κ * MvPolynomial.eval p (sampler d β) *
        (Q p ^ 2 * ((g p 0) ^ 2 + (g p 1) ^ 2)) := by ring
  rw [hid]
  exact mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr hκ.ne') hsample) hnormal.ne'

end Hilbert16.HostSectionGaps
