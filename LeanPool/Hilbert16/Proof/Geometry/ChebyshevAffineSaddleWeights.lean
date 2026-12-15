/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import LeanPool.Hilbert16.Proof.Geometry.ChebyshevGeometry
public import LeanPool.Hilbert16.Proof.Geometry.PositiveInterpolation
public import LeanPool.Hilbert16.Proof.Geometry.PolynomialJacobian
public import LeanPool.Hilbert16.Proof.Geometry.ThreeFactorCornerLinearization
public import LeanPool.Hilbert16.Proof.Geometry.ChebyshevAffineWeightValues

/-! # Simultaneous affine weights for the prescribed source saddle ratios

Source: `literature/source/Hilbert16_PowerLowerBound_Proof.tex`, §2.2, lines 199–213.
DAG node: `G03_ChebyshevAffineSaddleWeights`. The statement uses the existing source
factors and target plane; its local field expression is the displayed three-factor sum.
It does not depend on InvariantSaddles, which applies it to its existing definitions.
-/

@[expose] public section

noncomputable section
open Set
namespace Hilbert16
open Hilbert16Target ChebyshevGeometry

/-- Positive squared interpolation, affine in the one varying ratio, realizes all corner
ratios for any enumeration of the source vertices.

Source: §2.2, lines 199–213. Complete proof to be formalized:

1. Use the horizontal grid consisting of the bottom level and all 2s upper levels.
At an upper level list the A=B abscissas from g.upperX. At the bottom list the two
B=C corners and the two auxiliary A=C points from g.unused_bottom_pair. The upper
abscissas are distinct and the bottom four are distinct by halfWidth>1 and the
strict inequality for the auxiliary half-width. Thus every row has at most 2s points.
The levels are distinct by their explicit formula, and every vertex occurs exactly once
in this grid by g.vertex_range and g.upper_iff/g.bottom_iff. In particular none of
the auxiliary bottom points is a vertex.

2. At p(k) the corner chart supplies two vanishing factors F_i,F_j, the third value
c<0 and nonzero determinant D=det(grad F_i,grad F_j). Put a=cD. If a>0 assign the
value nu(k)+tau*1_{k=last} to the j weight and one to the i weight. If a<0 assign
the ratio to the i weight and one to the j weight. Give the third weight and all
auxiliary points the value one. The enumeration is injective and covers exactly the
vertices, so the assignment is unambiguous. For |tau|<nu(last)/2 every datum is
positive: the only modified datum exceeds nu(last)/2.

3. Apply positiveInterpolation to each of the three tables. Expand the formula into
the constant-table interpolant and tau times the indicator-table interpolant; this
is an algebraic identity because the squared Lagrange formula is linear in its
nodal values. These two explicit polynomial coefficients are base and slope. All
rows are nonempty, so the empty-row fallback in positiveInterpolant is unused.
The interpolation theorem gives positivity everywhere, exact values at all corners,
and total degree at most 8s-2 for each weight throughout the parameter interval.

4. At the corner every summand of the field vanishes. The product rule in
polynomialJacobian leaves only w_i*c*dF_j tensor Jgrad F_i and
w_j*c*dF_i tensor Jgrad F_j in its derivative. Weight derivatives and all other
terms multiply zero factors. Differentiating heval identifies polynomial partials
with the geometric differentials. The invertible linear coordinate map with rows
dF_i,dF_j therefore gives diag(-a*w_j,a*w_i). Its inverse is the adjugate divided
by the nonzero determinant and is continuous. If a>0, take mu=a*ratio, rate=a.
If a<0, swap the two coordinates and take mu=(-a)*ratio, rate=-a. Both rates are
positive and their quotient is the required forward ratio. The standard continuous
linear equivalence between Fin 2 coordinates and pairs supplies exactly the derivative
and equilibrium clauses below. No edge or complete-orbit result is needed here.
-/
theorem chebyshevAffineSaddleWeights (s : ℕ) (hs : 2 ≤ s) (g : Geometry s)
    (F : Fin 3 → MvPolynomial (Fin 2) ℝ)
    (heval : ∀ (i : Fin 3) (z : ℝ × ℝ),
      MvPolynomial.eval ![z.1, z.2] (F i) = factor s i z)
    (p : Fin (size s) → ℝ × ℝ) (hp : Function.Injective p)
    (hp_range : range p = range g.vertex)
    (ν : Fin (size s) → ℝ) (hν : ∀ k, 0 < ν k) (last : Fin (size s)) :
    ∃ base slope : Fin 3 → MvPolynomial (Fin 2) ℝ,
      ∀ τ : ℝ, |τ| < ν last / 2 →
        let w := fun i ↦ base i + MvPolynomial.C τ * slope i
        let X : PolynomialVectorField := fun i ↦
          w 0 * F 1 * F 2 * ![-MvPolynomial.pderiv 1 (F 0), MvPolynomial.pderiv 0 (F 0)] i +
          w 1 * F 0 * F 2 * ![-MvPolynomial.pderiv 1 (F 1), MvPolynomial.pderiv 0 (F 1)] i +
          w 2 * F 0 * F 1 * ![-MvPolynomial.pderiv 1 (F 2), MvPolynomial.pderiv 0 (F 2)] i
        let V := fun z : ℝ × ℝ ↦
          (fieldValue X ![z.1, z.2] 0, fieldValue X ![z.1, z.2] 1)
        (∀ (i : Fin 3) (z : Plane), 0 < MvPolynomial.eval z (w i)) ∧
        (∀ i : Fin 3, (w i).totalDegree ≤ 8 * s - 2) ∧
        (∀ k, V (p k) = 0 ∧
          ∃ (μ rate : ℝ) (P : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ)),
            0 < μ ∧ 0 < rate ∧ μ / rate = ν k + (if k = last then τ else 0) ∧
              ∀ z : ℝ × ℝ, P (fderiv ℝ V (p k) z) =
                (-μ * (P z).1, rate * (P z).2)) := by
  classical
  have hchart (k : Fin (size s)) : Nonempty (CornerChart s (p k)) := by
    have hv : p k ∈ range g.vertex := hp_range ▸ mem_range_self k
    obtain ⟨j, hj⟩ := hv
    rw [← hj]
    exact g.corner_chart j
  let chart := fun k ↦ (hchart k).some
  let ev := fun k ↦ MvPolynomial.eval ![(p k).1, (p k).2]
  let G := fun k r ↦ (ev k (MvPolynomial.pderiv 0 (F r)),
    ev k (MvPolynomial.pderiv 1 (F r)))
  have hgrad (k : Fin (size s)) (r : Fin 3) : G k r = gradient s r (p k) := by
    let E := ContinuousLinearEquiv.finTwoArrow ℝ ℝ
    have hd := (hasFDerivAt_pi.mp
      ((polynomialJacobian (fun _ ↦ F r)).2.1 ![(p k).1, (p k).2]).1 0).comp
        (p k) E.symm.hasFDerivAt
    change HasFDerivAt (fun x : ℝ × ℝ ↦ MvPolynomial.eval ![x.1, x.2] (F r)) _ (p k) at hd
    rw [funext (heval r)] at hd
    rw [ChebyshevGeometry.gradient, hd.fderiv]
    simp [G, ev, ContinuousLinearMap.comp_apply, Fin.sum_univ_two, E]
  have hremaining (k : Fin (size s)) :
      ∃ l : Fin 3, l ≠ (chart k).first ∧ l ≠ (chart k).second :=
    (by decide : ∀ i j : Fin 3, ∃ l : Fin 3, l ≠ i ∧ l ≠ j) _ _
  choose other hother₁ hother₂ using hremaining
  have hz₁ (k : Fin (size s)) : ev k (F (chart k).first) = 0 :=
    (heval _ _).trans (chart k).first_zero
  have hz₂ (k : Fin (size s)) : ev k (F (chart k).second) = 0 :=
    (heval _ _).trans (chart k).second_zero
  have hother (k : Fin (size s)) : ev k (F (other k)) ≠ 0 := by
    rw [show ev k (F (other k)) = factor s (other k) (p k) from heval _ _]
    exact ne_of_lt ((chart k).other_negative _ (hother₁ k) (hother₂ k))
  have hdet (k : Fin (size s)) :
      (G k (chart k).first).1 * (G k (chart k).second).2 -
        (G k (chart k).first).2 * (G k (chart k).second).1 ≠ 0 := by
    simp only [hgrad]
    exact (chart k).transverse
  have hcorner (k : Fin (size s)) := threeFactorCornerLinearization F (p k)
    (chart k).first (chart k).second (other k) (chart k).distinct
    (hother₁ k) (hother₂ k) (hz₁ k) (hz₂ k) (hother k) (hdet k)
  choose incoming outgoing a P hne ha hlin using hcorner
  obtain ⟨base, slope, hw⟩ := chebyshevAffineWeightValues s hs g p hp hp_range ν hν last incoming
  refine ⟨base, slope, ?_⟩
  intro τ hτ
  obtain ⟨hpos, hdegree, hvalue⟩ := hw τ hτ
  refine ⟨hpos, hdegree, ?_⟩
  intro k
  let w := fun i ↦ base i + MvPolynomial.C τ * slope i
  obtain ⟨hz, hd⟩ := hlin k w
  refine ⟨hz, a k * (ν k + if k = last then τ else 0), a k, P k, ?_, ha k, ?_, ?_⟩
  · apply mul_pos (ha k)
    split_ifs with hk
    · subst k
      have ht := (abs_lt.mp hτ).1
      linarith [hν last]
    · simpa using hν k
  · exact mul_div_cancel_left₀ _ (ha k).ne'
  · intro z
    have hin : MvPolynomial.eval ![(p k).1, (p k).2] (w (incoming k)) =
        ν k + (if k = last then τ else 0) := by simpa [w] using hvalue k (incoming k)
    have hout : MvPolynomial.eval ![(p k).1, (p k).2] (w (outgoing k)) = 1 := by
      simpa [w, (hne k).symm] using hvalue k (outgoing k)
    simpa only [hin, hout, mul_one, neg_mul] using hd z

end Hilbert16
