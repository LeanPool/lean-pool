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
public import LeanPool.Hilbert16.Proof.Geometry.HostVertexWeights
public import LeanPool.Hilbert16.Proof.Geometry.HostCornerLinearization

/-! # Corner linearization for the specified unperturbed source weights

Source: `literature/source/Hilbert16_PowerLowerBound_Proof.tex`, §2.2, lines 199–213.
DAG node: `G05_HostUnperturbedSaddles`.
-/

@[expose] public section

noncomputable section
namespace Hilbert16.HostSourceFamily

/-- The actual source interpolants give the prescribed forward saddle ratios before
the time factor and splitting perturbations are applied.

Source: §2.2, lines 199–213. Proof: The cyclic endpoint identities give
next(previous k)=k. Thus the incoming and outgoing active factors vanish at vertex k.
Their labels are distinct by `Labeling.incident_distinct`. The geometry's corner
chart and negative third factor identify these as the two transverse zero factors.
For each upper corner its height is one of the source upper levels, and its abscissa
is a root of the A slice. For each bottom corner the abscissa is a root of the B
slice. These slice polynomials are nonzero: their variable part is
(T_s/2)^2 of degree 2s>0 and the remaining term is constant. `Polynomial.mem_roots`
puts each corner in its actual `interpolationRows` finset. `sourceWeightInterpolation`
and `nodalValue_at_vertex` then give weight ν_k(τ) on the incoming factor and one
on the outgoing factor; both are positive by `perturbedRatio_pos`.

Write u=F_out, v=F_in, c=F_third(vertex)<0 and
D=det(grad F_out,grad F_in)≠0. Along the incoming edge u<0 before the vertex and
u=0 at its endpoint. Its endpoint derivative is -aD for a>0 by edge_oriented,
so it is nonnegative; transversality makes it nonzero. Hence D<0 and cD>0.
The invertible linear map P=(du,dv) supplies continuous linear coordinates.
Differentiate the explicit sum w_A BC Jgrad A + w_B AC Jgrad B + w_C AB Jgrad C
using polynomialJacobian. Vanishing factors remove all weight-derivative terms and
the third summand's first jet. The transformed derivative is
diag(-cD*w_in,cD*w_out). Set μ=cD*ν_k(τ), rate=cD; both are positive and μ/rate=ν_k(τ).
Every summand vanishes at the corner, giving the equilibrium clause as well.
No identification with the existential weights of `invariantSaddles` is used. -/
theorem hostUnperturbedSaddles {s : ℕ} (d : Data s) (τ : ℝ)
    (hτ : |τ| < ratioRadius d) (k : Edge s) :
    InvariantSaddles.HasForwardSaddleRatio
      (InvariantSaddles.pairValue (unperturbedField d τ))
      (d.labeling.geometry.vertex k) (perturbedRatio d τ k) := by
  obtain ⟨i, j, hij, hi, hj⟩ := vertex_components d k
  have hz := unperturbed_intersection_zero d τ _ i j hij hi hj
  have heq : InvariantSaddles.pairValue (unperturbedField d τ)
      (d.labeling.geometry.vertex k) = 0 := by
    apply Prod.ext
    · exact congrFun hz 0
    · exact congrFun hz 1
  obtain ⟨hin, hout⟩ := hostVertexWeights d τ hτ k
  obtain ⟨a, P, ha, hP⟩ := hostCornerLinearization d τ k
  refine ⟨heq, a * perturbedRatio d τ k, a, P,
    mul_pos ha (perturbedRatio_pos d τ hτ k), ha, ?_, ?_⟩
  · exact mul_div_cancel_left₀ _ ha.ne'
  · intro z
    rw [hP, hin, hout, mul_one, neg_mul]

end Hilbert16.HostSourceFamily
