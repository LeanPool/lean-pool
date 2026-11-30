/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import LeanPool.Hilbert16.Proof.Geometry.HostSourceAlgebra
public import LeanPool.Hilbert16.Proof.Geometry.HostUnperturbedSaddles
public import LeanPool.Hilbert16.Proof.Geometry.HostEdgeSpeed
public import LeanPool.Hilbert16.Proof.Geometry.PolynomialPairJet
public import LeanPool.Hilbert16.Proof.Geometry.SaddleRatioTransport
public import LeanPool.Hilbert16.Proof.Geometry.RegularArcOrbit

/-!
# The specified source weights give the prescribed saddles and complete edges

Source: `literature/source/Hilbert16_PowerLowerBound_Proof.tex`, §§2.2–2.3, lines 199–237.
DAG node: `G05_HostSaddleConnections`.
-/

@[expose] public section

noncomputable section
namespace Hilbert16.HostSourceFamily

/-- The actual squared interpolants realize all forward ratios, and multiplication by
`h_T` preserves complete oriented edges.

Source: §§2.2–2.3, lines 199–237. DAG node: `G05_HostSaddleConnections`.
Proof: The heights `rowHeight` are distinct, since the upper levels are strictly increasing
and exceed the bottom height. The horizontal slices of A at upper levels are nonzero:
their leading coefficient in x is the nonzero leading coefficient of q. Thus
`Polynomial.mem_roots` identifies `interpolationRows` with the 2s upper corner abscissas.
At the bottom, the A and B slices have precisely the two auxiliary A=C and the two B=C
roots. These are distinct by the geometry's strict ordering of their positive abscissas.
The union has four points, at most 2s. These observations check every hypothesis of
`positiveInterpolation` on the actual grid. `nodalValue_pos` gives positive data, hence
all three weights are positive everywhere. `nodalValue_at_vertex` and nodal interpolation
give weight `perturbedRatio d τ k` on the incoming component and weight one on the outgoing
component. Incident labels are distinct; vertex injectivity excludes additional corrections.

Write u=F_out and v=F_in at corner k. The closed incoming edge ends at k; the cyclic
identity next(previous k)=k follows from modular arithmetic. The third factor c is negative
by the corner chart. Its transversality gives D=det(grad F_out,grad F_in)≠0. Along the
incoming edge, u is negative just before its endpoint and zero at that endpoint.
The one-sided derivative is nonnegative and equals -aD, where a>0 is the regular oriented
edge speed. Since D≠0, this derivative is strictly positive, so D<0 and cD>0.
Differentiating the explicit field in (u,v) gives diag(-cD*w_in,cD*w_out): terms involving
weight derivatives vanish at the intersection. The invertible coordinate derivative
therefore conjugates the linearization to diag(-mu,rate), with mu=cD*w_in>0 and
rate=cD*w_out>0. Their quotient is the assigned ratio. `vertex_jet` multiplies this
linearization by h_T(k) for every q. `timeFactor_one_le` makes h_T(k)>0, so multiplying
both rates by it preserves their quotient and the same conjugating coordinates.

On each closed smooth source edge c(r), the q=0 field is a positive multiple of its
oriented tangent on 0<r<1 and vanishes at both endpoints by `vertex_jet`. Define its
speed as the coordinate dot product of V(c(r)) with c'(r), divided by the squared
coordinate length of c'(r). Regularity of the edge makes this speed smooth near [0,1];
it is positive inside and zero at both ends. The derivative of the speed is bounded
on [0,1], so speed(r)≤M*r and speed(r)≤M*(1-r) for some M>0. The integral of its
reciprocal from 1/2 to r is strictly increasing and tends to -infinity and +infinity at
the two endpoints. Its smooth inverse theta solves theta'=speed(theta). The curve
c∘theta is injective, solves the actual q=0 ODE globally, has exactly the open-edge
image, and has the required cyclic endpoint limits. This is `G03_RegularArcOrbit`
applied directly to the h_T-scaled speed, avoiding a second time change of a complete
orbit. It uses the same source field and the same geometric edge.

This is not a consequence of identifying the existential weights in `invariantSaddles`
with the specified `weight`: that equality has not been established and is unnecessary.
The proof must check the actual interpolation formulas as above. -/
theorem hostSaddleConnections {s : ℕ} (d : Data s) (T : ℝ) (hT : 0 ≤ T)
    (τ : ℝ) (hτ : |τ| < ratioRadius d) :
    (∀ (q : Edge s → ℝ) (k : Edge s),
      InvariantSaddles.HasForwardSaddleRatio
        (InvariantSaddles.pairValue (polynomialField d T q τ))
        (d.labeling.geometry.vertex k) (perturbedRatio d τ k)) ∧
    (∀ e : Edge s, InvariantSaddles.IsCompleteConnection
      (InvariantSaddles.pairValue (polynomialField d T 0 τ))
      (edgeSet d.labeling.geometry e) (d.labeling.geometry.vertex e)
      (d.labeling.geometry.vertex (ChebyshevGeometry.next e))) := by
  constructor
  · intro q k
    let p := d.labeling.geometry.vertex k
    let h := MvPolynomial.eval (InvariantSaddles.coordinates p)
      (PerturbationFamily.timeFactor (perturbationData d) T)
    have hj := vertex_jet d T τ q k
    have hh : 0 < h := lt_of_lt_of_le zero_lt_one
      (PerturbationFamily.timeFactor_one_le (perturbationData d) T hT _)
    refine (hostUnperturbedSaddles d τ hτ k).of_positive_jet (h := h) ?_ hh ?_
    · change InvariantSaddles.pairValue (polynomialField d T q τ) p = 0
      apply Prod.ext
      · exact congrFun hj.1 0
      · exact congrFun hj.1 1
    · apply ContinuousLinearMap.ext
      intro v
      rw [InvariantSaddles.pairValue_fderiv, smul_apply,
        InvariantSaddles.pairValue_fderiv]
      change (ContinuousLinearEquiv.finTwoArrow ℝ ℝ)
        (fderiv ℝ (field d T q τ) (InvariantSaddles.coordinates p)
          (InvariantSaddles.coordinates v)) = _
      rw [hj.2, smul_apply, map_smul]
  · intro e
    obtain ⟨a, Uc, Ua, hUc, hUa, hcU, haU, hc, ha, ha0, ha1, hapos, hV⟩ :=
      hostEdgeSpeed d T hT τ hτ e
    obtain ⟨hne, hz0, hz1, θ, _, _, _, _, hinj, _, hrange, hode, hbot, htop, _⟩ :=
      regularArcOrbit (d.labeling.geometry.edge e) a
        (InvariantSaddles.pairValue (polynomialField d T 0 τ)) Uc Ua hUc hUa hcU haU hc ha
        (d.labeling.geometry.edge_injective e) (d.labeling.geometry.edge_regular e)
        ha0 ha1 hapos hV
    simp only [d.labeling.geometry.edge_start, d.labeling.geometry.edge_finish]
      at hne hz0 hz1 hbot htop
    exact ⟨hne, hz0, hz1, d.labeling.geometry.edge e ∘ θ, hinj, hrange, hode, hbot, htop⟩

end Hilbert16.HostSourceFamily
