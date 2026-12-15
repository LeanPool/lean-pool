/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import LeanPool.Hilbert16.Proof.Geometry.ChebyshevData
public import LeanPool.Hilbert16.Proof.Geometry.InvariantSaddles
public import LeanPool.Hilbert16.Proof.Geometry.EdgeSamples
public import LeanPool.Hilbert16.Proof.Geometry.PerturbationFamily
public import LeanPool.Hilbert16.Proof.Geometry.SeparatrixGap
public import LeanPool.Hilbert16.Proof.Geometry.ConnectionDecoupling
public import LeanPool.Hilbert16.Proof.Geometry.HostSourceFamily
public import LeanPool.Hilbert16.Proof.Geometry.HostPerturbationBounds
public import LeanPool.Hilbert16.Proof.Geometry.HostPerturbationDynamics

/-!
# Degree, fixed saddle jets and component blocks for the source perturbations

Source: `literature/source/Hilbert16_PowerLowerBound_Proof.tex`, §2.3, lines 217–250;
`coord/PROOF_ROUTE.md`, Section 2, item 3. DAG node: `G05_Perturbations`.

We use the existing `HostSourceFamily` formulas, with their actual source grids, positive
weights, full edge sample indicators and cyclic labels. Its input contains geometry and
positive nominal ratios, but no assumptions about the polynomial field, gaps or Jacobian.
The theorem constructs actual `SeparatrixGap.LocalData` on one common parameter neighborhood.
The Euclidean gradient square is written as a sum of coordinate squares: the default norm
on the frozen plane `Fin 2 → ℝ` is not the Euclidean norm.
-/

@[expose] public section

noncomputable section

open Set Filter
open scoped Topology ContDiff

namespace Hilbert16.Perturbations

open Hilbert16Target (Plane fieldValue)
open HostSourceFamily

/-- The explicit source perturbations have degree at most `20s`, fix the first jets at
component intersections, preserve forward saddle ratios, and give a smooth geometric gap
whose derivative at zero has the source's three component blocks.

Source: §2.3, lines 217–250 of `literature/source/Hilbert16_PowerLowerBound_Proof.tex`;
DAG node `G05_Perturbations`, with the ten-step proof recorded there. All fields below are
the specified source polynomials, not arbitrary fields satisfying dynamical hypotheses.
Degree statements hold for every real `T,q,τ`; dynamics require `T≥0` and the original
positive-ratio neighborhood. Sections are fixed before the perturbation and may be shortened.

Proof (to be formalized in stage 3):

1. Identify the polynomial lifts in HostSourceFamily/SamplingData with those in G03:
   A and C agree by unfolding, and B agrees by the distributive/associative ring laws.
   Their evaluations are the original Chebyshev factors. The actual horizontal slices
   are nonzero polynomials of degree 2s. Polynomial.mem_roots and roots.toFinset therefore
   identify their root finsets with the complete G03 corner rows and G04 sample rows.
   The bottom corner row is the union of the A=C and B=C rows, retaining all four nodes;
   all other corner rows have 2s nodes. Distinct source heights give 2s+1 corner rows.
   G04 gives s and s+1 sampler rows of 2s nodes each. On those rows, edgeSamples membership
   equals edge membership; unfold Lagrange.interpolate to identify samplerOnRows with
   G04's unsquared indicatorPolynomial, including both samples of a double-sample edge.
   Thus the actual P_A,P_B degrees are at most 3s-2,3s-1 and P_C=1. This checks the
   explicit formulas; G03's existential choice of weights is not silently identified
   with the specified weights here.

2. Vertex injectivity makes nodalValue at a corner exactly the incoming-component ratio
   and one on the other components. At the two auxiliary bottom nodes all values are one.
   The squared interpolation formula has degree at most 2((2s)+(2s-1))=8s-2 for every τ,
   even if some nodal values are nonpositive outside the ratio neighborhood. In that
   neighborhood every value is positive. The G02 squared-basis construction gives positive
   weights everywhere. The G03 cofactor and corner calculation now applies to these actual
   weights: with u=F_out,v=F_in and third factor c<0, write
   D=det(grad F_out,grad F_in). The oriented incoming arc has u<0 increasing to zero,
   tangent a J grad F_in with a>0, so its endpoint derivative -aD>0. Transversality gives
   D<0 and cD>0. The linearization in (u,v) is diag(-cD*w_in,cD*w_out). The assigned
   weights give forward ratio w_in/w_out=perturbedRatio. All edges have positive speed
   in the given orientation and no interior equilibrium. The G03 complete-edge argument
   supplies the actual connections between vertex e and vertex (next e).

3. The source A,B degrees are at most 2s and C has degree one. Since s≥2, the first
   two sum-of-squares factors in Z have degree at most 4s, and the last has degree two.
   Hence deg Z≤8s+2 and deg h_T≤8s+2, including T=0. Use partialDegreeBound on A,B to
   bound their gradient coordinates by 2s-1; grad C=(0,-1). Product and finite-sum degree
   bounds give deg Y_A≤2(2s+1)+(3s-2)+(2s-1)=9s-1, deg Y_B≤9s and deg Y_C≤8s.
   The base field has degree at most (8s-2)+4s=12s-2, so h_T X0 has degree at most
   20s. Every added direction has degree at most 20s. No noncancellation assertion or
   positivity assumption on T,q,τ is needed for these upper bounds. Evaluating each
   polynomial monomial proves joint smoothness in (q,τ,z). Z is nonnegative because
   each factor is a sum of squares, whence h_T≥1 whenever T≥0.

4. At any intersection of two different components, the complementary product for
   every direction contains a vanishing factor. Write a coordinate of a direction
   as K² P partial_j F. Its differential is
   2KP(partial_j F)dK + K²(partial_j F)dP + K²P d(partial_j F), so both its value
   and its full spatial derivative vanish when K=0. Differentiation of the finite
   monomial expansion identifies the formal polynomial derivatives with actual real
   derivatives. This also covers auxiliary A=C intersections, triple intersections
   if present, zero coordinates, and vanishing orders higher than two.

5. On F_i=0, every direction of another component contains F_i² and has zero value
   and derivative. For a direction of component i, its dot product with grad F_i is
   K_i² P_e times the sum of the squared gradient coordinates. On an actual open edge,
   K_i is nonzero and grad F_i is nonzero by the source geometry, so the prefactor is
   positive. When all active-component q entries vanish, the perturbed field on that
   entire component is exactly h_T X0. This is an equality of fields, not merely of
   normal variations. No sign of P_e away from the sampling grid is claimed.

6. At a corner X0=0. The product rule and the zero jets give V_q=0 and
   D V_q=h_T D X0 for every q. The two eigenvalues and their eigenvectors are those
   of X0, scaled by h_T>0, so the stable-to-unstable ratio is unchanged. This fixes
   the linearization as q varies at fixed T,τ; it does not equate it with D X0.
   On the compact closure of each edge, 1≤h_T≤H for some finite H. For its complete
   X0 orbit γ₀(t₀), the time change t(t₀)=∫₀^{t₀} 1/h_T(γ₀(r)) dr has derivative
   between 1/H and 1. It is a smooth increasing bijection of ℝ. Its inverse gives
   a complete h_T X0 orbit with the same image, orientation and both saddle limits.

7. Fix T≥0 and admissible τ. For each supplied section, translate this complete orbit
   so its point at time zero is the section origin. The hypotheses on S give exactly
   that point on the edge and transversality there. Set L_e to the linear subspace
   of q with q_j=0 for every j in the component of e. Polynomial smoothness, the fixed
   saddle jets, opposite-sign eigenvalues and the restricted-field identity verify
   every hypothesis of G05_ConnectionDecoupling on the full parameter/state space.
   Apply it to obtain actual local branch hits and their smooth signed coordinates.
   Its endpoint identification gives the stated cyclic endpoints. Its section has
   the original parametrization and coordinate with possibly smaller positive radius.
   On L_e both coordinates and their difference are zero, and the Fréchet derivative
   of the gap annihilates L_e. For a different component, Pi.single e' 1 belongs to L_e,
   giving both displayed derivative statements. This uses the existing genuine-gap
   construction; it assumes no Melnikov formula, rank theorem or prebuilt smooth gap.

8. Intersect the finitely many open parameter neighborhoods. Restrict each LocalData
   to that intersection, retaining its domain, section, functions and branch choices;
   all fields and smoothness assertions restrict. The same total gap functions have
   the same derivatives at zero. This gives a common neighborhood for all edges.
   Higher-order mixed parameter dependence outside L_e remains unrestricted.
-/
theorem perturbations {s : ℕ} (d : HostSourceFamily.Data s) :
    let p := perturbationData d
    let g := d.labeling.geometry
    let Z := PerturbationFamily.concentrationPolynomial
      p.A p.B p.C p.heightProductA p.heightProductB
    let V := HostSourceFamily.field d
    Z.totalDegree ≤ 8 * s + 2 ∧
    (∀ T : ℝ, (PerturbationFamily.timeFactor p T).totalDegree ≤ 8 * s + 2) ∧
    (∀ (e : Edge s) (j : Fin 2),
      (PerturbationFamily.direction p e j).totalDegree ≤
        match p.component e with
        | .A => 9 * s - 1
        | .B => 9 * s
        | .C => 8 * s) ∧
    (∀ (T τ : ℝ) (q : Edge s → ℝ) (j : Fin 2),
      (polynomialField d T q τ j).totalDegree ≤ 20 * s) ∧
    (∀ T : ℝ, ContDiff ℝ ∞
      (fun x : Parameters s × Plane ↦ parameterField d T x.1 x.2)) ∧
    (∀ z : Plane, 0 ≤ MvPolynomial.eval z Z) ∧
    (∀ T : ℝ, 0 ≤ T → ∀ z : Plane,
      1 ≤ MvPolynomial.eval z (PerturbationFamily.timeFactor p T)) ∧
    (∀ (z : Plane) (i j : PerturbationFamily.Component), i ≠ j →
      MvPolynomial.eval z (PerturbationFamily.componentPolynomial p i) = 0 →
      MvPolynomial.eval z (PerturbationFamily.componentPolynomial p j) = 0 →
      ∀ e : Edge s,
        fieldValue (PerturbationFamily.direction p e) z = 0 ∧
        fderiv ℝ (fieldValue (PerturbationFamily.direction p e)) z = 0) ∧
    (∀ (i : PerturbationFamily.Component) (e : Edge s) (z : Plane),
      MvPolynomial.eval z (PerturbationFamily.componentPolynomial p i) = 0 →
      p.component e ≠ i →
        fieldValue (PerturbationFamily.direction p e) z = 0 ∧
        fderiv ℝ (fieldValue (PerturbationFamily.direction p e)) z = 0) ∧
    (∀ (e : Edge s) (z : Plane),
      let F := PerturbationFamily.componentPolynomial p (p.component e)
      let K := PerturbationFamily.complementProduct p (p.component e)
      (∑ j : Fin 2, MvPolynomial.eval z (MvPolynomial.pderiv j F) *
        fieldValue (PerturbationFamily.direction p e) z j) =
      MvPolynomial.eval z K ^ 2 * MvPolynomial.eval z (p.P e) *
        ∑ j : Fin 2, MvPolynomial.eval z (MvPolynomial.pderiv j F) ^ 2) ∧
    (∀ (e : Edge s) (z : Plane),
      z ∈ InvariantSaddles.coordinates '' edgeSet g e →
      0 < MvPolynomial.eval z (PerturbationFamily.complementProduct p (p.component e)) ^ 2 *
        ∑ j : Fin 2, MvPolynomial.eval z
          (MvPolynomial.pderiv j (PerturbationFamily.componentPolynomial p (p.component e))) ^ 2) ∧
    (∀ (i : PerturbationFamily.Component) (T τ : ℝ) (q : Edge s → ℝ) (z : Plane),
      MvPolynomial.eval z (PerturbationFamily.componentPolynomial p i) = 0 →
      (∀ e : Edge s, p.component e = i → q e = 0) →
        V T q τ z = MvPolynomial.eval z (PerturbationFamily.timeFactor p T) •
          fieldValue (unperturbedField d τ) z) ∧
    (∀ T : ℝ, 0 ≤ T → ∀ τ : ℝ, |τ| < ratioRadius d →
      (∀ (q : Edge s → ℝ) (k : Edge s),
        let z := InvariantSaddles.coordinates (g.vertex k)
        V T q τ z = 0 ∧
        fderiv ℝ (V T q τ) z =
          MvPolynomial.eval z (PerturbationFamily.timeFactor p T) •
            fderiv ℝ (fieldValue (unperturbedField d τ)) z ∧
        InvariantSaddles.HasForwardSaddleRatio
          (InvariantSaddles.pairValue (polynomialField d T q τ))
          (g.vertex k) (perturbedRatio d τ k)) ∧
      (∀ e : Edge s, InvariantSaddles.IsCompleteConnection
        (InvariantSaddles.pairValue (polynomialField d T 0 τ))
        (edgeSet g e) (g.vertex e) (g.vertex (ChebyshevGeometry.next e))) ∧
      ∀ S : Edge s → SeparatrixGap.SignedSection,
        (∀ e, (S e).parametrization 0 ∈ InvariantSaddles.coordinates '' edgeSet g e) →
        (∀ e, (deriv (S e).parametrization 0) 0 * V T 0 τ ((S e).parametrization 0) 1 -
          (deriv (S e).parametrization 0) 1 * V T 0 τ ((S e).parametrization 0) 0 ≠ 0) →
        ∃ U : Set (Edge s → ℝ), IsOpen U ∧ 0 ∈ U ∧
          ∃ D : (e : Edge s) → SeparatrixGap.LocalData U (fun q ↦ V T q τ),
            ∀ e : Edge s,
              (D e).crossSection.radius ≤ (S e).radius ∧
              (D e).crossSection.parametrization = (S e).parametrization ∧
              (D e).crossSection.coordinate = (S e).coordinate ∧
              (∀ q ∈ U,
                (D e).outgoing.equilibrium q = InvariantSaddles.coordinates (g.vertex e) ∧
                (D e).incoming.equilibrium q =
                  InvariantSaddles.coordinates (g.vertex (ChebyshevGeometry.next e))) ∧
              ContDiffOn ℝ ∞ (D e).unstableCoordinate U ∧
              ContDiffOn ℝ ∞ (D e).stableCoordinate U ∧
              ContDiffOn ℝ ∞ (D e).gap U ∧
              (∀ q ∈ U, (∀ e' : Edge s, p.component e' = p.component e → q e' = 0) →
                (D e).unstableCoordinate q = 0 ∧ (D e).stableCoordinate q = 0 ∧
                  (D e).gap q = 0) ∧
              (∀ v : Edge s → ℝ,
                (∀ e' : Edge s, p.component e' = p.component e → v e' = 0) →
                fderiv ℝ (D e).gap 0 v = 0) ∧
              (∀ e' : Edge s, p.component e' ≠ p.component e →
                HasDerivAt (fun t : ℝ ↦
                  (D e).gap (t • (Pi.single e' (1 : ℝ) : Edge s → ℝ))) 0 0 ∧
                fderiv ℝ (D e).gap 0 (Pi.single e' (1 : ℝ)) = 0)) := by
  classical
  dsimp only
  obtain ⟨sampling⟩ := EdgeSampling.exists_edgeSamples s d.two_le
  have hZ : (PerturbationFamily.concentrationPolynomial
      (perturbationData d).A (perturbationData d).B (perturbationData d).C
      (perturbationData d).heightProductA (perturbationData d).heightProductB).totalDegree ≤
        8 * s + 2 :=
    sampling.Z_degree.le
  have htime (T : ℝ) :
      (PerturbationFamily.timeFactor (perturbationData d) T).totalDegree ≤ 8 * s + 2 := by
    apply (MvPolynomial.totalDegree_add _ _).trans
    apply max_le
    · simp
    · apply (MvPolynomial.totalDegree_mul _ _).trans
      simpa only [MvPolynomial.totalDegree_C, zero_add] using hZ
  obtain ⟨hdirection, hfield⟩ := hostPerturbationBounds d
  obtain ⟨hpositive, hdynamics⟩ := hostPerturbationDynamics d
  obtain ⟨hnonneg, htimeone, hintersection, hoff, hnormal, hrestricted⟩ :=
    PerturbationFamily.perturbationAlgebra (perturbationData d)
  exact ⟨hZ, htime, hdirection, hfield, parameterField_contDiff d,
    hnonneg, htimeone, hintersection, hoff, hnormal, hpositive,
    fun i T τ q z hi hq ↦ hrestricted (unperturbedField d τ) i T q z hi hq, hdynamics⟩

end Hilbert16.Perturbations
