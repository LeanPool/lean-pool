/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import LeanPool.Hilbert16.Proof.Geometry.InvariantSaddles
public import LeanPool.Hilbert16.Proof.Geometry.EdgeSamples
public import LeanPool.Hilbert16.Proof.Geometry.ConnectionDecoupling
public import LeanPool.Hilbert16.Proof.Geometry.HostSourceSmoothness
public import LeanPool.Hilbert16.Proof.Geometry.PerturbationAlgebra
public import LeanPool.Hilbert16.Proof.Geometry.FieldIntersectionJet
public import LeanPool.Hilbert16.Proof.Geometry.HostNormalPrefactor
public import LeanPool.Hilbert16.Proof.Geometry.HostSaddleConnections
public import LeanPool.Hilbert16.Proof.Geometry.HostLocalSections

/-!
# The specified host's preserved saddles and geometric splitting blocks

Source: `literature/source/Hilbert16_PowerLowerBound_Proof.tex`, §§2.2–2.3, lines 199–250.
DAG node: `G05_HostPerturbationDynamics`.
-/

@[expose] public section

noncomputable section
open Set Filter
open scoped Topology ContDiff

namespace Hilbert16.Perturbations
open Hilbert16Target (Plane fieldValue)
open HostSourceFamily

/-- Geometry and actual local splitting for the specified source field.

Source: §§2.2–2.3, lines 199–250; DAG node `G05_HostPerturbationDynamics`.
Proof: Match the component polynomial evaluations and their analytic derivatives to
the original scalar factors by expanding their finite monomial expressions. On an
open edge geometry gives strictly negative other factors. The active gradient is
nonzero: otherwise its positive rotated multiple, the regular edge tangent, would
vanish. The complementary square and the sum of gradient coordinate squares are
therefore strictly positive. The sum of squares is Euclidean, not the Plane norm.

Match the actual interpolation root finsets with G03's complete corner rows using
Polynomial.mem_roots and nonzero horizontal slices. At a vertex, injectivity makes
nodalValue precisely the assigned incoming ratio, or one on the other components;
the two auxiliary bottom nodes receive one. G02's squared Lagrange calculation gives
these exact values and strictly positive weights when |τ|<ratioRadius. In the corner
coordinates u=F_out,v=F_in, write c<0 for the third factor and
D=det(grad F_out,grad F_in). The incoming oriented regular edge has u<0 increasing
to zero with tangent a J grad F_in, a>0, so -aD>0 and cD>0. The derivative is
 diag(-cD*w_in,cD*w_out). The forward stable-to-unstable ratio is the prescribed
w_in/w_out. This calculation concerns the specified weights; do not identify them
with an existential choice in invariantSaddles. Positive weights also make each
regular oriented edge a complete connection, by the G03 regular-edge argument.

PerturbationAlgebra.intersection_zero_jet kills every added direction and its spatial
derivative at a corner. Since X0 vanishes there, `field_intersection_jet` gives exactly
D V_q=h_T D X0. timeFactor_one_le makes this a positive scalar multiple, so the
same diagonalizing coordinates give the same ratio and opposite-sign eigenvalues
for all q. On each compact closed edge, 1≤h_T≤H. For a complete base orbit γ0,
the time change t(t0)=∫₀^t0 1/h_T(γ0(r)) dr has derivative in [1/H,1], hence is
a smooth increasing bijection of ℝ. Its inverse supplies a complete h_T X0 orbit
with the same image, cyclic endpoints and orientation.

For each chosen transverse signed section, translate the complete orbit to its
origin. Convert pair coordinates to Plane by the fixed linear equivalence. Distinct
vertices and opposite-sign eigenvalues supply the endpoint hypotheses of
connectionDecoupling. parameterField_contDiff supplies joint smoothness on the full
parameter/state space. Use the linear subspace L_e of parameters zero on the active
component. field_on_component gives equality with the reference field along the
entire orbit for all parameters in L_e. All hypotheses of connectionDecoupling now
hold, and its conclusion gives genuine continued unstable/stable hits, zero signed
coordinates and gap on L_e, smoothness, and derivative annihilation of L_e.

Intersect the finitely many open parameter neighborhoods. Restrict each LocalData
record and all its witnesses to this common neighborhood; keep its total coordinate
functions and its shortened section unchanged. Smoothness restricts and derivatives
at zero remain those of the same functions. Every Pi.single e' 1 from another
component belongs to L_e, giving both its one-variable zero derivative and the zero
Fréchet derivative value. The section parametrizations and coordinate functions are
preserved, as are the cyclic endpoint identifications. This makes no nonlinear
independence claim away from L_e and uses no Melnikov formula or rank assertion.
-/
theorem hostPerturbationDynamics {s : ℕ} (d : HostSourceFamily.Data s) :
    let p := perturbationData d
    let g := d.labeling.geometry
    let V := HostSourceFamily.field d
    (∀ (e : Edge s) (z : Plane),
      z ∈ InvariantSaddles.coordinates '' edgeSet g e →
      0 < MvPolynomial.eval z (PerturbationFamily.complementProduct p (p.component e)) ^ 2 *
        ∑ j : Fin 2, MvPolynomial.eval z
          (MvPolynomial.pderiv j (PerturbationFamily.componentPolynomial p (p.component e))) ^ 2) ∧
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
  refine ⟨normalPrefactor_pos d, ?_⟩
  intro T hT τ hτ
  obtain ⟨hsaddles, hconnections⟩ := hostSaddleConnections d T hT τ hτ
  refine ⟨?_, hconnections, hostLocalSections d T τ (hsaddles 0) hconnections⟩
  intro q k
  exact ⟨(vertex_jet d T τ q k).1, (vertex_jet d T τ q k).2, hsaddles q k⟩

end Hilbert16.Perturbations
