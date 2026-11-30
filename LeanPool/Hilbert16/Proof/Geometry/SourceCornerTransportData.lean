/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import LeanPool.Hilbert16.Proof.Geometry.HostCyclicPassage
public import LeanPool.Hilbert16.Proof.Geometry.HostSectionParameterRestriction
public import LeanPool.Hilbert16.Paper.RegularSectionTransport
public import LeanPool.Hilbert16.Proof.Geometry.SourceCornerCharts
public import LeanPool.Hilbert16.Proof.Analysis.CompactCornerTransport

/-!
# Matching one physical source passage to scalar transport

Source: `literature/source/Hilbert16_PowerLowerBound_Proof.tex`, §2.4, lines 253–274;
`coord/PROOF_ROUTE.md`, Section 2, items 4–5. DAG: `G11_SourceCornerTransportData`.
This is the geometric input to weighted composition. It constructs charts and actual
trajectories, but asserts no weighted estimate for the composed physical passage.
-/

@[expose] public section

noncomputable section
namespace Hilbert16
open Set HostSourceFamily HostSectionGaps HostCyclicPassage RegularSectionTransport
open scoped ContDiff

/-- Construct the inputs of scalar weighted transport using the supplied physical sections.

Source: §2.4, lines 253–274, with the authorized forward-direction correction.
The linear equivalence E changes only parameter coordinates. Its compact parameter set
is exactly the image of the physical closed ball. The equality for the composed map,
the outgoing zero and the exponent refer to the original field and stable-centered
sections. Neither the scalar transport conclusion nor C¹ regularity of its error is
assumed. The coefficient on W extends the explicit b*C*a^nu coefficient on the ball.

Proof to be formalized:
1. Fix k and T. Apply sourceEdgeSaddleData and hostSaddleConnections, together with the
source vertex jet, to obtain smooth positive stable/unstable rates with quotient exactly
perturbedRatio d p.2 k. The field and its saddle are smooth in (q,tau); its linearization
is independent of q. Use the finite-coordinate linear equivalence from Parameters s to
Fin(S+1) → ℝ and the finTwoArrow equivalence for the state. Apply forward_dulac on a
smaller neighborhood of zero. Reverse chart axes as necessary so their positive rays
are the supplied incoming and outgoing boundary rays. The source interior sector lies
between them. The corrected passage goes from (u0,t) to (D(t),v0).
2. Apply saddleHalfOrbitComparison to identify these axes with the supplied half-branches.
At zero, sourceEdgeSaddleData supplies finite regular arcs from the incoming physical
section to the incoming saddle cut and from the outgoing cut to the outgoing physical
section. Apply localPassage on these arcs. Its smooth inverse permits all needed chart
changes. Uniqueness of the labeled half-branches identifies the incoming zero with the
supplied stable hit and the outgoing zero with the supplied unstable hit. Subtracting
the supplied stable output coordinate proves j(p,0)=gap D p k, not a chosen offset.
3. At zero, hinward identifies positive scalar inputs with the same interior saddle
sector on both physical sections. Nonvanishing regular-passage derivatives therefore
have positive signs. Shrink an open parameter neighborhood W of zero inside every chart
domain and D₀.parameters so both slopes stay positive. The smooth hit functions keep the
moving centers and outgoing hits inside the unchanged physical section radii. This leaves
a uniform positive margin after a further parameter restriction.
4. Concatenate the incoming regular, saddle, and outgoing regular paths, adding their
strictly positive times. At each seam their endpoints agree and the smooth ODE identifies
the derivatives; equivalently use ODE uniqueness to obtain one solution on the whole
closed time interval. Smooth finite-time ODE dependence and transverse hitting give
smooth passage and flight on an open positive-input domain. At the selected corner use
open neighborhoods of the three reference pieces, enlarging the corner neighborhood to
contain the supplied fixed cuts; its open interior sector excludes the saddle. For every
other corner take incoming/corner/outgoing neighborhoods univ, the sector the complement
of the vertex, and an empty transition domain. These choices give N and R. The map R at
k is exactly j(p,D(p,h(p,t))), with all three original-field trajectories retained.
5. Choose a positive closed parameter ball inside W, with a slightly larger compact ball
still inside the construction neighborhoods. Compactness and the positive input domains
give one radius u>0 on the smaller ball. Smooth regular maps on a neighborhood of the
larger ball times a small closed scalar strip give ScalarC2On there; their first two scalar
derivatives are jointly continuous, and their slopes are positive. Choose E as above and
A.parameters=E '' closedBall 0 r. Transfer the incoming and outgoing scalar maps, the
forward Dulac coefficient, exponent, and its weighted remainder into TransportData A.
Continuity and compactness give positive lower and finite upper exponent bounds; shrink
the positive Dulac error exponent if necessary to be below that lower bound and one.
Shrinking its input radius below one preserves the weighted estimate with the smaller
exponent. All data in A concern the corner expansion before regular transport.
6. On W set kappa=b*C*a^nu from the same chart coefficients. Smooth positive slopes,
the continuous positive corner coefficient, and positive-base real powers make kappa
positive and continuous. It agrees with A.kappa after E. The exact chart, branch and
exponent identities give the four displayed matching conditions. Restricting parameters
changes no physical section, cut, branch hit or field. All constants may depend on k,T.
-/
theorem sourceCornerTransportData {s : ℕ} (d : HostSourceFamily.Data s)
    (T : ℝ) (hT : 0 < T) (D₀ : HostSectionGaps.Data d T)
    (hglobal : ∀ j, (D₀.localData j).domain = univ)
    (hstrip : ∀ p ∈ D₀.parameters, |p.2| < ratioRadius d)
    (hsmooth : ∀ j, ContDiffOn ℝ ∞ (D₀.localData j).unstableCoordinate D₀.parameters ∧
      ContDiffOn ℝ ∞ (D₀.localData j).stableCoordinate D₀.parameters)
    (hinward : ∀ j, ∀ t ∈ Ioo (0 : ℝ) (D₀.localData j).crossSection.radius,
      finTwoArrowEquiv ℝ ((D₀.localData j).crossSection.parametrization t) ∈
        ChebyshevData.domain s) (k : Edge s) :
    ∃ (W : Set (Parameters s)) (hW : IsOpen W) (hzero : (0 : Parameters s) ∈ W)
      (hsub : W ⊆ D₀.parameters),
      let D := D₀.restrictParameters W hW hzero hsub
      ∃ (N : HostCyclicPassage.Neighborhoods D) (R : HostCyclicPassage.TransitionMaps D N)
        (r u : ℝ) (m : ℕ) (E : Parameters s ≃L[ℝ] (Fin m → ℝ))
        (A : TransportData m) (κ : Parameters s → ℝ),
        let P := Metric.closedBall (0 : Parameters s) r
        0 < r ∧ P ⊆ W ∧ IsCompact P ∧ 0 < u ∧
        P ×ˢ Ioo (0 : ℝ) u ⊆ R.domain k ∧
        (ContDiffOn ℝ ∞ (fun z : Parameters s × ℝ ↦ R.passage k z.1 z.2) (R.domain k) ∧
          ContDiffOn ℝ ∞ (fun z : Parameters s × ℝ ↦ R.flight k z.1 z.2) (R.domain k)) ∧
        (ContinuousOn κ W ∧ ∀ p ∈ W, 0 < κ p) ∧
        A.parameters = E '' P ∧
        (∀ p ∈ P, A.nu (E p) = perturbedRatio d p.2 k) ∧
        (∀ p ∈ P, A.outgoing (E p) 0 = gap D p k) ∧
        (∀ p ∈ P, A.kappa (E p) = κ p) ∧
        (∀ p ∈ P, ∀ t ∈ Ioo 0 u, A.transported (E p) t = R.passage k p t) := by
  obtain ⟨W, hW, hzero, hsub, N, R, u, m, E, nu, C, corner, t₀, eta, K, S,
    hu, hdomain, hsmoothR, hnu, hnupos, H, hratio, hgap, hpassage⟩ :=
    sourceCornerCharts d T hT D₀ hglobal hstrip hsmooth hinward k
  obtain ⟨ε, hε, hεW⟩ := Metric.isOpen_iff.mp hW 0 hzero
  let r := ε / 2
  let P := Metric.closedBall (0 : Parameters s) r
  have hr : 0 < r := half_pos hε
  have hPW : P ⊆ W := (Metric.closedBall_subset_ball (half_lt_self hε)).trans hεW
  have hP : IsCompact P := isCompact_closedBall _ _
  obtain ⟨A, hAP, hAnu, hAin, hAout, _, hcorner, hκcont, hκpos⟩ :=
    compactCornerTransport (hP.image E.continuous) (image_mono hPW)
      nu C corner t₀ eta K hnu hnupos H S
  refine ⟨W, hW, hzero, hsub, N, R, r, u, m, E, A, (fun p ↦ A.kappa (E p)),
    hr, hPW, hP, hu, (prod_mono hPW Subset.rfl).trans hdomain, hsmoothR,
    ⟨hκcont.comp E.continuous.continuousOn (fun p hp ↦ mem_image_of_mem E hp),
      fun p hp ↦ hκpos (E p) (mem_image_of_mem E hp)⟩, hAP, ?_, ?_, ?_, ?_⟩
  · intro p hp
    rw [hAnu]
    exact hratio p (hPW hp)
  · intro p hp
    rw [hAout]
    exact hgap p (hPW hp)
  · intro p _
    rfl
  · intro p hp t ht
    obtain ⟨hin, heq⟩ := hpassage p (hPW hp) t ht
    unfold RegularSectionTransport.TransportData.transported
    rw [hAin, hcorner (E p) (mem_image_of_mem E hp) _ hin, hAout]
    exact heq

end Hilbert16
