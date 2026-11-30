/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import LeanPool.Hilbert16.Proof.Geometry.SourceCornerRegularGerms
public import LeanPool.Hilbert16.Proof.Geometry.SourceCornerRegularGermOrientation
public import LeanPool.Hilbert16.Proof.Geometry.SourceCornerRegularGermRoot
public import LeanPool.Hilbert16.Proof.Geometry.SourceCornerRegularGermEndpoints

/-! # Branch identification and nominal orientation of the regular germs
Source: manuscript §§2.2–2.4, lines 209–274.
-/

@[expose] public section

noncomputable section
open Set
open scoped ContDiff
namespace Hilbert16
open HostSourceFamily HostSectionGaps HostCyclicPassage

/-- Identify the supplied branch centers and determine the nominal orientation
of any regular germs with the specified endpoints.

Source: manuscript §§2.2–2.4, lines 209–274; PROOF_ROUTE Section 2 items 4–5.
DAG: G11_SourceCornerRegularGermIdentification.
Proof to be formalized:
Differentiate the chart conjugacy at zero. The two chart tangents are nonzero
stable and unstable eigenvectors. The simple source saddle eigenspaces identify
them with the supplied rays up to sign. The incident-edge assumptions hin and
hout fix the positive sign at zero parameters; continuity retains it nearby.
The scalar axis equations and their exponential bounds give axis half-orbits
converging to the saddle with those normalized rays. The closed positive axis
segments lie in the supplied saddle balls at zero, by hin, hout and the source
local-arc clauses. Compactness retains this containment nearby. The axis tails
therefore avoid the entire physical section.

Use the nonzero incoming scalar derivative and the parameter implicit function
theorem to solve P.incoming(p,b(p))=0. At nominal parameters the P paths coincide
with the given regular paths on their flight intervals: ODE uniqueness identifies
the initial-value solutions, and injectivity of the supplied global nominal paths
forces the same arrival time. The same uniqueness and smooth ODE dependence give
jointly continuous finite paths near the nominal ones, even though P stores only
existential path witnesses. Choose a small closed section subpatch about zero.
On the short endpoint part transversality excludes repeated hits; on the remaining
compact reference segment injectivity separates the trajectory from the endpoint,
so shrinking the subpatch excludes all its points. Compact separation and local
transversality persist for nearby parameters and inputs. The implicit root and the
supplied hit coordinates stay within that same subpatch by continuity.

Append the stable axis tail to the incoming finite path, using forwardHalfOrbitGluing.
Compare it with the supplied stable half-orbit by saddleHalfOrbitComparison on the
full field domain. The common ray and the two no-further-hit properties for the
closed subpatch force equal endpoints (restrict SignedSection to this subpatch
before applying signedEndpoint_eq_of_halfOrbitComparison). Section injectivity
then gives b(p)=0 in the centered coordinate. Reverse time for the outgoing axis
and finite leg. The same comparison gives the supplied unstable endpoint; its
centered coordinate is unstableCoordinate(p)-stableCoordinate(p)=gap D₀ p k.

At nominal parameters the positive chart axes are the incident boundary rays.
The independent active source-factor gradients and hostCornerOrientation identify
the positive quadrant with the source interior near the vertex. Along each positive
axis the transverse source-factor derivative is nonzero, so its sign remains the
interior sign up to the chosen face. Nominal flow preserves the source-factor signs.
The inward physical section thus maps to the positive incoming face side. Apply
the same reasoning to the backward outgoing regular flow to see that its inverse
maps the inward physical side to the positive outgoing face side. The two scalar
derivatives are nonzero, hence positive. These are only nominal sign assertions;
continuity of the scalar derivatives will yield parameter-uniform positivity in
the parent theorem. Intersect the branch-comparison neighborhoods with P.W.
-/
theorem sourceCornerRegularGermIdentification {s : ℕ} (d : HostSourceFamily.Data s)
    (T : ℝ) (hT : 0 < T) (D₀ : HostSectionGaps.Data d T)
    (hglobal : ∀ j, (D₀.localData j).domain = univ)
    (hstrip : ∀ p ∈ D₀.parameters, |p.2| < ratioRadius d)
    (hsmooth : ∀ j, ContDiffOn ℝ ∞ (D₀.localData j).unstableCoordinate D₀.parameters ∧
      ContDiffOn ℝ ∞ (D₀.localData j).stableCoordinate D₀.parameters)
    (hinward : ∀ j, ∀ t ∈ Ioo (0 : ℝ) (D₀.localData j).crossSection.radius,
      finTwoArrowEquiv ℝ ((D₀.localData j).crossSection.parametrization t) ∈
        ChebyshevData.domain s) (k : Edge s)
    (C : HostNominalSaddleChartData D₀ k)
    (hin : ∀ u ∈ Ioo 0 C.radius, C.H 0 (u, 0) ∈
      edgePoint d (previous k) '' Ioo (D₀.incomingCut (previous k)) 1)
    (hout : ∀ v ∈ Ioo 0 C.radius, C.H 0 (0, v) ∈
      edgePoint d k '' Ioo 0 (D₀.outgoingCut k))
    (u v : ℝ) (hu : u ∈ Ioo 0 C.radius) (hv : v ∈ Ioo 0 C.radius)
    (hinpath : ∃ (L : ℝ) (α : ℝ → Hilbert16Target.Plane), 0 < L ∧
      α 0 = centeredParametrization D₀ 0 (previous k) 0 ∧
      α L = C.H 0 (u, 0) ∧ Function.Injective α ∧
      (∀ t, HasDerivAt α (parameterField d T 0 (α t)) t) ∧
      (∀ t, parameterField d T 0 (α t) ≠ 0))
    (houtpath : ∃ (L : ℝ) (γ : ℝ → Hilbert16Target.Plane), 0 < L ∧
      γ 0 = C.H 0 (0, v) ∧ γ L = centeredParametrization D₀ 0 k 0 ∧
      Function.Injective γ ∧
      (∀ t, HasDerivAt γ (parameterField d T 0 (γ t)) t) ∧
      (∀ t, parameterField d T 0 (γ t) ≠ 0))
    (P : SourceCornerRegularGerms D₀ k C u v) :
    0 < deriv (P.incoming 0) 0 ∧ 0 < deriv (P.outgoing 0) 0 ∧
    ∃ W : Set (Parameters s), IsOpen W ∧ (0 : Parameters s) ∈ W ∧ W ⊆ P.W ∧
      (∀ p ∈ W, (p, 0) ∈ P.A → P.incoming p 0 = 0) ∧
      (∀ p ∈ W, (p, 0) ∈ P.B → P.outgoing p 0 = gap D₀ p k) :=
  open Filter in by
  obtain ⟨hinpos, houtpos⟩ :=
    sourceCornerRegularGermOrientation d T hT D₀ hinward k C hin hout u v hu hv P
  obtain ⟨b, hb0, hb, hroot⟩ := sourceCornerRegularGermRoot P
  have hpoints := sourceCornerRegularGermEndpoints d T hT D₀ hglobal hstrip hsmooth
    k C hin hout u v hu hv hinpath houtpath P b hb0 hb hroot
  obtain ⟨W, hWsub, hW, h0W⟩ := mem_nhds_iff.mp (hpoints.and hroot)
  refine ⟨hinpos, houtpos, W, hW, h0W, fun p hp ↦ (hWsub hp).1.1, ?_, ?_⟩
  · intro p hp _
    obtain ⟨⟨hpW, hbA, _, hinpoint, _⟩, _, _, hrootp⟩ := hWsub hp
    have hpD := C.valid.2.2.1 (P.sub_W hpW)
    have hbI := (P.incoming_path p hpW (b p) hbA).1
    have hstableI := ((D₀.localData (previous k)).stable_hit p hpD).1
    have hcoords := congrArg (D₀.localData (previous k)).crossSection.coordinate hinpoint
    change (D₀.localData (previous k)).crossSection.coordinate
        ((D₀.localData (previous k)).crossSection.parametrization
          (movingCenter D₀ p (previous k) + b p)) =
      (D₀.localData (previous k)).crossSection.coordinate
        ((D₀.localData (previous k)).crossSection.parametrization
          ((D₀.localData (previous k)).stableCoordinate p)) at hcoords
    have hbI' : movingCenter D₀ p (previous k) + b p ∈
        Ioo (-(D₀.localData (previous k)).crossSection.radius)
          (D₀.localData (previous k)).crossSection.radius := by
      obtain ⟨hl, hr⟩ := hbI
      constructor <;> linarith
    rw [(D₀.localData (previous k)).crossSection.left_inverse _ hbI',
      (D₀.localData (previous k)).crossSection.left_inverse _ hstableI] at hcoords
    have hbzero : b p = 0 := by
      change (D₀.localData (previous k)).stableCoordinate p + b p =
        (D₀.localData (previous k)).stableCoordinate p at hcoords
      linarith
    simpa only [hbzero] using hrootp
  · intro p hp _
    obtain ⟨⟨hpW, _, hzeroB, _, houtpoint⟩, _⟩ := hWsub hp
    have hpD := C.valid.2.2.1 (P.sub_W hpW)
    have houtI := (P.outgoing_path p hpW 0 hzeroB).1
    have hunstableI := ((D₀.localData k).unstable_hit p hpD).1
    have hcoords := congrArg (D₀.localData k).crossSection.coordinate houtpoint
    change (D₀.localData k).crossSection.coordinate
        ((D₀.localData k).crossSection.parametrization
          (movingCenter D₀ p k + P.outgoing p 0)) =
      (D₀.localData k).crossSection.coordinate
        ((D₀.localData k).crossSection.parametrization
          ((D₀.localData k).unstableCoordinate p)) at hcoords
    have houtI' : movingCenter D₀ p k + P.outgoing p 0 ∈
        Ioo (-(D₀.localData k).crossSection.radius) (D₀.localData k).crossSection.radius := by
      obtain ⟨hl, hr⟩ := houtI
      constructor <;> linarith
    rw [(D₀.localData k).crossSection.left_inverse _ houtI',
      (D₀.localData k).crossSection.left_inverse _ hunstableI] at hcoords
    change (D₀.localData k).stableCoordinate p + P.outgoing p 0 =
      (D₀.localData k).unstableCoordinate p at hcoords
    change P.outgoing p 0 =
      (D₀.localData k).unstableCoordinate p - (D₀.localData k).stableCoordinate p
    linarith

end Hilbert16
