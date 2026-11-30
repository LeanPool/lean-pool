/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import LeanPool.Hilbert16.Proof.Geometry.HostCyclicPassage
public import LeanPool.Hilbert16.Proof.Geometry.CompatiblePassagePointwise
public import LeanPool.Hilbert16.Proof.Geometry.TransitionChainAdmissible
public import LeanPool.Hilbert16.Proof.Geometry.LocalReturnOfPointwise

/-!
# Simultaneous analytic and first-return refinement of source sections

Source: manuscript §2.4, lines 269–280; `coord/PROOF_ROUTE.md`, Section 2 items 4–5.
This isolates the geometric compatibility obligation. The input contains actual labeled
branch hits and inward sections, but no assumed passage, expansion or first-return map.
-/

@[expose] public section

noncomputable section
namespace Hilbert16.HostCyclicPassage
open Set HostSourceFamily HostSectionGaps
open Hilbert16Target (Plane)
open scoped ContDiff

/-- Refine supplied inward source sections using one construction for the Dulac maps
and the first-return witnesses.

Source: manuscript §2.4, lines 269–280; corrected Dulac direction in PROOF_ROUTE,
Section 2 items 4–5. DAG: G11_CompatiblePassageRefinement.
The two coordinate equalities preserve the old gap on the new domain, but do not
assert or imply equality of independently chosen transition maps.

Proof:
1. Apply G11B_SeparatedCyclicNeighborhoods to the supplied smooth branch coordinates
and inward interval. Retain its parameter restriction, shorter sections, the fixed
separated neighborhoods, saddle charts with positive coordinate speeds and correct
ratio, regular flow tubes, and actual local paths. All section functions and both
branch coordinates agree with the original data on the new parameter neighborhood.
Keep a larger closed initial-section patch for the separation margins. The incoming
and outgoing flow tubes represent the entire retained section as their time-zero
slice, including its negative side. These geometric data, rather than just an
existential FirstReturnTube conclusion, must be retained in the rest of the proof.

2. In the same corner charts, choose smaller incoming/outgoing cuts and regular
crossing windows. G09E_LocalPassage supplies smooth incoming and outgoing scalar
maps. Local uniqueness of the labeled separatrices identifies their limiting hits
with the supplied D branch coordinates. Center the incoming scalar map at the stable
hit and the outgoing one at the stable hit on the next section. Thus h(p,0)=0 and
j(p,0)=gap D p k. The inward orientation gives positive slopes; restrict parameters
to preserve them and the positive saddle ratios. The original field is unchanged.

3. Apply G09_ForwardDulac in the forward stable-to-unstable direction and compose
these actual incoming, corner and outgoing paths. At every small positive input
they form a transition within the selected supports. They agree with any previously
selected supported local transition from that input: ODE uniqueness identifies paths
until the first candidate exit; the regular flow coordinate is strictly increasing,
and the positive saddle coordinates strictly decrease/increase. Each leg therefore
crosses its prescribed cut at most once and cannot represent a later exit. This is
a local statement for each input, and does not require a complete cyclic chain.
Either retain these identified passages or define R by this same composition.
G09D_SmoothODEDependence and the transverse hitting-time theorem give smooth passage
and flight functions at every positive input. Compactness of a smaller parameter
neighborhood and finite intersection give the whole nonempty product strip
D.parameters times (0,epsilon). No bound on flight times as input tends to zero is used.

4. Apply G09E_RegularSectionTransport to the same composition. Its translation is
exactly gap D and its leading coefficient is b*C_corner*a^nu>0, continuous near zero.
Choose a positive closed parameter ball P inside this neighborhood. On P all finitely
many ratios have a positive lower bound, and the coordinate derivatives are bounded.
Take the finite minimum of admissible input radii and error exponents and a maximum
of constants. Choose eta strictly between zero and the minimum of one and all the
ratios, and choose tStar<min(epsilon,1). Reducing exponents preserves bounds for t<1.
Equality of the actual local passage functions on open input intervals identifies
their derivatives too, so these are the estimates for the chosen R itself. The
scalar error is C1 at positive input by solving the expansion for it and using the
nonzero positive power factor. Keep kappa defined continuously on the open parameter
domain; uniform bounds are asserted only on P.

5. The retained larger closed-section patch is avoided by every middle neighborhood
and intermediate seam. On the departure and arrival pieces the regular flow clock
is positive after departure and negative before arrival. These properties exclude
all intermediate intersections with the entire retained initial section. They apply
to arbitrary contained transitions, not only to the selected R.path. Local crossing
uniqueness from step 3 identifies each such transition with the corresponding map
and flight of R. G11C_PassageChainFirstHit glues a finite admissible chain of the same
field, with positive total duration, into a first return. Its scalar map is oneTurn R
and its time is precisely the prefix-evaluated sum of flights. The number of corners
is 4*s^2+2>0; the final output need not be in the input strip.

6. For each chain, openness and continuity of the finitely many prefix maps give an
open neighborhood of its initial coordinate with the same admissible itinerary.
Smooth dependence along its finite glued trajectory supplies smooth nearby physical
paths; uniqueness identifies them with the finite concatenations, including at seams.
The sum of the smooth prefix-evaluated flight functions is smooth and hence C1 there.
This yields the displayed LocalReturn and both identities throughout its domain.
Any further restriction shrinks only parameters and local input domains, retaining
the physical section used for avoidance and preserving its original coordinate
functions. All asserted restriction identities survive by transitivity.

Edge checks: local outputs and gaps may be negative; not every positive local input
must complete a circuit. Ratios below one and resonance are allowed. The last exponent
varies with tau. The physical initial section includes negative coordinates. Section
choices supplied before T stay fixed as functions; only their radii may decrease.
-/
theorem compatiblePassageRefinement {s : ℕ} (d : HostSourceFamily.Data s)
    (T : ℝ) (hT : 0 < T) (D₀ : HostSectionGaps.Data d T)
    (hhits : ∀ k : Edge s,
      ContDiffOn ℝ ∞ (D₀.localData k).stableCoordinate D₀.parameters ∧
      ContDiffOn ℝ ∞ (D₀.localData k).unstableCoordinate D₀.parameters)
    (hinward : ∃ a : ℝ, 0 < a ∧ ∀ k : Edge s, ∀ x ∈ Ioo 0 a,
      finTwoArrowEquiv ℝ ((D₀.localData k).crossSection.parametrization x) ∈
        ChebyshevData.domain s) :
    ∃ (D : HostSectionGaps.Data d T) (N : Neighborhoods D) (R : TransitionMaps D N)
      (r ε tStar C η : ℝ) (κ : Edge s → Parameters s → ℝ)
      (error : Edge s → Parameters s → ℝ → ℝ),
      let P := Metric.closedBall (0 : Parameters s) r
      D.parameters ⊆ D₀.parameters ∧
      (∀ k, (D.localData k).crossSection.radius ≤ (D₀.localData k).crossSection.radius ∧
        (D.localData k).crossSection.parametrization =
          (D₀.localData k).crossSection.parametrization ∧
        (D.localData k).crossSection.coordinate = (D₀.localData k).crossSection.coordinate ∧
        ∀ p ∈ D.parameters,
          (D.localData k).stableCoordinate p = (D₀.localData k).stableCoordinate p ∧
          (D.localData k).unstableCoordinate p = (D₀.localData k).unstableCoordinate p) ∧
      0 < r ∧ P ⊆ D.parameters ∧ IsCompact P ∧
      (∀ p ∈ D.parameters, |p.2| < ratioRadius d) ∧
        0 < ε ∧ 0 < tStar ∧ tStar < ε ∧ tStar < 1 ∧
        0 < C ∧ 0 < η ∧ η < 1 ∧
        (∀ p ∈ P, ∀ k, η < perturbedRatio d p.2 k) ∧
        (∀ k, R.domain k = D.parameters ×ˢ Ioo (0 : ℝ) ε) ∧
        (∀ k, ContDiffOn ℝ ∞ (fun z : Parameters s × ℝ ↦ R.passage k z.1 z.2)
            (R.domain k) ∧
          ContDiffOn ℝ ∞ (fun z : Parameters s × ℝ ↦ R.flight k z.1 z.2) (R.domain k)) ∧
        (∀ k, ContinuousOn (κ k) D.parameters ∧ ∀ p ∈ D.parameters, 0 < κ k p) ∧
        (∀ k, ∀ p ∈ P, ContDiffOn ℝ 1 (error k p) (Ioo 0 tStar) ∧
          ∀ t ∈ Ioo 0 tStar,
            R.passage k p t = gap D p k +
              κ k p * t ^ perturbedRatio d p.2 k * (1 + error k p t) ∧
            |error k p t| + t * |deriv (error k p) t| ≤ C * t ^ η) ∧
        (∀ p ∈ D.parameters, ∀ (coordinate : ℕ → ℝ) (flight : Edge s → ℝ)
          (path : Edge s → ℝ → Plane),
          IsTransitionChain D N p coordinate flight path →
          (∀ k : Edge s, coordinate k.val ∈ Ioo 0 ε) →
          ∃ L : LocalReturn D p (last s) (coordinate 0),
            (∀ y ∈ L.domain, L.map y = oneTurn R p y ∧
              L.flight y = chainDuration (fun k ↦ R.flight k p (prefixValue R p y k.val))) ∧
            ContDiffOn ℝ 1 L.flight L.domain) := by
  obtain ⟨D, N, R, r, ε, tStar, C, η, κ, error, h⟩ :=
    compatiblePassagePointwise d T hT D₀ hhits hinward
  dsimp only at h
  rcases h with ⟨hsub, hsections, hr, hP, hcompact, hratio, hε, ht, htε, htone,
    hC, hη, hηone, hηratio, hdom, hsmooth, hκ, hexpansion, hunique, hreturn⟩
  refine ⟨D, N, R, r, ε, tStar, C, η, κ, error, hsub, hsections, hr, hP, hcompact,
    hratio, hε, ht, htε, htone, hC, hη, hηone, hηratio, hdom, hsmooth, hκ,
    hexpansion, ?_⟩
  intro p hp coordinate flight path hchain hstrip
  exact localReturnOfPointwise R hsmooth p (hreturn p) (coordinate 0)
    (transitionChain_admissible R ε hdom hunique p hp coordinate flight path hchain hstrip)

end Hilbert16.HostCyclicPassage
