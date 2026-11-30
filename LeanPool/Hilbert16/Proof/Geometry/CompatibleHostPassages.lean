/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import LeanPool.Hilbert16.Proof.Geometry.SectionGapRestriction
public import LeanPool.Hilbert16.Proof.Geometry.CompatiblePassageRefinement
public import Mathlib.Data.Finset.Lattice.Fold
public import LeanPool.Hilbert16.Proof.Geometry.HostSourceFamily
public import LeanPool.Hilbert16.Proof.Geometry.HostSectionGaps
public import LeanPool.Hilbert16.Proof.Geometry.HostCyclicPassage
public import LeanPool.Hilbert16.Proof.Geometry.SectionGapRegularity
public import LeanPool.Hilbert16.Proof.Geometry.FirstReturnTube
public import LeanPool.Hilbert16.Paper.ParameterSaddleCharts
public import LeanPool.Hilbert16.Proof.Analysis.LocalPassage
public import LeanPool.Hilbert16.Paper.ForwardDulac
public import LeanPool.Hilbert16.Paper.RegularSectionTransport

/-!
# One source transition system for Dulac estimates and first returns

Source: `literature/source/Hilbert16_PowerLowerBound_Proof.tex`, §2.4, proof of
`thm:host`, lines 269–280; `coord/PROOF_ROUTE.md`, Section 2, items 4–5.
DAG node: `G11_CompatibleHostPassages`.

The source uses the same corner/edge passages in the asymptotic expansion and in the
physical first return. This theorem constructs simultaneous witnesses for those claims.
Equality of section gaps alone does not identify independently chosen passage maps or
flight times. The local crossing uniqueness needed to identify them is part of the
proof obligation, including for local inputs that cannot complete an entire circuit.

All data types, gaps, cyclic compositions and first-return predicates are the existing
source definitions. The only input is the existing source family. In particular no
first-hit, smooth-gap, compatible-passage or Dulac assumption is imposed on it.
-/

@[expose] public section

noncomputable section

namespace Hilbert16

open Set HostSourceFamily HostSectionGaps HostCyclicPassage
open Hilbert16Target (Plane)
open scoped ContDiff

/-- The same actual source passages have uniform forward Dulac expansions and give
genuine first returns on every admissible cyclic chain.

Source: §2.4, lines 269–280, of `literature/source/Hilbert16_PowerLowerBound_Proof.tex`;
`coord/PROOF_ROUTE.md`, Section 2, items 4–5; DAG `G11_CompatibleHostPassages`.

Sections are chosen before `T`, as required by the full-rank splitting theorem. Their
radii may subsequently shrink while their parametrizations and coordinates stay fixed.
The parameter set is open around zero. The closed ball `P` lies inside it and supplies
the compact parameter set for a common remainder estimate. The corrected forward
exponent is `perturbedRatio d p.2 k`, including the varying final ratio.

The entire positive strip `D.parameters × (0,ε)` is the domain of each actual local
passage. Its output may be negative. The smaller strip `(0,tStar)` supports the uniform
estimate; no fractional power or flight time is extended smoothly to input zero.
The last clause is exactly the local-return premise of `rescaledFirstReturnWitnesses`.
Its `LocalReturn` witnesses avoid the entire physical section, and its flight equals
the sum of flights of this same `R` on an open initial-coordinate neighborhood.
It does not assert that every positive local input completes a circuit.

Proof (to be formalized in stage 3):

1. Apply `sectionGapRegularity` to choose inward signed sections independently of `T`.
   For each fixed `T>0` retain its source gap datum `D₀`, smooth stable and unstable
   coordinates, and the identically zero gap on the permitted `(0,τ)` slice. Finitely
   many positive section radii give one inward interval. The sections come from the
   source contour; multiplying the nominal field by its positive time factor changes
   neither their transverse direction nor the reference connections.

2. Apply `firstReturnTube` to `D₀` with those smooth coordinates and the inward interval.
   In its neighborhood construction choose separated corner sectors and regular tubes,
   shorten the sections and retain the resulting `D`, `N`, `R` and common positive strip.
   Its restriction identities preserve the section functions and both branch coordinates
   on the new open parameter set. Their difference therefore preserves the smooth gap,
   its zero slice and its derivative at the origin. Composing section restrictions
   preserves the original choices made before `T`. The physical section radius fixed
   at this step is the one used in the eventual first-return avoidance assertion.

3. Inside those same tubes choose smaller regular entrance and exit cuts and positive
   saddle quadrants. `parameter_saddle_charts` straightens the labeled stable and unstable
   branches of the same source field. `localPassage` and smooth local ODE dependence
   give the regular crossing maps. Center the incoming map at the stable hit and the
   outgoing map at the stable hit on the next edge. The incoming value at zero is zero;
   the outgoing value at zero is the unstable-minus-stable coordinate, precisely `gap D`.
   Their zero slopes are positive by the inward orientation. Shrink the open parameter
   neighborhood to keep those slopes positive and `|τ|<ratioRadius d`.

4. Compose the actual incoming regular trajectory, corrected forward saddle trajectory
   and outgoing regular trajectory within the selected neighborhoods. They solve the
   same polynomial ODE as `R`. Local ODE uniqueness identifies their paths from a common
   input. The strictly increasing regular flow coordinates and monotone saddle
   coordinates select the same local exit and hence the same flight time and scalar
   output. This identification is required for every sufficiently small positive local
   input, even if no full circuit exists. The all-corner chain clause of `firstReturnTube`
   alone does not imply it. Retain the local crossing construction from that theorem's
   proof, or carry out the shared construction here, to prove this local uniqueness.
   No equality of passages is inferred merely from equality of gap coordinates.

5. Apply `forward_dulac` in the authorized stable-to-unstable direction and
   `regular_section_transport` to the composition just identified with `R`. The leading
   coefficient is the outgoing zero slope times the corner coefficient times the
   incoming zero slope raised to the perturbed ratio. It is positive and continuous.
   The translation is exactly `gap D`. Choose a positive closed parameter ball within
   all construction domains. On this compact set the ratios and zero slopes have
   positive lower bounds and the needed regular derivatives have uniform bounds.
   Finite minima of input radii and remainder exponents and a finite maximum of error
   constants give common `tStar`, `C` and `η`. Reduce `tStar` below both `ε` and one,
   and `η` below one and all ratios on the ball. For `t<1`, reducing an error exponent
   preserves its upper bound. Equality on an open positive-input neighborhood transfers
   the scalar derivatives as well as the values of the expansion to the selected `R`.

6. Restrict the parameter set and positive strip as needed while retaining the physical
   section radius from step 2. Restrict `D` and `N` along the parameter inclusion and
   restrict the domains of `R`; their functions and local trajectory witnesses agree
   with the original ones where used. Every chain in these smaller domains is still a
   chain in the original tube. Its local first-return neighborhood can be intersected
   with the finitely many inverse images of the smaller open input strip under the
   continuous prefix maps. This is still an open neighborhood of the initial coordinate.
   On it the return map equals `oneTurn R p`, the flight is the prefix-evaluated sum,
   and that flight is smooth, hence C¹. Full-section avoidance survives because only
   parameter and input domains were restricted. Smoothness of the gap on its open
   neighborhood gives `HasFDerivAt` with the existing `qDerivative D`. Assemble all
   these witnesses, using the same `R` in both the expansion and the return clause.
-/
theorem compatibleHostPassages {s : ℕ} (d : HostSourceFamily.Data s) :
    ∃ sections : Edge s → SeparatrixGap.SignedSection,
      (∀ k, ∀ t ∈ Ioo (0 : ℝ) (sections k).radius,
        finTwoArrowEquiv ℝ ((sections k).parametrization t) ∈ ChebyshevData.domain s) ∧
      ∀ T : ℝ, 0 < T →
      ∃ (D : HostSectionGaps.Data d T) (N : Neighborhoods D) (R : TransitionMaps D N)
        (r ε tStar C η : ℝ) (κ : Edge s → Parameters s → ℝ)
        (error : Edge s → Parameters s → ℝ → ℝ),
        let P := Metric.closedBall (0 : Parameters s) r
        (∀ k, (D.localData k).crossSection.radius ≤ (sections k).radius ∧
          (D.localData k).crossSection.parametrization = (sections k).parametrization ∧
          (D.localData k).crossSection.coordinate = (sections k).coordinate) ∧
        IsOpen D.parameters ∧ (0 : Parameters s) ∈ D.parameters ∧
        0 < r ∧ P ⊆ D.parameters ∧ IsCompact P ∧
        (∀ p ∈ D.parameters, |p.2| < ratioRadius d) ∧
        ContDiffOn ℝ ∞ (gap D) D.parameters ∧
        (∀ τ : ℝ, (0, τ) ∈ D.parameters → gap D (0, τ) = 0) ∧
        HasFDerivAt (fun q : Edge s → ℝ ↦ gap D (q, 0)) (qDerivative D) 0 ∧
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
  classical
  obtain ⟨sections, hinward, hdata⟩ := sectionGapRegularity d
  have hnonempty : (Finset.univ : Finset (Edge s)).Nonempty :=
    ⟨last s, Finset.mem_univ _⟩
  let a := Finset.univ.inf' hnonempty (fun k : Edge s ↦ (sections k).radius)
  have ha : 0 < a := by
    simp only [a, Finset.lt_inf'_iff]
    intro k _
    exact (sections k).radius_pos
  have ha_le (k : Edge s) : a ≤ (sections k).radius :=
    Finset.inf'_le _ (Finset.mem_univ k)
  refine ⟨sections, hinward, ?_⟩
  intro T hT
  obtain ⟨D₀, N₀, R₀, r₀, t₀, C₀, η₀, κ₀, error₀, hsections,
    hopen₀, hzero₀, hr₀, hball₀, hcompact₀, hratio₀, hhits, hgap, hzero, hderiv,
    hother⟩ := hdata T hT
  have hinward₀ : ∃ a : ℝ, 0 < a ∧ ∀ k : Edge s, ∀ x ∈ Ioo 0 a,
      finTwoArrowEquiv ℝ ((D₀.localData k).crossSection.parametrization x) ∈
        ChebyshevData.domain s := by
    refine ⟨a, ha, ?_⟩
    intro k x hx
    rw [(hsections k).2.1]
    exact hinward k x ⟨hx.1, hx.2.trans_le (ha_le k)⟩
  obtain ⟨D, N, R, r, ε, tStar, C, η, κ, error, hsub, hrestrict,
    hr, hball, hcompact, hratio, hpassages⟩ :=
    compatiblePassageRefinement d T hT D₀
      (fun k ↦ ⟨(hhits k).2.1, (hhits k).1⟩) hinward₀
  obtain ⟨heq, hgap', hzero', hderiv', hqeq⟩ :=
    gap_regular_of_restriction D₀ D hsub (fun k ↦ (hrestrict k).2.2.2)
      hgap (fun τ hτ ↦ (hzero τ hτ).2) hderiv
  refine ⟨D, N, R, r, ε, tStar, C, η, κ, error, ?_,
    (D.localData (last s)).parameters_open, (D.localData (last s)).zero_mem,
    hr, hball, hcompact, hratio, hgap', hzero', hderiv', hpassages⟩
  intro k
  exact ⟨(hrestrict k).1.trans (hsections k).1,
    (hrestrict k).2.1.trans (hsections k).2.1,
    (hrestrict k).2.2.1.trans (hsections k).2.2⟩

end Hilbert16
