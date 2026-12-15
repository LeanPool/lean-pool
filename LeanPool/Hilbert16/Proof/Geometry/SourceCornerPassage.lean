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
public import LeanPool.Hilbert16.Proof.Geometry.SourceEdgeSaddleData
public import LeanPool.Hilbert16.Proof.Geometry.SaddleHalfOrbitComparison
public import LeanPool.Hilbert16.Paper.ForwardDulac
public import LeanPool.Hilbert16.Proof.Analysis.LocalPassage
public import LeanPool.Hilbert16.Paper.RegularSectionTransport
public import LeanPool.Hilbert16.Proof.Geometry.SourceCornerTransportData
public import LeanPool.Hilbert16.Proof.Analysis.WeightedErrorRegularity

/-!
# One source corner on the supplied physical sections

Source: `literature/source/Hilbert16_PowerLowerBound_Proof.tex`, §2.4, lines 253–274;
`coord/PROOF_ROUTE.md`, Section 2, items 4–5. DAG: `G11_SourceCornerPassage`.
The parameter neighborhood and constants may depend on the single corner `k`.
Finite simultaneous assembly is a separate, proved step.
-/

@[expose] public section

noncomputable section
namespace Hilbert16
open Set HostSourceFamily HostSectionGaps HostCyclicPassage
open scoped ContDiff

/-- Construct the actual incoming/forward-saddle/outgoing passage through one corner.
Only corner `k` has a nonempty domain requirement; the other transition domains can be
empty. All physical sections and hit functions are those supplied by `D₀`.

Source: §2.4, lines 253–274, corrected forward direction; PROOF_ROUTE Section 2 items 4–5.
This is the single-corner part of the source's omitted passage construction.

Proof to be formalized:
1. Fix `k` and T. Use sourceEdgeSaddleData, hostSaddleConnections and the source vertex
jet to obtain smooth hyperbolic eigenpairs at vertex k, with stable/unstable ratio
perturbedRatio d p.2 k. Transport Plane and Parameters s through finite-coordinate
continuous linear equivalences and apply forward_dulac. Orient the chart axes along
D₀'s incoming ray on previous k and outgoing ray on k, toward the source interior.
2. Use saddleHalfOrbitComparison to identify the supplied half-branches with these
chart axes. At parameter zero the reference source edges give finite regular arcs
from the incoming physical section to a small saddle cut and from the outgoing saddle
cut to the outgoing physical section. Apply localPassage to these arcs. The incoming
coordinate change h sends the supplied stable hit to zero; the outgoing change j sends
zero to the supplied unstable hit. Thus h(p,0)=0 and j(p,0)=gap D₀ p k in the supplied
stable-centered coordinates. This uses actual branch identity, not a freely chosen offset.
3. The inward-section premise fixes the signs at parameter zero: positive inputs
lie in the traversable interior saddle sector, and the positive outgoing side lies
in the source interior too. Regular passage derivatives are nonzero and hence both
scalar slopes are positive. Shrink an open parameter neighborhood W of zero so these
slopes stay positive, all charts are defined, and both moving hits stay strictly inside
the fixed section radii. The cuts and sections of D₀ need not be moved.
4. Concatenate the incoming, saddle and outgoing original-field paths with their
positive flight times. At the seams, the common endpoint and the same smooth ODE give
matching derivatives and ODE uniqueness. Thus the concatenation is an integral curve
on the entire closed flight interval. Take open neighborhoods of the three reference
pieces, enlarging the corner neighborhood to contain the supplied fixed cuts; the
open positive saddle sector excludes the vertex. Smooth ODE dependence and transverse
hitting give smooth passage and flight on an open positive-input domain. At the other
corners choose all three neighborhoods to be univ, sector the complement of the vertex,
and the transition domain empty; their reference and openness obligations are immediate.
5. Choose a positive closed parameter ball inside W and a slightly larger compact
strip of regular chart inputs. Smoothness bounds second scalar derivatives there and
positive slopes have positive minima. Apply regular_section_transport's analytic
clause to j(p,D_corner(p,h(p,t))). Its exact coefficient is b(p) C_corner(p) a(p)^nu(p),
positive and continuous on W after shrinking W if needed. The offset is the exact gap.
Choose eta smaller than one and the positive minimum of the forward ratio on this
compact ball, and shrink the positive input radius below one. The weighted remainder
bound is uniform on this ball. All constants here concern only the fixed corner k.
6. Define the error for positive t as (passage-gap)/(kappa*t^nu)-1. The nonzero power
and positive coefficient make this C1 in t; the transported expansion identifies it
with the estimated error. Transport the original paths back to Plane. The neighborhood
restriction preserves every section, radius, cut and branch coordinate by definition.
No first return, global completeness or bound on the flight as t tends to zero is used.
-/
theorem sourceCornerPassage {s : ℕ} (d : HostSourceFamily.Data s)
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
        (r tStar C η : ℝ) (κ : Parameters s → ℝ) (error : Parameters s → ℝ → ℝ),
        let P := Metric.closedBall (0 : Parameters s) r
        0 < r ∧ P ⊆ W ∧ IsCompact P ∧
        0 < tStar ∧ tStar < 1 ∧ 0 < C ∧ 0 < η ∧ η < 1 ∧
        (∀ p ∈ P, η < perturbedRatio d p.2 k) ∧
        P ×ˢ Ioo (0 : ℝ) tStar ⊆ R.domain k ∧
        (ContDiffOn ℝ ∞ (fun z : Parameters s × ℝ ↦ R.passage k z.1 z.2) (R.domain k) ∧
          ContDiffOn ℝ ∞ (fun z : Parameters s × ℝ ↦ R.flight k z.1 z.2) (R.domain k)) ∧
        (ContinuousOn κ W ∧ ∀ p ∈ W, 0 < κ p) ∧
        (∀ p ∈ P, ContDiffOn ℝ 1 (error p) (Ioo 0 tStar) ∧
          ∀ t ∈ Ioo 0 tStar,
            R.passage k p t = gap D p k +
              κ p * t ^ perturbedRatio d p.2 k * (1 + error p t) ∧
            |error p t| + t * |deriv (error p) t| ≤ C * t ^ η) := by
  obtain ⟨W, hW, hzero, hsub, N, R, r, u, m, E, A, κ,
    hr, hP, hcompact, hu, hdomain, hsmoothR, hκ, hparameters,
    hnu, hoffset, hcoeff, hmap⟩ :=
    sourceCornerTransportData d T hT D₀ hglobal hstrip hsmooth hinward k
  obtain ⟨B⟩ := RegularSectionTransport.regular_section_transport.2 m A
  let tStar : ℝ := min (min u B.t₁) (1 / 2)
  have htpos : 0 < tStar := lt_min (lt_min hu B.t₁_pos) (by norm_num)
  have htu : tStar ≤ u := (min_le_left _ _).trans (min_le_left _ _)
  have htB : tStar ≤ B.t₁ := (min_le_left _ _).trans (min_le_right _ _)
  have htone : tStar < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have hA (p : Parameters s) (hp : p ∈ Metric.closedBall (0 : Parameters s) r) :
      E p ∈ A.parameters := by
    rw [hparameters]
    exact mem_image_of_mem E hp
  have hdom : Metric.closedBall (0 : Parameters s) r ×ˢ Ioo (0 : ℝ) tStar ⊆
      R.domain k := by
    intro z hz
    exact hdomain ⟨hz.1, hz.2.1, hz.2.2.trans_le htu⟩
  have hexp (p : Parameters s) (hp : p ∈ Metric.closedBall (0 : Parameters s) r)
      (t : ℝ) (ht : t ∈ Ioo 0 tStar) :
      R.passage k p t = gap (D₀.restrictParameters W hW hzero hsub) p k +
        κ p * t ^ perturbedRatio d p.2 k * (1 + B.error (E p) t) := by
    have h := B.expansion (E p) (hA p hp) t ⟨ht.1, ht.2.trans_le htB⟩
    rw [hmap p hp t ⟨ht.1, ht.2.trans_le htu⟩,
      hoffset p hp, hcoeff p hp, hnu p hp] at h
    exact h
  refine ⟨W, hW, hzero, hsub, N, R, r, tStar, B.K₁, A.eta, κ,
    (fun p ↦ B.error (E p)), hr, hP, hcompact, htpos, htone, B.K₁_pos,
    A.eta_pos, A.eta_lt_one, ?_, hdom, hsmoothR, hκ, ?_⟩
  · intro p hp
    rw [← hnu p hp]
    exact A.eta_lt_nu.trans_le (A.nu_bounds (E p) (hA p hp)).1
  · intro p hp
    refine ⟨?_, fun t ht ↦ ⟨hexp p hp t ht,
      B.error_bound (E p) (hA p hp) t ⟨ht.1, ht.2.trans_le htB⟩⟩⟩
    have hslice : ContDiffOn ℝ 1 (R.passage k p) (Ioo 0 tStar) :=
      (hsmoothR.1.of_le (by simp)).comp
        (contDiffOn_const.prodMk contDiffOn_id) (fun t ht ↦ hdom ⟨hp, ht⟩)
    exact weightedError_contDiffOn hslice (ne_of_gt (hκ.2 p (hP hp))) (hexp p hp)

end Hilbert16
