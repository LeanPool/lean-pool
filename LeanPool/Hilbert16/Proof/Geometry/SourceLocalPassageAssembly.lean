/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import LeanPool.Hilbert16.Proof.Geometry.SourceCornerPassage
public import LeanPool.Hilbert16.Proof.Geometry.FiniteCornerPassageAssembly
public import LeanPool.Hilbert16.Proof.Geometry.HostCyclicPassage
public import LeanPool.Hilbert16.Proof.Geometry.HostSectionParameterRestriction
public import LeanPool.Hilbert16.Proof.Geometry.SourceEdgeSaddleData
public import LeanPool.Hilbert16.Proof.Geometry.SaddleHalfOrbitComparison
public import LeanPool.Hilbert16.Paper.ForwardDulac
public import LeanPool.Hilbert16.Proof.Analysis.LocalPassage
public import LeanPool.Hilbert16.Paper.RegularSectionTransport

/-!
# Actual local host passages on a restricted parameter neighborhood

Source: `literature/source/Hilbert16_PowerLowerBound_Proof.tex`, §2.4,
lines 253–280, with the corrected forward direction in `coord/PROOF_ROUTE.md`.
DAG node: `G11_SourceLocalPassageAssembly`.
-/

@[expose] public section

noncomputable section
namespace Hilbert16
open Set HostSourceFamily HostSectionGaps HostCyclicPassage
open scoped ContDiff

/-- Assemble incoming, saddle and outgoing passages on the supplied inward sections.
Only the parameter neighborhood is restricted: all section functions and branch hits
are literally those of D₀. No complete-circuit first-return assertion is made.

Source: §2.4, lines 253–280; G11_SectionGapRegularity proof steps 4–8.

Proof:
1. For the fixed T, G11D_SourceEdgeSaddleData and the source saddle construction
   identify the hyperbolic corner eigenvalues with positive forward ratio
   perturbedRatio d τ k. Identify Parameters s with Fin(S+1) → ℝ by the standard
   finite-coordinate continuous linear equivalence, and Plane with real pairs.
   Transport the source smoothness and eigenpairs through these equivalences.
   Apply corrected G09_ForwardDulac at each corner; its parameter saddle charts
   give smoothly varying axes and a positive-quadrant forward passage.
2. The fixed labeled half-branches in D₀ agree locally with the corresponding
   chart axes, by saddle-branch uniqueness. Use G09E_LocalPassage on the compact
   regular pieces between the supplied physical sections and the local saddle
   cuts. Both sections and cuts are transverse. The incoming zero is the stable
   hit of this corner and the outgoing zero is the unstable hit on the next cut.
   Thus the incoming scalar map h satisfies h(p,0)=0, and the outgoing map j in
   the stable-centered output chart satisfies j(p,0)=gap D₀ p k exactly.
3. At the reference parameter the positive sides of the supplied sections lie
   inside the source domain. Orient the two saddle axes toward this same sector.
   The regular flow preserves this side, and its scalar derivatives are nonzero,
   so the zero slopes of h and j are positive. Continuity retains positivity on
   one smaller open parameter neighborhood. Use finitely many corners to choose
   a common W containing zero inside D₀.parameters and all construction domains.
   Both hit coordinates vanish at zero. Their continuity permits another shrinking
   so the moving centers and gaps stay inside the fixed section radii, with a
   positive margin for all subsequent input and output coordinates.
4. Concatenate the incoming, corner and outgoing original-field trajectories.
   Their endpoints coincide by the section charts; uniqueness identifies them
   with one local solution across each seam. Their positive times add, supplying
   strict entry and exit times and IsIntegralCurveOn on the closed whole interval.
   Choose open neighborhoods of the fixed trimmed reference arcs and the corners,
   enlarging them if needed to contain D₀'s fixed cuts. The positive saddle-sector
   images are open and exclude the saddle. These choices give Neighborhoods and
   TransitionMaps for D₀.restrictParameters W. At every positive input the flight
   time is finite. Smooth ODE dependence and transverse hitting give joint smooth
   passage and flight functions on an open domain of positive inputs. No time
   bound as the input tends to zero is used.
5. Choose a closed parameter ball of positive radius inside W and the construction
   neighborhoods. On a slightly larger compact strip, the smooth regular changes
   have bounded second scalar derivatives and positive slopes bounded away from
   zero. The forward ratios have a common positive minimum. Apply the analytic
   clause of G09E_RegularSectionTransport to j(p,D_corner(p,h(p,t))). It gives
   the offset gap D₀ p k and coefficient b(p) C_corner(p) a(p)^nu(p), positive
   continuous on W, with the weighted first-derivative error bound.
6. Take the finite minimum of admissible input radii and error exponents and a
   positive common upper bound for constants, reducing tStar below one and eta
   below one and the common ratio minimum. Reducing an exponent preserves the
   estimate on (0,1). This gives the displayed common strip inside every domain.
   The error on positive t can be defined by dividing the smooth passage minus
   gap by its nonzero coefficient and power factor, then subtracting one. For
   each parameter this is C¹, and the transport identity identifies it with the
   estimated error. All domains and actual paths refer to the original field;
   transport back through the coordinate equivalences completes the construction.
-/
theorem sourceLocalPassageAssembly {s : ℕ} (d : HostSourceFamily.Data s)
    (T : ℝ) (hT : 0 < T) (D₀ : HostSectionGaps.Data d T)
    (hglobal : ∀ k, (D₀.localData k).domain = univ)
    (hstrip : ∀ p ∈ D₀.parameters, |p.2| < ratioRadius d)
    (hsmooth : ∀ k, ContDiffOn ℝ ∞ (D₀.localData k).unstableCoordinate D₀.parameters ∧
      ContDiffOn ℝ ∞ (D₀.localData k).stableCoordinate D₀.parameters)
    (hinward : ∀ k, ∀ t ∈ Ioo (0 : ℝ) (D₀.localData k).crossSection.radius,
      finTwoArrowEquiv ℝ ((D₀.localData k).crossSection.parametrization t) ∈
        ChebyshevData.domain s) :
    ∃ (W : Set (Parameters s)) (hW : IsOpen W) (hzero : (0 : Parameters s) ∈ W)
      (hsub : W ⊆ D₀.parameters),
      let D := D₀.restrictParameters W hW hzero hsub
      ∃ (N : HostCyclicPassage.Neighborhoods D) (R : HostCyclicPassage.TransitionMaps D N)
        (r tStar C η : ℝ) (κ : Edge s → Parameters s → ℝ)
        (error : Edge s → Parameters s → ℝ → ℝ),
        let P := Metric.closedBall (0 : Parameters s) r
        0 < r ∧ P ⊆ W ∧ IsCompact P ∧
        0 < tStar ∧ tStar < 1 ∧ 0 < C ∧ 0 < η ∧ η < 1 ∧
        (∀ p ∈ P, ∀ k, η < perturbedRatio d p.2 k) ∧
        (∀ k, P ×ˢ Ioo (0 : ℝ) tStar ⊆ R.domain k) ∧
        (∀ k, ContDiffOn ℝ ∞ (fun z : Parameters s × ℝ ↦ R.passage k z.1 z.2)
            (R.domain k) ∧
          ContDiffOn ℝ ∞ (fun z : Parameters s × ℝ ↦ R.flight k z.1 z.2) (R.domain k)) ∧
        (∀ k, ContinuousOn (κ k) W ∧ ∀ p ∈ W, 0 < κ k p) ∧
        (∀ k, ∀ p ∈ P, ContDiffOn ℝ 1 (error k p) (Ioo 0 tStar) ∧
          ∀ t ∈ Ioo 0 tStar,
            R.passage k p t = gap D p k +
              κ k p * t ^ perturbedRatio d p.2 k * (1 + error k p t) ∧
            |error k p t| + t * |deriv (error k p) t| ≤ C * t ^ η) := by
  exact finiteCornerPassageAssembly d T D₀
    (fun k ↦ sourceCornerPassage d T hT D₀ hglobal hstrip hsmooth hinward k)

end Hilbert16
