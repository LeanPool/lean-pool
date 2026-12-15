/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import LeanPool.Hilbert16.Proof.Geometry.HostSourceFamily
public import LeanPool.Hilbert16.Proof.Geometry.HostSectionGaps
public import LeanPool.Hilbert16.Proof.Geometry.HostCyclicPassage
public import LeanPool.Hilbert16.Proof.Geometry.ChebyshevGeometry
public import LeanPool.Hilbert16.Proof.Geometry.InvariantSaddles
public import LeanPool.Hilbert16.Proof.Geometry.Perturbations
public import LeanPool.Hilbert16.Paper.ParameterSaddleCharts
public import LeanPool.Hilbert16.Paper.ForwardDulac
public import LeanPool.Hilbert16.Paper.RegularSectionTransport
public import LeanPool.Hilbert16.Proof.Geometry.InwardSourceSections
public import LeanPool.Hilbert16.Proof.Geometry.SmoothSourceSectionHits
public import LeanPool.Hilbert16.Proof.Geometry.SourceLocalPassageAssembly
public import LeanPool.Hilbert16.Proof.Analysis.GapCoordinateDerivative

/-!
# Compatible section gaps and uniform forward host passages

Source: `literature/source/Hilbert16_PowerLowerBound_Proof.tex`, §§2.3–2.4,
lines 239–280; `coord/PROOF_ROUTE.md`, Section 2, items 3–5.
DAG node: `G11_SectionGapRegularity`.

The sections, geometric gaps and actual transitions are the existing source objects.
The theorem constructs their witnesses; it does not assume smooth gaps or a return map.
Sections are chosen before the finite time-factor parameter `T`, permitting G08 to
choose its threshold on those same charts. Neighborhoods and all estimates may depend
on `T`. Shortening a section preserves its parametrization and inverse coordinate.

Corner `k` runs from edge `previous k` to edge `k`, so the circuit begins and ends
on `last s`. The final exponent is exactly `perturbedRatio d p.2 (last s)`.
Positive coordinates select the inward side of the nominal source boundary. Outputs
and gaps can be negative. The passage witnesses concern the original polynomial ODE;
the separate first-return theorem must still exclude earlier section intersections.
-/

@[expose] public section

noncomputable section

namespace Hilbert16

open Set HostSourceFamily HostSectionGaps HostCyclicPassage
open scoped ContDiff

/-- Jointly smooth source gaps and compatible forward transitions with one uniform
weighted C¹ expansion on a compact parameter neighborhood.

Source: §§2.3–2.4, lines 239–280, of
`literature/source/Hilbert16_PowerLowerBound_Proof.tex`; DAG `G11_SectionGapRegularity`.
Use the corrected stable-to-unstable direction specified in `coord/PROOF_ROUTE.md`.
The standing assumptions `s≥2`, exact source geometry and positive nominal ratios
are fields of `HostSourceFamily.Data`. The source algebraic and saddle conclusions
are proof inputs, not additional hypotheses on an arbitrary replacement field.

The same signed charts work for every finite positive `T`: at `q=0` its positive
time factor changes speed, not the reference edges or their transverse directions.
This quantifier order lets G08 fix these charts before choosing its large `T`.
For each such `T`, `D`, `N` and `R` are existentially constructed geometric witnesses.
All assertions about extensions outside their specified domains are deliberately absent.
Smoothness is joint in `(q,τ)`; the error estimate differentiates only positive `t`.
No extension of a fractional power through zero, or uniform flight-time bound, is claimed.

The derivative is the existing `qDerivative D`, and its entries are the existing
`jacobian D` used in G08. The final clause also permits any jointly C¹ regular change
`H` of the signed charts, including a parameter-dependent translation or regular
transport to another section. The same `H` is applied to both hits. Relabeling uses
`q_old(e)=q_new(π.symm e)`, so rows and columns carry the same permutation. Nonzero
row factors may be negative; invertibility is not assumed or proved here.

Proof (to be formalized in stage 3):

1. G01 gives the finitely many regular oriented edges of the exact source contour.
   At one interior point of each edge choose a short smooth transverse segment with
   positive coordinate pointing into `ChebyshevData.domain s`. A local defining
   function for the regular boundary gives its smooth inverse coordinate. Shorten
   once to make every positive coordinate lie inside. These choices use only the
   nominal geometry and ratios. G03 and G05 show that multiplying the unperturbed
   field by `1+TZ>0` for any fixed `T>0` preserves these transverse sections, all
   reference connections and the prescribed forward ratios. The perturbations have
   zero first jets at the fixed corners, so q does not alter their linearizations.

2. For this fixed `T`, apply G11D_SmoothSourceSectionHits on these charts, allowing
   smaller radii but retaining the same parametrizations and coordinates. The
   parameter saddle charts of G09A and transverse regular transport give jointly
   smooth stable and unstable hits on one open neighborhood of `(0,0)`. Their ODE
   witnesses, fixed endpoint rays, corridors and time windows furnish `D`. Uniqueness
   of the labeled local branches identifies the two hits with the fixed section
   origin for every `(0,τ)` in this neighborhood, because the whole connection
   persists there. This argument allows varying eigenvalues with τ. Subtraction and
   finite products make `gap D` smooth, hence jointly C¹ and differentiable in q.

3. Center the single chart of edge k at its stable hit, as in the existing
   `centeredParametrization` and `centeredCoordinate`. The unstable hit then has
   coordinate `gap D p k`. This one chart is simultaneously the output of corner k
   and input of the next corner. The two boundary indices of a complete circuit
   both equal `last s`, proving the two displayed seam identities literally.

4. G09A and corrected G09 supply a positive-sector forward corner passage with
   exponent `perturbedRatio d p.2 k`, positive continuous leading coefficient and
   a weighted remainder for each corner. G09E_LocalPassage supplies the incoming
   regular map h and outgoing regular map j on the chosen sections. Branch and
   crossing uniqueness give h(p,0)=0 and j(p,0)=gap D p k. At zero parameter the
   inward orientations make both scalar slopes positive; restrict the common open
   parameter neighborhood so they remain positive. Their smoothness bounds the
   first two scalar derivatives on compact strips and bounds their zero slopes
   away from zero. Retain `|τ|<ratioRadius d` throughout this neighborhood.

5. Compose the actual incoming, corner and outgoing orbit segments. Match their
   endpoints by the same section charts and use ODE uniqueness at the seams. Their
   positive finite travel times and paths give `R.realizes` on open domains; choose
   fixed open neighborhoods covering the reference trimmed arcs and the corner
   passages to obtain `N`. The sectors are the images of the open positive saddle
   quadrants and omit the fixed corners. Smooth local hitting times and smooth ODE
   dependence at each positive input give joint smoothness of R.passage and R.flight
   on these open domains. This construction needs no whole-circuit first-hit claim.

6. Apply G09E_RegularSectionTransport to j(p,D_corner(p,h(p,t))). Its translation
   is exactly `gap D p k`; its coefficient is b(p) C_corner(p) a(p)^ν(p), where
   a,b are the two positive zero slopes. Thus κ is positive and continuous on a
   common parameter neighborhood. Choose a positive closed parameter ball strictly
   inside all construction domains. Smooth regular coordinate changes and compact
   uniform corner estimates give a positive common input radius. Finite minima of
   radii and error exponents, and a finite maximum of constants, give t*,η,C for
   every corner on this ball. Take t*<1 and 0<η<min(1,ν_min). Reducing an exponent
   preserves the bound for t<1. The scalar errors are C¹ for t>0: alternatively
   solve for them from the smooth passage and its nonzero power factor.

7. The smooth gap gives `HasFDerivAt` with the total `qDerivative D`; G08 uses
   precisely its entries in the same source edge and perturbation indices. For
   the final coordinate comparison apply G11E_GapCoordinateDerivative: the two
   graph maps p↦(p,u_k(p)) and p↦(p,b_k(p)) coincide at `(0,0)`. Subtracting their
   chain-rule derivatives cancels the parameter derivative of H, leaving its
   scalar derivative times D(u_k-b_k). Restrict to `(q,0)` and compose with the
   linear permutation q↦q∘π.symm. It maps the l-th basis vector to the π(l)-th
   basis vector, proving the displayed entry formula and differentiability.
   Regular section changes from G09E identify any alternative local gap chart
   with such a common H. A mere change of center cancels even before differentiation.
-/
theorem sectionGapRegularity {s : ℕ} (d : HostSourceFamily.Data s) :
    ∃ sections : Edge s → SeparatrixGap.SignedSection,
      (∀ k, ∀ t ∈ Ioo (0 : ℝ) (sections k).radius,
        finTwoArrowEquiv ℝ ((sections k).parametrization t) ∈ ChebyshevData.domain s) ∧
      ∀ T : ℝ, 0 < T →
      ∃ (D : HostSectionGaps.Data d T) (N : HostCyclicPassage.Neighborhoods D)
        (R : HostCyclicPassage.TransitionMaps D N)
        (r tStar C η : ℝ) (κ : Edge s → Parameters s → ℝ)
        (error : Edge s → Parameters s → ℝ → ℝ),
        let P := Metric.closedBall (0 : Parameters s) r
        (∀ k, (D.localData k).crossSection.radius ≤ (sections k).radius ∧
          (D.localData k).crossSection.parametrization = (sections k).parametrization ∧
          (D.localData k).crossSection.coordinate = (sections k).coordinate) ∧
        IsOpen D.parameters ∧ (0 : Parameters s) ∈ D.parameters ∧
        0 < r ∧ P ⊆ D.parameters ∧ IsCompact P ∧
        (∀ p ∈ D.parameters, |p.2| < ratioRadius d) ∧
        (∀ k, ContDiffOn ℝ ∞ (D.localData k).unstableCoordinate D.parameters ∧
          ContDiffOn ℝ ∞ (D.localData k).stableCoordinate D.parameters ∧
          ContDiffOn ℝ ∞ (D.localData k).unstableIntersection D.parameters ∧
          ContDiffOn ℝ ∞ (D.localData k).stableIntersection D.parameters) ∧
        ContDiffOn ℝ ∞ (gap D) D.parameters ∧
        (∀ τ : ℝ, (0, τ) ∈ D.parameters →
          (∀ k, (D.localData k).unstableCoordinate (0, τ) = 0 ∧
            (D.localData k).stableCoordinate (0, τ) = 0) ∧ gap D (0, τ) = 0) ∧
        HasFDerivAt (fun q : Edge s → ℝ ↦ gap D (q, 0)) (qDerivative D) 0 ∧
        (∀ p ∈ D.parameters, ∀ k,
          centeredCoordinate D p k ((D.localData k).stableIntersection p) = 0 ∧
          centeredCoordinate D p k ((D.localData k).unstableIntersection p) = gap D p k) ∧
        (∀ p : Parameters s,
          centeredParametrization D p (sectionIndex s 0) =
            centeredParametrization D p (sectionIndex s (Fin.last (ChebyshevGeometry.size s))) ∧
          centeredCoordinate D p (sectionIndex s 0) =
            centeredCoordinate D p (sectionIndex s (Fin.last (ChebyshevGeometry.size s)))) ∧
        0 < tStar ∧ tStar < 1 ∧ 0 < C ∧ 0 < η ∧ η < 1 ∧
        (∀ p ∈ P, ∀ k, η < perturbedRatio d p.2 k) ∧
        (∀ k, P ×ˢ Ioo (0 : ℝ) tStar ⊆ R.domain k) ∧
        (∀ k, ContDiffOn ℝ ∞ (fun z : Parameters s × ℝ ↦ R.passage k z.1 z.2)
            (R.domain k) ∧
          ContDiffOn ℝ ∞ (fun z : Parameters s × ℝ ↦ R.flight k z.1 z.2) (R.domain k)) ∧
        (∀ k, ContinuousOn (κ k) D.parameters ∧ ∀ p ∈ D.parameters, 0 < κ k p) ∧
        (∀ k, ∀ p ∈ P, ContDiffOn ℝ 1 (error k p) (Ioo 0 tStar) ∧
          ∀ t ∈ Ioo 0 tStar,
            R.passage k p t = gap D p k +
              κ k p * t ^ perturbedRatio d p.2 k * (1 + error k p t) ∧
            |error k p t| + t * |deriv (error k p) t| ≤ C * t ^ η) ∧
        (∀ (π : Equiv.Perm (Edge s)) (H : Edge s → Parameters s × ℝ → ℝ),
          (∀ k, ContDiffAt ℝ 1 (H k) (0, 0)) →
          (∀ k, deriv (fun a : ℝ ↦ H k (0, a)) 0 ≠ 0) →
          let newGap := fun q : Edge s → ℝ ↦
            let p : Parameters s := (fun e ↦ q (π.symm e), 0)
            fun k ↦ H (π k) (p, (D.localData (π k)).unstableCoordinate p) -
              H (π k) (p, (D.localData (π k)).stableCoordinate p)
          DifferentiableAt ℝ newGap 0 ∧ ∀ k l : Edge s,
            fderiv ℝ newGap 0 (Pi.single l 1) k =
              deriv (fun a : ℝ ↦ H (π k) (0, a)) 0 * jacobian D (π k) (π l)) := by
  classical
  obtain ⟨sections, position, hposition, hcenter, hinward, htransverse⟩ :=
    inwardSourceSections d
  refine ⟨sections, hinward, ?_⟩
  intro T hT
  obtain ⟨D₀, hopen, hzero, hstrip, hposition_eq, hglobal, hsections, hsmooth,
    hgap, hzeroSlice, _⟩ :=
    smoothSourceSectionHits d T hT sections position hposition hcenter (htransverse T hT)
  have hinward₀ : ∀ k, ∀ t ∈ Ioo (0 : ℝ) (D₀.localData k).crossSection.radius,
      finTwoArrowEquiv ℝ ((D₀.localData k).crossSection.parametrization t) ∈
        ChebyshevData.domain s := by
    intro k t ht
    rw [(hsections k).2.1]
    exact hinward k t ⟨ht.1, ht.2.trans_le (hsections k).1⟩
  obtain ⟨W, hW, hWzero, hsub, N, R, r, tStar, C, η, κ, error,
    hr, hP, hcompact, htStar, htStar1, hC, hη, hη1, hratio, hdomain,
    hmaps, hκ, herror⟩ :=
    sourceLocalPassageAssembly d T hT D₀ hglobal hstrip
      (fun k ↦ ⟨(hsmooth k).1, (hsmooth k).2.1⟩) hinward₀
  let D := D₀.restrictParameters W hW hWzero hsub
  have hsmooth' : ∀ k,
      ContDiffOn ℝ ∞ (D.localData k).unstableCoordinate D.parameters ∧
      ContDiffOn ℝ ∞ (D.localData k).stableCoordinate D.parameters ∧
      ContDiffOn ℝ ∞ (D.localData k).unstableIntersection D.parameters ∧
      ContDiffOn ℝ ∞ (D.localData k).stableIntersection D.parameters := by
    intro k
    exact ⟨(hsmooth k).1.mono hsub, (hsmooth k).2.1.mono hsub,
      (hsmooth k).2.2.1.mono hsub, (hsmooth k).2.2.2.mono hsub⟩
  have hgap' : ContDiffOn ℝ ∞ (gap D) D.parameters := hgap.mono hsub
  refine ⟨D, N, R, r, tStar, C, η, κ, error, ?_, hW, hWzero,
    hr, hP, hcompact, ?_, hsmooth', hgap', ?_, ?_, ?_, ?_,
    htStar, htStar1, hC, hη, hη1, hratio, hdomain, hmaps, hκ, herror, ?_⟩
  · intro k
    exact ⟨(hsections k).1, (hsections k).2.1, (hsections k).2.2.2⟩
  · intro p hp
    exact hstrip p (hsub hp)
  · intro τ hp
    obtain ⟨hhits, hg⟩ := hzeroSlice τ (hsub hp)
    exact ⟨fun k ↦ ⟨(hhits k).1, (hhits k).2.1⟩, hg⟩
  · have hg₀ : DifferentiableAt ℝ (gap D) (0 : Parameters s) :=
      (hgap'.contDiffAt (hW.mem_nhds hWzero)).differentiableAt (by simp)
    exact (hg₀.comp (0 : Edge s → ℝ)
      (differentiableAt_id.prodMk (differentiableAt_const (0 : ℝ)))).hasFDerivAt
  · intro p hp k
    have hstable := (D.localData k).crossSection.left_inverse _
      ((D.localData k).stable_hit p hp).1
    have hunstable := (D.localData k).crossSection.left_inverse _
      ((D.localData k).unstable_hit p hp).1
    change (D.localData k).crossSection.coordinate
        ((D.localData k).crossSection.parametrization ((D.localData k).stableCoordinate p)) -
        (D.localData k).stableCoordinate p = 0 ∧
      (D.localData k).crossSection.coordinate
        ((D.localData k).crossSection.parametrization ((D.localData k).unstableCoordinate p)) -
        (D.localData k).stableCoordinate p =
        (D.localData k).unstableCoordinate p - (D.localData k).stableCoordinate p
    rw [hstable, hunstable]
    exact ⟨sub_self _, rfl⟩
  · intro p
    have hlast : sectionIndex s (Fin.last (ChebyshevGeometry.size s)) = sectionIndex s 0 := by
      apply Fin.ext
      simp [sectionIndex, last, ChebyshevGeometry.size]
    rw [hlast]
    exact ⟨rfl, rfl⟩
  · intro π H hH _
    have hu : ∀ k, ContDiffAt ℝ 1 (D.localData k).unstableCoordinate 0 :=
      fun k ↦ ((hsmooth' k).1.contDiffAt (hW.mem_nhds hWzero)).of_le (by simp)
    have hv : ∀ k, ContDiffAt ℝ 1 (D.localData k).stableCoordinate 0 :=
      fun k ↦ ((hsmooth' k).2.1.contDiffAt (hW.mem_nhds hWzero)).of_le (by simp)
    have h := gapCoordinateDerivative (0 : Parameters s)
      (fun k ↦ (D.localData k).unstableCoordinate)
      (fun k ↦ (D.localData k).stableCoordinate) (fun _ ↦ 0) H hu hv
      (fun k ↦ (D.localData k).unstable_zero) (fun k ↦ (D.localData k).stable_zero) hH
    obtain ⟨_, _, _, _, _, hrestrict⟩ := h
    have hr := hrestrict π (ContinuousLinearMap.inl ℝ (Edge s → ℝ) ℝ)
    have hJac (k l : Edge s) : jacobian D k l =
        (fderiv ℝ (fun q e ↦ (D.localData e).unstableCoordinate (q, 0) -
          (D.localData e).stableCoordinate (q, 0)) 0) (Pi.single l 1) k := rfl
    simp_rw [hJac]
    simpa only [ContinuousLinearMap.inl_apply, zero_add] using
      And.intro hr.2.1.differentiableAt hr.2.2

end Hilbert16
