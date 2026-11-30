/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import LeanPool.Hilbert16.Proof.Geometry.HostSectionGaps
public import LeanPool.Hilbert16.Paper.ForwardDulac
public import LeanPool.Hilbert16.Proof.Geometry.SourceCornerLocalLegPieces
public import LeanPool.Hilbert16.Proof.Analysis.WeightedExpansionRestriction

/-!
# Separate source passages before choosing a common composed input interval

Source: manuscript §2.4, lines 253–274, corrected by PROOF_ROUTE Section 2 items 4–5.
The cut maps below are physical points, not alternative definitions of the source sections.
-/

@[expose] public section

noncomputable section
namespace Hilbert16
open Set HostSourceFamily HostSectionGaps ForwardDulac
open scoped ContDiff

/-- Construct the two regular passages and the forward corner passage on their own domains.

Source: manuscript §2.4, lines 253–274, with the corrected stable-to-unstable direction.
DAG: G11_SourceCornerLegPieces. This expands the omitted geometric construction.
The compact set P contains the parameter image of an open neighborhood W. The incoming
and outgoing regular times use their respective signed cut coordinates; the middle time
uses the positive incoming saddle coordinate. No composition domain is assumed.

Proof to be formalized:
1. Apply sourceEdgeSaddleData and hostSaddleConnections at fixed T. The q-independent
vertex jet gives smooth positive rates mu,lam with mu/lam=perturbedRatio d tau k.
Identify the parameter space with finite real coordinates and Plane with real pairs.
Apply parameter_saddle_charts near zero. Each axis tangent is a nonzero multiple of
its specified source eigenray. Reflect each axis by the sign of this multiple at zero,
and shrink the parameter neighborhood so both signs persist. This must be done before
integrating in the positive quadrant. The reflected factorization retains positive
speed bounds. Shrink the chart square so its nonzero axis cuts are closer to the vertex
than both supplied physical sections, uniformly on a smaller parameter neighborhood.

2. Take a compact parameter ball in that neighborhood and apply factorized_forward_dulac.
Its cut sizes u0,v0 define inputCut(p,t)=H(p,(u0,t)) and
outputCut(p,y)=H(p,(y,v0)), transported back to Plane. Its raw corner map has exponent
mu/lam and a zero-offset HasWeightedExpansion, with eta<1 and eta<nu_min for a common
positive lower ratio bound. Its closed positive-quadrant paths avoid the vertex,
including both cut endpoints, by chart injectivity. Retain their positive times b.
At each positive input, localPassage on the finite regular corner orbit makes b and
the corner output jointly smooth. Uniqueness in the factorized Dulac theorem identifies
these local selections on overlaps. This yields smoothness on the positive-input
strip, with no bound or extension of b at zero.

3. Source edge orbits at parameter zero join the incoming physical section to the
incoming cut, and the outgoing cut to the outgoing physical section, in positive
finite times. Apply localPassage on each compact regular arc, with the two cut maps
as the moving sections. Factorized speed bounds and the inverse chart give cut
transversality; LocalData.transverse gives physical transversality. Center physical
coordinates at the SUPPLIED smooth stable hits. SaddleHalfOrbitComparison, the
prescribed rays and the no-other-section-hit clauses in IsStableHit/IsUnstableHit
identify the axis hits with the supplied hits. Thus incoming(p,0)=0 and
outgoing(p,0)=unstableCoordinate(p)-stableCoordinate(p)=gap D0 p k exactly.
At zero, hinward places the positive physical coordinates on the interior side of
both boundary arcs. The regular passage derivatives are nonzero and therefore
positive in these oriented cut coordinates; continuity preserves positivity nearby.

4. Choose a smaller compact parameter ball inside all these construction domains,
and an open W containing zero whose image lies in this ball P. Compactness gives a
common signed radius for the two regular maps and times, with positive times and
physical endpoints still inside the original centered section intervals. Restrict
all previously constructed functions and estimates to P; the raw corner input radius
can be decreased while preserving its expansion and eta bounds. Both regular maps
form S. The three families of actual original-field solutions have precisely the
cut endpoint identities displayed below. Their scalar times are smooth on their
own domains. Extend all chosen scalar functions and cut parametrizations arbitrarily
outside these domains; no smoothness there is asserted. The restriction changes no
source field, physical section, branch center or labeled gap. A common input interval
for the COMPOSITION is deliberately left to scalar weighted transport in the parent.
-/
theorem sourceCornerLegPieces {s : ℕ} (d : HostSourceFamily.Data s)
    (T : ℝ) (hT : 0 < T) (D₀ : HostSectionGaps.Data d T)
    (hglobal : ∀ j, (D₀.localData j).domain = univ)
    (hstrip : ∀ p ∈ D₀.parameters, |p.2| < ratioRadius d)
    (hsmooth : ∀ j, ContDiffOn ℝ ∞ (D₀.localData j).unstableCoordinate D₀.parameters ∧
      ContDiffOn ℝ ∞ (D₀.localData j).stableCoordinate D₀.parameters)
    (hinward : ∀ j, ∀ t ∈ Ioo (0 : ℝ) (D₀.localData j).crossSection.radius,
      finTwoArrowEquiv ℝ ((D₀.localData j).crossSection.parametrization t) ∈
        ChebyshevData.domain s) (k : Edge s) :
    ∃ (W : Set (Parameters s)), IsOpen W ∧ (0 : Parameters s) ∈ W ∧ W ⊆ D₀.parameters ∧
      ∃ (m : ℕ) (E : Parameters s ≃L[ℝ] (Fin m → ℝ)) (P : Set (Fin m → ℝ))
        (nu C : (Fin m → ℝ) → ℝ) (corner : (Fin m → ℝ) → ℝ → ℝ)
        (t₀ nu_min eta K : ℝ) (S : RegularSectionChanges P)
        (a b c : (Fin m → ℝ) → ℝ → ℝ)
        (inputCut outputCut : (Fin m → ℝ) → ℝ → Hilbert16Target.Plane),
        IsCompact P ∧ E '' W ⊆ P ∧
        ContinuousOn nu P ∧ 0 < nu_min ∧ (∀ p ∈ P, nu_min ≤ nu p) ∧
        eta < 1 ∧ eta < nu_min ∧
        HasWeightedExpansion P nu (fun _ ↦ 0) C corner t₀ eta K ∧
        ContDiffOn ℝ ∞ (fun z : (Fin m → ℝ) × ℝ ↦ corner z.1 z.2) (P ×ˢ Ioo 0 t₀) ∧
        ContDiffOn ℝ ∞ (fun z : (Fin m → ℝ) × ℝ ↦ a z.1 z.2)
          (P ×ˢ Ioo (-S.radius) S.radius) ∧
        ContDiffOn ℝ ∞ (fun z : (Fin m → ℝ) × ℝ ↦ b z.1 z.2) (P ×ˢ Ioo 0 t₀) ∧
        ContDiffOn ℝ ∞ (fun z : (Fin m → ℝ) × ℝ ↦ c z.1 z.2)
          (P ×ˢ Ioo (-S.radius) S.radius) ∧
        (∀ p ∈ W, nu (E p) = perturbedRatio d p.2 k) ∧
        (∀ p ∈ W, S.outgoing (E p) 0 = gap D₀ p k) ∧
        (∀ p ∈ W, ∀ x ∈ Ioo (-S.radius) S.radius,
          x ∈ centeredInterval D₀ p (previous k) ∧ 0 < a (E p) x ∧
          ∃ α : ℝ → Hilbert16Target.Plane,
            IsIntegralCurveOn α (fun _ ↦ parameterField d T p) (Icc 0 (a (E p) x)) ∧
            α 0 = centeredParametrization D₀ p (previous k) x ∧
            α (a (E p) x) = inputCut (E p) (S.incoming (E p) x)) ∧
        (∀ p ∈ W, ∀ t ∈ Ioo 0 t₀,
          0 < b (E p) t ∧ ∃ β : ℝ → Hilbert16Target.Plane,
            IsIntegralCurveOn β (fun _ ↦ parameterField d T p) (Icc 0 (b (E p) t)) ∧
            β 0 = inputCut (E p) t ∧
            β (b (E p) t) = outputCut (E p) (corner (E p) t) ∧
            ∀ r ∈ Icc 0 (b (E p) t), β r ≠ vertexPoint d k) ∧
        (∀ p ∈ W, ∀ y ∈ Ioo (-S.radius) S.radius,
          S.outgoing (E p) y ∈ centeredInterval D₀ p k ∧ 0 < c (E p) y ∧
          ∃ γ : ℝ → Hilbert16Target.Plane,
            IsIntegralCurveOn γ (fun _ ↦ parameterField d T p) (Icc 0 (c (E p) y)) ∧
            γ 0 = outputCut (E p) y ∧
            γ (c (E p) y) = centeredParametrization D₀ p k (S.outgoing (E p) y)) := by
  obtain ⟨U, hU, h0U, hUD, m, E, nu, C, corner, t₀, nu_min, eta, K,
    A, B, incoming, outgoing, a, b, c, inputCut, outputCut,
    hA, h0A, hB, h0B, hnu, hmin, hbound, heta1, hetamin, H, hcorner,
    hin, hout, ha, hb, hc, hin0, hout0, hratio, hgap, hlegA, hlegB, hlegC⟩ :=
    sourceCornerLocalLegPieces d T hT D₀ hglobal hstrip hsmooth hinward k
  -- First choose one open rectangle inside both regular passage domains.
  obtain ⟨V, J, hV, h0V, hJ, h0J, hVJ⟩ :=
    mem_nhds_prod_iff'.mp ((hA.inter hB).mem_nhds ⟨h0A, h0B⟩)
  obtain ⟨ρ, hρ, hρJ⟩ := Metric.mem_nhds_iff.mp (hJ.mem_nhds h0J)
  have hIJ : Ioo (-ρ) ρ ⊆ J := by
    intro x hx
    apply hρJ
    simpa only [Metric.mem_ball, Real.dist_eq, sub_zero] using abs_lt.mpr hx
  have hEU : IsOpen (E '' U) := E.toHomeomorph.isOpenMap U hU
  have h0EU : (0 : Fin m → ℝ) ∈ E '' U := ⟨0, h0U, map_zero E⟩
  obtain ⟨ε, hε, hεsub⟩ := Metric.isOpen_iff.mp (hEU.inter hV) 0 ⟨h0EU, h0V⟩
  let r := ε / 2
  have hr : 0 < r := half_pos hε
  let P := Metric.closedBall (0 : Fin m → ℝ) r
  have hPsub : P ⊆ (E '' U) ∩ V :=
    (Metric.closedBall_subset_ball (half_lt_self hε)).trans hεsub
  have hPEU : P ⊆ E '' U := fun _ hp ↦ (hPsub hp).1
  let W := E ⁻¹' Metric.ball (0 : Fin m → ℝ) r
  have hW : IsOpen W := Metric.isOpen_ball.preimage E.continuous
  have h0W : (0 : Parameters s) ∈ W := by
    change E 0 ∈ Metric.ball 0 r
    simpa only [map_zero] using Metric.mem_ball_self hr
  have hWP (p : Parameters s) (hp : p ∈ W) : E p ∈ P :=
    Metric.ball_subset_closedBall hp
  have hWU : W ⊆ U := by
    intro p hp
    obtain ⟨q, hq, heq⟩ := hPEU (hWP p hp)
    exact E.injective heq ▸ hq
  have hstripAB : P ×ˢ Ioo (-ρ) ρ ⊆ A ∩ B := by
    intro z hz
    exact hVJ ⟨(hPsub hz.1).2, hIJ hz.2⟩
  have hstripA : P ×ˢ Ioo (-ρ) ρ ⊆ A := fun _ hz ↦ (hstripAB hz).1
  have hstripB : P ×ˢ Ioo (-ρ) ρ ⊆ B := fun _ hz ↦ (hstripAB hz).2
  have hzeroρ : (0 : ℝ) ∈ Ioo (-ρ) ρ := ⟨neg_neg_of_pos hρ, hρ⟩
  let S : RegularSectionChanges P := {
    radius := ρ
    radius_pos := hρ
    incoming := incoming
    outgoing := outgoing
    incoming_smooth := hin.mono hstripA
    outgoing_smooth := hout.mono hstripB
    incoming_zero := fun p hp ↦ (hin0 p (hPEU hp) (hstripA ⟨hp, hzeroρ⟩)).1
    incoming_deriv_pos := fun p hp ↦ (hin0 p (hPEU hp) (hstripA ⟨hp, hzeroρ⟩)).2
    outgoing_deriv_pos := fun p hp ↦ hout0 p (hPEU hp) (hstripB ⟨hp, hzeroρ⟩) }
  refine ⟨W, hW, h0W, hWU.trans hUD, m, E, P, nu, C, corner,
    t₀, nu_min, eta, K, S, a, b, c, inputCut, outputCut,
    isCompact_closedBall _ _, ?_, hnu.mono hPEU, hmin,
    (fun p hp ↦ hbound p (hPEU hp)), heta1, hetamin, H.mono hPEU,
    hcorner.mono (prod_mono hPEU Subset.rfl), ha.mono hstripA,
    hb.mono (prod_mono hPEU Subset.rfl), hc.mono hstripB,
    (fun p hp ↦ hratio p (hWU hp)), ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨p, hp, rfl⟩
    exact hWP p hp
  · intro p hp
    exact hgap p (hWU hp) (hstripB ⟨hWP p hp, hzeroρ⟩)
  · intro p hp x hx
    exact hlegA p (hWU hp) x (hstripA ⟨hWP p hp, hx⟩)
  · intro p hp t ht
    exact hlegB p (hWU hp) t ht
  · intro p hp y hy
    exact hlegC p (hWU hp) y (hstripB ⟨hWP p hp, hy⟩)

end Hilbert16
