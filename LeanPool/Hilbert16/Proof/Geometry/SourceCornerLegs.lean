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
public import LeanPool.Hilbert16.Proof.Geometry.SourceCornerLegPieces
public import LeanPool.Hilbert16.Paper.FactorizedDulacTransport
public import LeanPool.Hilbert16.Proof.Analysis.WeightedExpansionRestriction

/-!
# The three separate trajectories underlying a source corner chart

Source: manuscript §2.4, lines 253–274, and PROOF_ROUTE Section 2 items 4–5.
This geometric obligation ends before concatenation or selection of TransitionMaps.
It retains the original field, sections, stable centers and forward exponent.
-/

@[expose] public section

noncomputable section
namespace Hilbert16
open Set HostSourceFamily HostSectionGaps ForwardDulac
open scoped ContDiff

/-- Construct the incoming regular leg, corrected forward saddle leg and outgoing
regular leg, together with their scalar maps and positive flight times.

Source: §2.4, lines 253–274, with the authorized forward-direction correction.
DAG: G11_SourceCornerLegs. This expands the geometric construction omitted in the
source. It does not assume an assembled transition or a transported weighted estimate.

Proof to be formalized:
1. At fixed T and corner k, sourceEdgeSaddleData and hostSaddleConnections give the
two simple eigenvalues and their exact quotient perturbedRatio d tau k. The vertex
jet is independent of q. Choose finite-coordinate continuous linear equivalences for
Parameters s and Plane. On an open neighborhood within D0.parameters and the ratio
strip, apply parameter_saddle_charts to the transported field at the fixed vertex.
The chart axes have nonzero tangent coefficients in the source incoming/outgoing
eigenrays. Reflect each axis by its coefficient's sign at zero, then restrict parameters
so these signs persist. Perform this orientation BEFORE integrating the positive
quadrant. Constant reflections preserve the factorization and positive speed bounds.
Choose a compact parameter ball inside this open domain and apply
factorized_forward_dulac to obtain the actual corner passage and its zero-offset
weighted expansion. Its exponent is the exact forward quotient mu/lam. Restrict the
result to a smaller open parameter neighborhood with compact closure in that ball.

2. Choose the saddle cuts closer to the vertex than the supplied physical sections.
The nominal source edge orbits give positive finite regular legs between sections and
cuts. Apply localPassage to both legs, with the chart faces as moving sections. Their
transversality follows from the positive factorized speeds and the inverse chart.
saddleHalfOrbitComparison identifies the chart axes with the supplied half-orbits
using their normalized limiting rays; uniqueness on their finite continuations selects
the specified section hits. Center at the existing stable coordinates. The incoming
map thus vanishes at zero, and outgoing(p,0) is exactly unstableCoordinate(p) minus
stableCoordinate(p), namely gap D0 p k. The inward premise puts positive section
coordinates on the positive quadrant side. Transversality makes each scalar derivative
nonzero, so the inward orientation makes both slopes positive at the base parameter.
Restrict parameters to preserve their signs. The regular maps are jointly smooth on
a common signed strip, yielding RegularSectionChanges without changing any section.

3. On the larger compact parameter closure, the smooth zero-centered incoming map
has positive slope and a uniform linear bound near zero. Choose u>0 so incoming(p,x)
lies in (0,t0) for 0<x<u. The weighted expansion and a positive lower bound for nu
make the corner output tend uniformly to zero. Shrink u so the outgoing leg is defined.
Continuity of the supplied stable/unstable hits and their strict section-radius margins
keep both physical endpoints in the original centered intervals. These choices use
compact parameter sets, never compactness of (0,u). Restrict all estimates to E(W).

4. For each positive input retain the three actual original-field paths, each with
its own positive duration. At the chart cuts their endpoints agree by construction;
the first starts at the supplied incoming centered section and the last ends at the
displayed scalar composition on the outgoing centered section. The corner trajectory
stays in the positive quadrant, hence avoids the vertex, including its endpoints.
Smooth finite-time ODE dependence and transverse hitting make the three durations and
their sum, as well as the scalar composition, smooth near every point of W times
(0,u). Uniqueness of the successive local hits identifies these local functions on
overlaps. Extend them arbitrarily outside this open domain to obtain total a,b,c.
There is no assertion of a bound or smooth extension of the flight time at input zero.
The closed-interval ODE conditions are inherited from the local solutions, so they
include both ends of each separate leg. Concatenation is left to sourceCornerCharts.
-/
theorem sourceCornerLegs {s : ℕ} (d : HostSourceFamily.Data s)
    (T : ℝ) (hT : 0 < T) (D₀ : HostSectionGaps.Data d T)
    (hglobal : ∀ j, (D₀.localData j).domain = univ)
    (hstrip : ∀ p ∈ D₀.parameters, |p.2| < ratioRadius d)
    (hsmooth : ∀ j, ContDiffOn ℝ ∞ (D₀.localData j).unstableCoordinate D₀.parameters ∧
      ContDiffOn ℝ ∞ (D₀.localData j).stableCoordinate D₀.parameters)
    (hinward : ∀ j, ∀ t ∈ Ioo (0 : ℝ) (D₀.localData j).crossSection.radius,
      finTwoArrowEquiv ℝ ((D₀.localData j).crossSection.parametrization t) ∈
        ChebyshevData.domain s) (k : Edge s) :
    ∃ (W : Set (Parameters s)), IsOpen W ∧ (0 : Parameters s) ∈ W ∧ W ⊆ D₀.parameters ∧
      ∃ (u : ℝ) (m : ℕ) (E : Parameters s ≃L[ℝ] (Fin m → ℝ))
        (nu C : (Fin m → ℝ) → ℝ) (corner : (Fin m → ℝ) → ℝ → ℝ)
        (t₀ eta K : ℝ) (S : RegularSectionChanges (E '' W))
        (a b c : Parameters s → ℝ → ℝ),
        0 < u ∧
        ContDiffOn ℝ ∞ (fun z : Parameters s × ℝ ↦
          S.outgoing (E z.1) (corner (E z.1) (S.incoming (E z.1) z.2)))
          (W ×ˢ Ioo (0 : ℝ) u) ∧
        ContDiffOn ℝ ∞ (fun z : Parameters s × ℝ ↦ a z.1 z.2 + b z.1 z.2 + c z.1 z.2)
          (W ×ˢ Ioo (0 : ℝ) u) ∧
        ContinuousOn nu (E '' W) ∧ (∀ p ∈ E '' W, 0 < nu p) ∧
        HasWeightedExpansion (E '' W) nu (fun _ ↦ 0) C corner t₀ eta K ∧
        (∀ p ∈ W, nu (E p) = perturbedRatio d p.2 k) ∧
        (∀ p ∈ W, S.outgoing (E p) 0 = gap D₀ p k) ∧
        (∀ p ∈ W, ∀ x ∈ Ioo 0 u,
          S.incoming (E p) x ∈ Ioo 0 t₀ ∧
          x ∈ centeredInterval D₀ p (previous k) ∧
          S.outgoing (E p) (corner (E p) (S.incoming (E p) x)) ∈ centeredInterval D₀ p k ∧
          0 < a p x ∧ 0 < b p x ∧ 0 < c p x ∧
          ∃ α β γ : ℝ → Hilbert16Target.Plane,
            IsIntegralCurveOn α (fun _ ↦ parameterField d T p) (Icc 0 (a p x)) ∧
            IsIntegralCurveOn β (fun _ ↦ parameterField d T p) (Icc 0 (b p x)) ∧
            IsIntegralCurveOn γ (fun _ ↦ parameterField d T p) (Icc 0 (c p x)) ∧
            α 0 = centeredParametrization D₀ p (previous k) x ∧
            α (a p x) = β 0 ∧ β (b p x) = γ 0 ∧
            γ (c p x) = centeredParametrization D₀ p k
              (S.outgoing (E p) (corner (E p) (S.incoming (E p) x))) ∧
            ∀ t ∈ Icc 0 (b p x), β t ≠ vertexPoint d k) := by
  obtain ⟨W, hW, hzero, hsub, m, E, P, nu, C, corner, t₀, nu_min, eta, K, S,
    a, b, c, inputCut, outputCut, hP, hWP, hnu, hmin, hbound, heta1, hetamin,
    H, hcorner, ha, hb, hc, hratio, hgap, hinleg, hmidleg, houtleg⟩ :=
    sourceCornerLegPieces d T hT D₀ hglobal hstrip hsmooth hinward k
  obtain ⟨u, K₁, _, huR, hdomains, hu, _⟩ :=
    factorized_dulac_scalar_transport P hP nu C corner t₀ nu_min eta K
      hnu hmin hbound heta1 hetamin
      ⟨H.t₀_pos, H.eta_pos, H.K_pos, H.delta_continuous, H.coeff_continuous,
        H.coeff_pos, H.map_differentiable, H.map_continuous, H.derivative_continuous,
        H.remainder, H.coefficient_ratio⟩
      S.radius S.incoming S.outgoing S.radius_pos S.incoming_smooth S.outgoing_smooth
      S.incoming_zero S.incoming_deriv_pos S.outgoing_deriv_pos
  let S' : RegularSectionChanges (E '' W) := {
    radius := S.radius
    radius_pos := S.radius_pos
    incoming := S.incoming
    outgoing := S.outgoing
    incoming_smooth := S.incoming_smooth.mono (prod_mono hWP Subset.rfl)
    outgoing_smooth := S.outgoing_smooth.mono (prod_mono hWP Subset.rfl)
    incoming_zero := fun p hp ↦ S.incoming_zero p (hWP hp)
    incoming_deriv_pos := fun p hp ↦ S.incoming_deriv_pos p (hWP hp)
    outgoing_deriv_pos := fun p hp ↦ S.outgoing_deriv_pos p (hWP hp) }
  have hpP (p : Parameters s) (hp : p ∈ W) : E p ∈ P :=
    hWP (mem_image_of_mem E hp)
  have hxR (x : ℝ) (hx : x ∈ Ioo 0 u) : x ∈ Ioo (-S.radius) S.radius :=
    ⟨(neg_neg_of_pos S.radius_pos).trans hx.1, hx.2.trans huR⟩
  have hdom (p : Parameters s) (hp : p ∈ W) (x : ℝ) (hx : x ∈ Ioo 0 u) :
      S.incoming (E p) x ∈ Ioo 0 t₀ ∧
        corner (E p) (S.incoming (E p) x) ∈ Ioo (-S.radius) S.radius := by
    obtain ⟨hi, ho⟩ := hdomains (E p) (hpP p hp) x hx
    exact ⟨hi, (neg_neg_of_pos S.radius_pos).trans ho.1, ho.2⟩
  have hE : ContDiffOn ℝ ∞ (fun z : Parameters s × ℝ ↦ E z.1)
      (W ×ˢ Ioo (0 : ℝ) u) := E.contDiff.contDiffOn.comp contDiffOn_fst (by
        intro z hz
        exact mem_univ _)
  have hcoord : ContDiffOn ℝ ∞ (fun z : Parameters s × ℝ ↦ (E z.1, z.2))
      (W ×ˢ Ioo (0 : ℝ) u) := hE.prodMk contDiffOn_snd
  have hcoord_mem : MapsTo (fun z : Parameters s × ℝ ↦ (E z.1, z.2))
      (W ×ˢ Ioo (0 : ℝ) u) (P ×ˢ Ioo (-S.radius) S.radius) :=
    fun z hz ↦ ⟨hpP z.1 hz.1, hxR z.2 hz.2⟩
  have hin : ContDiffOn ℝ ∞ (fun z : Parameters s × ℝ ↦ S.incoming (E z.1) z.2)
      (W ×ˢ Ioo (0 : ℝ) u) := S.incoming_smooth.comp hcoord hcoord_mem
  have hmid_mem : MapsTo
      (fun z : Parameters s × ℝ ↦ (E z.1, S.incoming (E z.1) z.2))
      (W ×ˢ Ioo (0 : ℝ) u) (P ×ˢ Ioo 0 t₀) :=
    fun z hz ↦ ⟨hpP z.1 hz.1, (hdom z.1 hz.1 z.2 hz.2).1⟩
  have hmid : ContDiffOn ℝ ∞
      (fun z : Parameters s × ℝ ↦ corner (E z.1) (S.incoming (E z.1) z.2))
      (W ×ˢ Ioo (0 : ℝ) u) := hcorner.comp (hE.prodMk hin) hmid_mem
  have hout_mem : MapsTo
      (fun z : Parameters s × ℝ ↦ (E z.1, corner (E z.1) (S.incoming (E z.1) z.2)))
      (W ×ˢ Ioo (0 : ℝ) u) (P ×ˢ Ioo (-S.radius) S.radius) :=
    fun z hz ↦ ⟨hpP z.1 hz.1, (hdom z.1 hz.1 z.2 hz.2).2⟩
  refine ⟨W, hW, hzero, hsub, u, m, E, nu, C, corner, t₀, eta, K, S',
    (fun p x ↦ a (E p) x), (fun p x ↦ b (E p) (S.incoming (E p) x)),
    (fun p x ↦ c (E p) (corner (E p) (S.incoming (E p) x))), hu,
    S.outgoing_smooth.comp (hE.prodMk hmid) hout_mem,
    ((ha.comp hcoord hcoord_mem).add (hb.comp (hE.prodMk hin) hmid_mem)).add
      (hc.comp (hE.prodMk hmid) hout_mem),
    hnu.mono hWP, (fun p hp ↦ hmin.trans_le (hbound p (hWP hp))), H.mono hWP,
    hratio, hgap, ?_⟩
  intro p hp x hx
  obtain ⟨hi, ho⟩ := hdom p hp x hx
  obtain ⟨hxmem, hapos, α, hα, hα0, hαend⟩ := hinleg p hp x (hxR x hx)
  obtain ⟨hbpos, β, hβ, hβ0, hβend, havoid⟩ :=
    hmidleg p hp (S.incoming (E p) x) hi
  obtain ⟨hymem, hcpos, γ, hγ, hγ0, hγend⟩ :=
    houtleg p hp (corner (E p) (S.incoming (E p) x)) ho
  exact ⟨hi, hxmem, hymem, hapos, hbpos, hcpos, α, β, γ, hα, hβ, hγ,
    hα0, hαend.trans hβ0.symm, hβend.trans hγ0.symm, hγend, havoid⟩

end Hilbert16
