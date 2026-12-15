/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import LeanPool.Hilbert16.Proof.Geometry.HostCyclicPassage
public import LeanPool.Hilbert16.Proof.Geometry.SeparatedCyclicNeighborhoods
public import LeanPool.Hilbert16.Proof.Geometry.HostSectionParameterRestriction
public import LeanPool.Hilbert16.Proof.Geometry.CoherentTerminalBallTransitions
public import LeanPool.Hilbert16.Proof.Geometry.SeparatedCornerAnalysisOfEndpointUniqueness

/-! # Cornerwise analytic passages in separated supports

Source: manuscript §2.4, lines 253–280; corrected forward direction in
PROOF_ROUTE Section 2, items 4–5. The finite uniformization of parameter radii,
input radii and weighted exponents is proved in CompatiblePassageLocalConstruction.
-/

@[expose] public section

noncomputable section
namespace Hilbert16.HostCyclicPassage
open Set HostSourceFamily HostSectionGaps
open Hilbert16Target (Plane)
open scoped ContDiff

/-- Construct locally unique smooth passages with a weighted expansion at each corner.

Source: manuscript §2.4, lines 253–280; DAG G11_CompatiblePassageCornerwise.
This is the remaining local analytic construction. The radius, constant and exponent
in the estimate may depend on the corner. All maps and trajectories nevertheless use
one common D,N,R, with the original field and the supplied physical section functions.

Proof:
1. Use separatedCyclicNeighborhoods on the supplied inward sections and smooth branch
hits. Keep its buffered closed initial-section patch, fixed neighborhoods, parameter
saddle charts and common regular tubes. These provide exact conjugacy to
u'=-u*A, v'=v*B with A,B positive and A(0)/B(0)=perturbedRatio. Restrict the
parameter neighborhood inside the open positive-ratio strip. The section functions
and both branch-coordinate functions must be retained literally.

2. Use the transverse local hitting construction along the regular incoming and
outgoing reference arcs in these same tubes. The incoming map at the supplied stable
hit is zero: concatenate its regular leg with the stable local half-orbit and apply
uniqueness of the source branch hit. The outgoing zero is the supplied unstable hit,
hence its stable-centered value is exactly gap D. At parameter zero the positive
side of each physical section and the positive saddle quadrant both point into the
source interior. The nonzero scalar derivatives of the regular hit maps are therefore
positive. Smooth dependence preserves their signs on smaller common neighborhoods.

3. Establish the corrected forward Dulac expansion in THESE charts and with THESE
faces. The independently existential charts of forward_dulac cannot be substituted
without a bridge. One bridge is to connect the two incoming cuts and the two outgoing
cuts along the same local half-branches, using transverse regular maps. Their centered
slopes are positive. The regular-section transport theorem then transfers the weighted
expansion, and uniqueness of the contained positive saddle crossing identifies the
result with the prescribed passage. Equivalently apply the log-coordinate proof of
G09 to the given positive A,B. In either route the exponent is A(0)/B(0), never its
reciprocal. Smooth ODE dependence and transverse hitting at every strictly positive
input give joint smoothness of the actual corner map and its finite flight time.
No bound on these flight times as the input tends to zero is needed.

4. Compose the incoming regular map, corner map and outgoing regular map, and paste
the corresponding closed integral curves in physical time. Their flight times add.
Use compact containment in the existing supports and the corner-output decay to
restrict to a common positive input strip and a common parameter neighborhood.
ODE uniqueness, strictly monotone saddle coordinates, and the affine regular-tube
clock show that every contained transition from the same input reaches the same
output. Thus this smooth construction also identifies any prior existential passage;
regularity is not inferred from an arbitrary solution selector. Shrink all domains
before finalizing D,N,R so these same maps carry every conclusion.

5. Apply regular_section_transport to the incoming and outgoing scalar maps and this
corner expansion. On a closed parameter ball strictly inside the construction domain,
compactness bounds their first two derivatives and their positive slopes away from
zero. The leading coefficient is b*Ccorner*a^nu, continuous and positive on the
open parameter neighborhood. The outgoing offset is gap D. For each corner obtain
positive r,tStar,C,eta and the weighted bound. Define its error on positive inputs
by (R.passage-gap)/(kappa*t^nu)-1. Smoothness of the passage and positive-base powers
makes this error C1; the transport identity identifies it with the estimated error,
including the derivative by equality on an open interval. Extend it arbitrarily
outside that interval. Take the intersection of the finitely many construction
neighborhoods; the estimates may still use different smaller closed parameter balls.

6. Preserve the buffered-patch separation and arbitrary-trajectory departure/arrival
clock conclusions from separatedCyclicNeighborhoods under the restrictions. The
whole-section time-zero slice, including negative coordinates, is retained. Positive
clock after departure and negative clock before arrival exclude all other hits.
Do not impose positivity on the output or existence of a full cyclic circuit.

The remaining proof includes the regular-map centering and orientation, the bridge
between the actual chart faces and the Dulac theorem, smooth passage and flight on
positive inputs, and local crossing uniqueness. Finite common constants, closed-ball
compactness and passage from closed-patch to whole-section separation are discharged
by the parent and are not additional analytic assumptions.
-/
theorem compatiblePassageCornerwise {s : ℕ} (d : HostSourceFamily.Data s)
    (T : ℝ) (hT : 0 < T) (D₀ : HostSectionGaps.Data d T)
    (hhits : ∀ k : Edge s,
      ContDiffOn ℝ ∞ (D₀.localData k).stableCoordinate D₀.parameters ∧
      ContDiffOn ℝ ∞ (D₀.localData k).unstableCoordinate D₀.parameters)
    (hinward : ∃ a : ℝ, 0 < a ∧ ∀ k : Edge s, ∀ x ∈ Ioo 0 a,
      finTwoArrowEquiv ℝ ((D₀.localData k).crossSection.parametrization x) ∈
        ChebyshevData.domain s) :
    ∃ (D : HostSectionGaps.Data d T) (N : Neighborhoods D) (R : TransitionMaps D N)
      (ε buffer : ℝ) (κ : Edge s → Parameters s → ℝ)
      (error : Edge s → Parameters s → ℝ → ℝ),
      D.parameters ⊆ D₀.parameters ∧
      (∀ k, (D.localData k).crossSection.radius ≤ (D₀.localData k).crossSection.radius ∧
        (D.localData k).crossSection.parametrization =
          (D₀.localData k).crossSection.parametrization ∧
        (D.localData k).crossSection.coordinate = (D₀.localData k).crossSection.coordinate ∧
        ∀ p ∈ D.parameters,
          (D.localData k).stableCoordinate p = (D₀.localData k).stableCoordinate p ∧
          (D.localData k).unstableCoordinate p = (D₀.localData k).unstableCoordinate p) ∧
      (∀ p ∈ D.parameters, |p.2| < ratioRadius d) ∧
      0 < ε ∧ 0 < buffer ∧ (D.localData (last s)).crossSection.radius < buffer ∧
        (∀ k, R.domain k = D.parameters ×ˢ Ioo (0 : ℝ) ε) ∧
        (∀ k, ContDiffOn ℝ ∞ (fun z : Parameters s × ℝ ↦ R.passage k z.1 z.2)
            (R.domain k) ∧
          ContDiffOn ℝ ∞ (fun z : Parameters s × ℝ ↦ R.flight k z.1 z.2) (R.domain k)) ∧
        (∀ k, ContinuousOn (κ k) D.parameters ∧ ∀ p ∈ D.parameters, 0 < κ k p) ∧
        (∀ k, ∃ r tStar C η : ℝ,
          0 < r ∧ 0 < tStar ∧ 0 < C ∧ 0 < η ∧
          ∀ p ∈ Metric.closedBall (0 : Parameters s) r,
            η < perturbedRatio d p.2 k ∧
            ContDiffOn ℝ 1 (error k p) (Ioo 0 tStar) ∧
            ∀ t ∈ Ioo 0 tStar,
              R.passage k p t = gap D p k +
                κ k p * t ^ perturbedRatio d p.2 k * (1 + error k p t) ∧
              |error k p t| + t * |deriv (error k p) t| ≤ C * t ^ η) ∧
        (∀ p ∈ D.parameters, ∀ k x y duration path,
          IsTransition D N p k x y duration path → x ∈ Ioo 0 ε →
          y = R.passage k p x) ∧
        (∀ k, Disjoint (closure (N.corner k))
          ((D.localData (last s)).crossSection.parametrization '' Icc (-buffer) buffer)) ∧
        (∀ k, k ≠ ChebyshevGeometry.next (last s) →
          Disjoint (closure (N.incoming k))
            ((D.localData (last s)).crossSection.parametrization '' Icc (-buffer) buffer)) ∧
        (∀ k, k ≠ last s →
          Disjoint (closure (N.outgoing k))
            ((D.localData (last s)).crossSection.parametrization '' Icc (-buffer) buffer)) ∧
        (∀ p ∈ D.parameters, ∀ L : ℝ, 0 < L → ∀ path : ℝ → Plane,
          IsIntegralCurveOn path (fun _ ↦ parameterField d T p) (Icc 0 L) →
          (∀ t ∈ Icc 0 L, path t ∈ N.incoming (ChebyshevGeometry.next (last s))) →
          path 0 ∈ (D.localData (last s)).crossSection.image →
          ∀ t ∈ Ioc 0 L, path t ∉ (D.localData (last s)).crossSection.image) ∧
        (∀ p ∈ D.parameters, ∀ L : ℝ, 0 < L → ∀ path : ℝ → Plane,
          IsIntegralCurveOn path (fun _ ↦ parameterField d T p) (Icc 0 L) →
          (∀ t ∈ Icc 0 L, path t ∈ N.outgoing (last s)) →
          path L ∈ (D.localData (last s)).crossSection.image →
          ∀ t ∈ Ico 0 L, path t ∉ (D.localData (last s)).crossSection.image) := by
  classical
  obtain ⟨D, N, ε, buffer, R, H, u, v, speed, A, B, tube, lo, hi, width, h⟩ :=
    coherentTerminalBallTransitions d T hT D₀ hhits hinward
  dsimp only at h
  rcases h with ⟨hgap, hball, hendpoint, hsub, hopen, hzero, hposition, hsections,
    hε, hbuffer, hradius, hbufferwidth, hwidth, hdomain, hcc, hii, hoo, hic, hoc, hio,
    hcpatch, hipatch, hopatch, hcharts, hpaths, htubes, hclock, hdepart, harrive⟩
  have hhits' : ∀ j : Edge s,
      ContDiffOn ℝ ∞ (D.localData j).stableCoordinate D.parameters ∧
      ContDiffOn ℝ ∞ (D.localData j).unstableCoordinate D.parameters := by
    intro j
    exact ⟨((hhits j).1.mono hsub).congr (fun p hp ↦ (hsections j).2.2.2 p hp |>.1),
      ((hhits j).2.mono hsub).congr (fun p hp ↦ (hsections j).2.2.2 p hp |>.2)⟩
  have hinward' : ∃ a : ℝ, 0 < a ∧ ∀ j : Edge s, ∀ x ∈ Ioo 0 a,
      finTwoArrowEquiv ℝ ((D.localData j).crossSection.parametrization x) ∈
        ChebyshevData.domain s := by
    obtain ⟨a, ha, hinside⟩ := hinward
    refine ⟨a, ha, fun j x hx ↦ ?_⟩
    rw [(hsections j).2.1]
    exact hinside j x hx
  have hlocal := fun k : Edge s ↦
    separatedCornerAnalysisOfEndpointUniqueness hT D₀ D N ε buffer R H u v speed A B
      tube lo hi width
      ⟨hε, hbuffer, hradius, hbufferwidth, hwidth, hdomain, hcc, hii, hoo, hic, hoc, hio,
        hcpatch, hipatch, hopatch, hcharts, hpaths, htubes, hclock⟩ hhits' hinward' k hendpoint
  choose W ε₀ r tStar C η κ error hW hWzero hWD hε₀ hεle hr hball ht htε hC hη
    hsmooth hκ hexpansion hunique using hlocal
  let V : Set (Parameters s) := (⋂ k, W k) ∩ {p | |p.2| < ratioRadius d}
  have hV : IsOpen V := (isOpen_iInter_of_finite hW).inter
    (isOpen_lt continuous_snd.abs continuous_const)
  have hVzero : (0 : Parameters s) ∈ V := by
    refine ⟨mem_iInter.mpr hWzero, ?_⟩
    change |(0 : ℝ)| < d.ratio (last s) / 2
    simpa only [abs_zero] using half_pos (d.ratio_pos (last s))
  have hVW (k : Edge s) : V ⊆ W k := fun _ hp ↦ mem_iInter.mp hp.1 k
  have hVD : V ⊆ D.parameters := (hVW (last s)).trans (hWD (last s))
  let D' := D.restrictParameters V hV hVzero hVD
  let N' : Neighborhoods D' := {
    incoming := N.incoming
    corner := N.corner
    outgoing := N.outgoing
    incoming_open := N.incoming_open
    corner_open := N.corner_open
    outgoing_open := N.outgoing_open
    vertex_mem := N.vertex_mem
    incoming_reference := N.incoming_reference
    outgoing_reference := N.outgoing_reference
    corner_incoming_reference := N.corner_incoming_reference
    corner_outgoing_reference := N.corner_outgoing_reference
    sector := N.sector
    sector_open := fun p hp k ↦ N.sector_open p (hVD hp) k
    sector_sub := fun p hp k ↦ N.sector_sub p (hVD hp) k
    sector_avoids_vertex := fun p hp k ↦ N.sector_avoids_vertex p (hVD hp) k }
  have hne : (Finset.univ : Finset (Edge s)).Nonempty := ⟨last s, Finset.mem_univ _⟩
  let ε' := Finset.univ.inf' hne ε₀
  have hε' : 0 < ε' := (Finset.lt_inf'_iff hne).mpr (fun k _ ↦ hε₀ k)
  have hε'le (k : Edge s) : ε' ≤ ε₀ k := Finset.inf'_le _ (Finset.mem_univ k)
  have hinput (k : Edge s) : Ioo (0 : ℝ) ε' ⊆ Ioo 0 (ε₀ k) :=
    Ioo_subset_Ioo le_rfl (hε'le k)
  let R' : TransitionMaps D' N' := {
    domain := fun _ ↦ V ×ˢ Ioo (0 : ℝ) ε'
    domain_open := fun _ ↦ hV.prod isOpen_Ioo
    passage := R.passage
    flight := R.flight
    path := R.path
    realizes := by
      rintro k ⟨p, x⟩ ⟨hp, hx⟩
      have hz : (p, x) ∈ R.domain k := by
        rw [hdomain k]
        exact ⟨hVD hp, hx.1, hx.2.trans_le ((hε'le k).trans (hεle k))⟩
      exact ⟨hp, (R.realizes k (p, x) hz).2⟩ }
  have hendpoint' : ∀ p ∈ D'.parameters, ∀ k x y duration path,
      IsTransition D' N' p k x y duration path → x ∈ Ioo 0 ε' →
      y = R'.passage k p x ∧ duration = R'.flight k p x := by
    intro p hp k x y duration path htransition hx
    have htransition' : IsTransition D N p k x y duration path :=
      ⟨hVD hp, htransition.2⟩
    exact hendpoint p (hVD hp) k x y duration path htransition'
      ⟨hx.1, hx.2.trans_le ((hε'le k).trans (hεle k))⟩
  refine ⟨D', N', R', ε', buffer, κ, error, hVD.trans hsub, ?_,
    (fun p hp ↦ hp.2), hε', hbuffer, hradius, (fun _ ↦ rfl), ?_, ?_, ?_, ?_,
    hcpatch, hipatch, hopatch, ?_, ?_⟩
  · intro k
    exact ⟨(hsections k).1, (hsections k).2.1, (hsections k).2.2.1,
      fun p hp ↦ (hsections k).2.2.2 p (hVD hp)⟩
  · intro k
    exact ⟨(hsmooth k).1.mono (Set.prod_mono (hVW k) (hinput k)),
      (hsmooth k).2.mono (Set.prod_mono (hVW k) (hinput k))⟩
  · intro k
    exact ⟨(hκ k).1.mono (hVW k), fun p hp ↦ (hκ k).2 p (hVW k hp)⟩
  · intro k
    -- Restriction retains all total scalar functions, so the local estimates survive
    -- even before the parent selects a closed ball inside the final common V.
    exact ⟨r k, tStar k, C k, η k, hr k, ht k, hC k, hη k, hexpansion k⟩
  · intro p hp k x y duration path htransition hx
    exact (hendpoint' p hp k x y duration path htransition hx).1
  · intro p hp L hL path hode hcontained hstart
    exact hdepart p (hVD hp) L hL path hode hcontained hstart
  · intro p hp L hL path hode hcontained hend
    exact harrive p (hVD hp) L hL path hode hcontained hend

end Hilbert16.HostCyclicPassage
