/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import LeanPool.Hilbert16.Proof.Geometry.HostSectionGaps
public import LeanPool.Hilbert16.Proof.Geometry.ConnectionData
public import LeanPool.Hilbert16.Proof.Geometry.MelnikovSeparatrixGap
public import LeanPool.Hilbert16.Proof.Geometry.SourceConnectionRayAlignment
public import LeanPool.Hilbert16.Proof.Geometry.CrossRouteHitUniqueness
public import LeanPool.Hilbert16.Proof.Geometry.HostSourceSmoothness
public import LeanPool.Hilbert16.Proof.Geometry.SignedSectionRestriction
public import LeanPool.Hilbert16.Proof.Geometry.SourceSectionHitContinuity
public import LeanPool.Hilbert16.Proof.Geometry.SaddleHalfOrbitComparison
public import LeanPool.Hilbert16.Proof.Geometry.FirstHitEndpoint
public import Mathlib.Analysis.Normed.Module.Normalize

/-!
# Comparing the actual source gap with a reference connection gap

Source: `literature/source/Hilbert16_PowerLowerBound_Proof.tex`, §2.3, lines 217–250;
`coord/PROOF_ROUTE.md`, Section 2, item 3. DAG node: `G08_SourceGapGermComparison`.

The original source witness and its total coordinate functions are retained. The conclusion
is equality of their fixed-ratio gap germ with the geometric selector gap. The proof uses
`G08_SourceSectionHitContinuity`, an unresolved DAG prerequisite with no Lean declaration
at the time of this stage 2 statement. That prerequisite is not an extra hypothesis here.
-/

@[expose] public section

noncomputable section

namespace Hilbert16.HostSectionGaps

open Set Filter HostSourceFamily
open scoped Topology

/-- The fixed-ratio row of any matching source gap agrees near zero with the comparison gap.

Source: §2.3, lines 217–250; DAG `G08_SourceGapGermComparison`. The hit predicates in
`hhits` refer to the physical field `D.field T`, including first-hit avoidance. The
section parametrizations agree; their radii, inverse-coordinate extensions, local balls,
corridors and travel windows may differ.

Proof using the recorded DAG dependencies:
1. Apply `G08_SourceSectionHitContinuity` to `d`, `T`, `hT`, `H` and `e`. It gives
   continuity at zero of both functions `q ↦ (H.localData e).unstableCoordinate (q,0)`
   and `q ↦ (H.localData e).stableCoordinate (q,0)`. Their zero values are zero by
   `LocalData.unstable_zero` and `LocalData.stable_zero`. This is the substantive
   source-specific prerequisite, still open at stage 2; smoothness of the comparison
   coordinates alone would not justify this step.
2. Put `S = (H.localData e).crossSection` and `R = C.crossSection`. The identity
   `C.section_parametrization`, followed by `hsection`, gives `R.parametrization =
   S.parametrization`. Let `r = min S.radius R.radius`, which is positive, and form
   `K = S.shorten r`. Its parametrization equals both original parametrizations.
   Interval containment shows that `K.image` is contained in both original images.
   Continuity of the two H coordinates from step 1, the two supplied continuities,
   and all four zero-coordinate identities put all four coordinates in `(-r,r)`
   eventually at zero. Intersect this neighborhood with the preimage of H.parameters
   under `q ↦ (q,0)`, with C.parameters, and with `hhits`. Both parameter sets are
   open and contain zero, so this remains a neighborhood of zero.
3. Set `V q = parameterField d T (q,0)`. Reindex H's two branch routes by the smooth
   map `q ↦ (q,0)` on the open preimage of H.parameters and give them spatial domain
   `univ`. Their equilibrium, ray and rate functions are the corresponding compositions;
   keep their balls, corridors and travel windows. Their parameter regularity and
   algebraic saddle clauses restrict along this map, while domain-containment clauses
   are automatic in `univ`. Their existing trajectories still solve the same physical
   ODE and retain all ball, corridor and avoidance certificates. The theorem
   `parameterField_contDiff`, composed with `(q,z) ↦ ((q,0),z)`, makes V globally smooth.
   Rewrite the C routes and their hit certificates by `hfield`; their own domain can
   remain `C.parameters ×ˢ D.domain`.
4. At every parameter in the chosen neighborhood, the two outgoing equilibria agree
   by `H.outgoing_endpoint`, `C.outgoing_equilibrium` and `hminus`. The incoming
   counterparts agree by the analogous fields and `hplus`. Apply
   `source_connection_ray_alignment d e D harc hminus hplus`. Each H ray is a
   positive multiple of the corresponding source tangent, and has norm one. Taking
   norms forces that multiple to be the inverse tangent norm. Thus its outgoing ray
   is the normalized source derivative, which equals C's outgoing ray. The incoming
   ray is the negative normalized derivative at 1 on both sides. This matches the
   labeled rays without identifying the two auxiliary routes.
5. Apply `isUnstableHit_eq_of_commonSection` with the reindexed global H route first,
   the C route second, and K as common section. Use the positive outgoing rate and
   the actual hit certificates. Both hit coordinates lie in K's interval by step 2.
   Each trajectory avoids its own section at strictly negative times, so also avoids
   K. The comparison theorem gives equality of the two unstable coordinates. Apply
   `isStableHit_eq_of_commonSection` with the negative incoming rate and positive-time
   avoidance to obtain equality of the stable coordinates. Only the section parameter
   and its left-inverse property enter; inverse-coordinate extensions need not agree.
6. Subtract these two equalities on the same neighborhood. Unfolding `gap`,
   `SeparatrixGap.vectorGap`, `SeparatrixGap.LocalData.gap` and
   `Melnikov.ConnectionData.GapChoices.gap` gives the claimed eventual equality.

The conclusion concerns a neighborhood of zero only. No behavior of the total hit
selectors outside that neighborhood is asserted, and no continuity hypothesis is
imposed on the supplied H coordinates.
-/
theorem source_gap_germ_comparison {s : ℕ} (d : HostSourceFamily.Data s)
    (T : ℝ) (hT : 0 ≤ T) (H : Data d T) (e : Edge s)
    (D : Melnikov.ConnectionData (Edge s)) (C : D.GapChoices T)
    (hfield : ∀ q, D.field T q = parameterField d T (q, 0))
    (harc : D.openArc = edgePoint d e '' Ioo (0 : ℝ) 1)
    (hminus : D.pointMinus = vertexPoint d e)
    (hplus : D.pointPlus = vertexPoint d (ChebyshevGeometry.next e))
    (hsection : D.crossSection.parametrization = (H.localData e).crossSection.parametrization)
    (hunstable_cont : ContinuousAt C.unstableCoordinate 0)
    (hstable_cont : ContinuousAt C.stableCoordinate 0)
    (hunstable_zero : C.unstableCoordinate 0 = 0)
    (hstable_zero : C.stableCoordinate 0 = 0)
    (hhits : ∀ᶠ q in 𝓝 (0 : Edge s → ℝ),
      SeparatrixGap.IsUnstableHit C.outgoing q (C.unstableCoordinate q) ∧
      SeparatrixGap.IsStableHit C.incoming q (C.stableCoordinate q)) :
    (fun q : Edge s → ℝ ↦ gap H (q, 0) e) =ᶠ[𝓝 0] C.gap := by
  let L := H.localData e
  let r := min L.crossSection.radius C.crossSection.radius
  have hr : 0 < r := lt_min L.crossSection.radius_pos C.crossSection.radius_pos
  let K := L.crossSection.shorten r hr (min_le_left _ _)
  have hparam : C.crossSection.parametrization = L.crossSection.parametrization :=
    C.section_parametrization.trans hsection
  have hK : K.image ⊆ L.crossSection.image := by
    rintro z ⟨x, hx, rfl⟩
    exact ⟨x, Ioo_subset_Ioo (neg_le_neg (min_le_left _ _)) (min_le_left _ _) hx, rfl⟩
  have hKC : K.image ⊆ C.crossSection.image := by
    rintro z ⟨x, hx, rfl⟩
    exact ⟨x, Ioo_subset_Ioo (neg_le_neg (min_le_right _ _)) (min_le_right _ _) hx,
      congrFun hparam x⟩
  obtain ⟨hu, hv⟩ := source_section_hit_continuity d T hT H e
  have hi : Ioo (-r) r ∈ 𝓝 (0 : ℝ) := isOpen_Ioo.mem_nhds ⟨neg_neg_of_pos hr, hr⟩
  have hu0 : L.unstableCoordinate (0, 0) = 0 := L.unstable_zero
  have hv0 : L.stableCoordinate (0, 0) = 0 := L.stable_zero
  change Tendsto _ _ (𝓝 (L.unstableCoordinate (0, 0))) at hu
  change Tendsto _ _ (𝓝 (L.stableCoordinate (0, 0))) at hv
  rw [hu0] at hu
  rw [hv0] at hv
  have huC : Tendsto C.unstableCoordinate (𝓝 0) (𝓝 0) := by
    simpa only [ContinuousAt, hunstable_zero] using hunstable_cont
  have hvC : Tendsto C.stableCoordinate (𝓝 0) (𝓝 0) := by
    simpa only [ContinuousAt, hstable_zero] using hstable_cont
  have hH : ∀ᶠ q : Edge s → ℝ in 𝓝 0, (q, 0) ∈ H.parameters :=
    (continuousAt_id.prodMk continuousAt_const) (L.parameters_open.mem_nhds L.zero_mem)
  have hC : ∀ᶠ q in 𝓝 (0 : Edge s → ℝ), q ∈ C.parameters :=
    C.parameters_open.mem_nhds C.zero_mem
  -- Enlarge the source route's domain without changing its field or any trajectory.
  let globalRoute (B : SeparatrixGap.BranchRoute H.parameters (parameterField d T)
      L.domain L.crossSection) :
      SeparatrixGap.BranchRoute H.parameters (parameterField d T) univ L.crossSection :=
    { B with
      ball_in_domain := by intros; trivial
      corridor_in_domain := by intros; trivial }
  have hsmooth := (parameterField_contDiff d T).contDiffOn (s := Set.univ)
  obtain ⟨halignU, halignS⟩ := source_connection_ray_alignment d e D harc hminus hplus
  filter_upwards [hH, hC, hu hi, hv hi, huC hi, hvC hi, hhits] with q hq hqC
    huK hvK huCK hvCK hhit
  have heqU : C.outgoing.equilibrium q = L.outgoing.equilibrium (q, 0) :=
    (C.outgoing_equilibrium q hqC).trans (hminus.trans (H.outgoing_endpoint e _ hq).symm)
  have heqS : C.incoming.equilibrium q = L.incoming.equilibrium (q, 0) :=
    (C.incoming_equilibrium q hqC).trans (hplus.trans (H.incoming_endpoint e _ hq).symm)
  have hrayU : C.outgoing.ray q = L.outgoing.ray (q, 0) := by
    rw [C.outgoing_ray q hqC, halignU]
    obtain ⟨a, ha, hdir⟩ := H.outgoing_direction e (q, 0) hq
    calc
      _ = NormedSpace.normalize (a • deriv (edgePoint d e) 0) :=
        (NormedSpace.normalize_smul_of_pos ha _).symm
      _ = L.outgoing.ray (q, 0) := by
        rw [← hdir]
        exact NormedSpace.normalize_eq_self_of_norm_eq_one (L.outgoing.ray_unit _ hq)
  have hrayS : C.incoming.ray q = L.incoming.ray (q, 0) := by
    rw [C.incoming_ray q hqC, halignS]
    obtain ⟨a, ha, hdir⟩ := H.incoming_direction e (q, 0) hq
    calc
      _ = NormedSpace.normalize (-deriv (edgePoint d e) 1) := by
        simp only [NormedSpace.normalize, norm_neg, smul_neg]
      _ = NormedSpace.normalize (a • (-deriv (edgePoint d e) 1)) :=
        (NormedSpace.normalize_smul_of_pos ha _).symm
      _ = L.incoming.ray (q, 0) := by
        rw [← hdir]
        exact NormedSpace.normalize_eq_self_of_norm_eq_one (L.incoming.ray_unit _ hq)
  have heq_unstable : L.unstableCoordinate (q, 0) = C.unstableCoordinate q := by
    obtain ⟨_, t, γ, _, hγ, hγzero, hγlimit, hγray, _, _, hγavoid⟩ := L.unstable_hit _ hq
    obtain ⟨_, u, η, _, hη, hηzero, hηlimit, hηray, _, _, hηavoid⟩ := hhit.1
    rw [hfield q] at hη
    have hc := SeparatrixGap.saddleHalfOrbitComparison isOpen_univ hsmooth
      (globalRoute L.outgoing) (q, 0) hq 1 (Or.inl rfl)
      (by simpa using L.outgoing_rate_pos _ hq) γ η
      (hγ.mono (by intro t ht; simpa using ht))
      (hη.mono (by intro t ht; simpa using ht))
      (by simp) (by simp)
      (by simpa using hγlimit) (by simpa [globalRoute, heqU] using hηlimit)
      (by simpa using hγray) (by simpa [globalRoute, heqU, hrayU] using hηray)
    exact SeparatrixGap.signedEndpoint_eq_of_halfOrbitComparison K 1 one_ne_zero
      γ η _ _ huK huCK hγzero
      (by simpa only [K, SeparatrixGap.SignedSection.shorten, hparam] using hηzero)
      (fun t ht hm ↦ hγavoid t (by simpa using ht) (hK hm))
      (fun t ht hm ↦ hηavoid t (by simpa using ht) (hKC hm)) hc
  have heq_stable : L.stableCoordinate (q, 0) = C.stableCoordinate q := by
    obtain ⟨_, t, γ, _, hγ, hγzero, hγlimit, hγray, _, _, hγavoid⟩ := L.stable_hit _ hq
    obtain ⟨_, u, η, _, hη, hηzero, hηlimit, hηray, _, _, hηavoid⟩ := hhit.2
    rw [hfield q] at hη
    have hc := SeparatrixGap.saddleHalfOrbitComparison isOpen_univ hsmooth
      (globalRoute L.incoming) (q, 0) hq (-1) (Or.inr rfl)
      (by simpa using L.incoming_rate_neg _ hq) γ η
      (hγ.mono (by intro t ht; simpa using ht))
      (hη.mono (by intro t ht; simpa using ht))
      (by simp) (by simp)
      (by simpa only [neg_one_mul, Function.comp_def] using
        hγlimit.comp tendsto_neg_atBot_atTop)
      (by simpa only [neg_one_mul, Function.comp_def, heqS] using
        hηlimit.comp tendsto_neg_atBot_atTop)
      (by simpa only [neg_one_mul, Function.comp_def] using
        hγray.comp tendsto_neg_atBot_atTop)
      (by simpa only [neg_one_mul, Function.comp_def, heqS, hrayS] using
        hηray.comp tendsto_neg_atBot_atTop)
    exact SeparatrixGap.signedEndpoint_eq_of_halfOrbitComparison K (-1) (by norm_num)
      γ η _ _ hvK hvCK hγzero
      (by simpa only [K, SeparatrixGap.SignedSection.shorten, hparam] using hηzero)
      (fun t ht hm ↦ hγavoid t (by simpa using ht) (hK hm))
      (fun t ht hm ↦ hηavoid t (by simpa using ht) (hKC hm)) hc
  exact congrArg₂ (fun a b : ℝ ↦ a - b) heq_unstable heq_stable

end Hilbert16.HostSectionGaps
