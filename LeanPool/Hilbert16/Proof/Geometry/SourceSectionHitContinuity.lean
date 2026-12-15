/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import LeanPool.Hilbert16.Proof.Geometry.HostSectionGaps
public import LeanPool.Hilbert16.Proof.Geometry.SourceWholeSectionBranchHits
public import LeanPool.Hilbert16.Proof.Geometry.HostSourceSmoothness
public import LeanPool.Hilbert16.Proof.Geometry.SaddleHalfOrbitComparison
public import LeanPool.Hilbert16.Proof.Geometry.FirstHitEndpoint

/-!
# Continuity of the supplied source section hits at zero splitting

Source: `literature/source/Hilbert16_PowerLowerBound_Proof.tex`, §2.3, lines 217–250;
`coord/PROOF_ROUTE.md`, Section 2, item 3. DAG node: `G08_SourceSectionHitContinuity`.

The statement retains the original `HostSectionGaps.Data`, its section intervals and its
total hit-coordinate functions. Only the splitting vector varies; the last saddle-ratio
parameter is fixed at zero. The natural-language proof uses the open stage 1 obligation
`G08_SourceWholeSectionBranchHits`, which in turn uses `G08_SourceSectionBoundaryIsolation`.
Neither construction is asserted to have been proved by this stage 2 module.
-/

@[expose] public section

noncomputable section

namespace Hilbert16.HostSectionGaps

open HostSourceFamily

/-- Both supplied hit coordinates are continuous at zero on the fixed-ratio parameter slice.

Source: §2.3, lines 217–250; DAG `G08_SourceSectionHitContinuity`. This is the
source-specific continuity input for comparing an arbitrary supplied gap with the
smooth Melnikov selectors. It applies to `T = 0` as well as positive `T`.

Proof using the recorded DAG dependencies:
1. Apply `G08_SourceWholeSectionBranchHits` to `d`, `T`, `hT`, `H` and `e`. It gives
   an open neighborhood W of zero in `Edge s → ℝ`, smooth scalar coordinates u,v
   on W with u(0)=v(0)=0, and physical half-orbits alpha(q), beta(q). Their endpoints
   have coordinates u(q),v(q) in the original section S of `H.localData e`.
   The curves have the same equilibrium and normalized-ray limits as the H routes
   and avoid the entire original S.image at strict negative and positive times,
   respectively. Also `(q,0)` belongs to H.parameters for q in W. This construction
   is the open proof dependency; no continuity of the original H selectors is used.
2. Set `V q z = parameterField d T (q,0) z`. Reindex the outgoing and incoming H
   routes by the smooth map `q ↦ (q,0)` on the open preimage of H.parameters and
   enlarge their field domain to univ. Compose their equilibrium, ray and rate maps
   with this parameter map; keep their balls, corridors, sections and flight windows.
   Their parameter regularity and algebraic saddle conditions restrict along the map,
   while containment in univ is automatic. The theorem `parameterField_contDiff`,
   composed with `(q,z) ↦ ((q,0),z)`, gives global joint smoothness of V. The original
   hit witnesses still solve the identical physical ODE and retain their asymptotic
   limits and section avoidance. No coordinate function changes in this operation.
3. Fix q in W and unpack the original unstable hit witness with endpoint coordinate
   s = `(H.localData e).unstableCoordinate (q,0)`. Apply `saddleHalfOrbitComparison`
   to its curve and alpha(q), using the reindexed outgoing route and sign +1.
   The positive route rate supplies the signed-rate condition. Both curves lie in
   univ, and `H.outgoing_endpoint` identifies their equilibrium limits; their unit
   rays also agree by the construction in step 1. One endpoint therefore occurs on
   the other backward half-orbit. Both endpoints lie in S's original interval and
   both curves avoid S at all strict negative times. Apply
   `signedEndpoint_eq_of_halfOrbitComparison` to S to obtain s=u(q). This comparison
   uses the whole original section and needs no membership in a shorter interval.
4. Repeat with the original stable witness, beta(q), and sign -1. The negative
   incoming rate becomes a positive signed rate. Compose the equilibrium and ray
   limits at plus infinity with time negation to give the required limits at minus
   infinity. `H.incoming_endpoint` identifies the equilibrium. Avoidance at positive
   physical times and the same endpoint lemma give
   `(H.localData e).stableCoordinate (q,0) = v(q)`.
5. The two coordinate equalities hold throughout the open W containing zero, hence
   are equalities of germs at zero. Smoothness of u and v on W gives continuity at
   zero. Transfer continuity through these germ equalities using
   `ContinuousAt.congr_of_eventuallyEq`. The conclusion concerns the original total
   functions; their arbitrary values outside the parameter neighborhood have no
   effect. No continuity assumption on H or compactness of its open section is added.
-/
theorem source_section_hit_continuity {s : ℕ} (d : HostSourceFamily.Data s)
    (T : ℝ) (hT : 0 ≤ T) (H : Data d T) (e : Edge s) :
    ContinuousAt (fun q : Edge s → ℝ ↦ (H.localData e).unstableCoordinate (q, 0)) 0 ∧
      ContinuousAt (fun q : Edge s → ℝ ↦ (H.localData e).stableCoordinate (q, 0)) 0 :=
    open Set Filter in by
  let L := H.localData e
  obtain ⟨W, hW, h0, hparam, u, v, α, β, hu, hv, _, _, hbranches⟩ :=
    source_whole_section_branch_hits d T hT H e
  -- The comparison can use the original parameter space, evaluated at (q, 0).
  -- Only its field domain needs enlargement; the source field is globally smooth.
  let globalRoute (B : SeparatrixGap.BranchRoute H.parameters (parameterField d T)
      L.domain L.crossSection) :
      SeparatrixGap.BranchRoute H.parameters (parameterField d T) univ L.crossSection :=
    { B with
      ball_in_domain := by intros; trivial
      corridor_in_domain := by intros; trivial }
  have hsmooth := (parameterField_contDiff d T).contDiffOn (s := Set.univ)
  have heq : ∀ᶠ q in nhds (0 : Edge s → ℝ),
      L.unstableCoordinate (q, 0) = u q ∧ L.stableCoordinate (q, 0) = v q := by
    filter_upwards [hW.mem_nhds h0] with q hqW
    have hq := hparam q hqW
    obtain ⟨huS, hvS, hα, hαzero, hαlimit, hαray, hαavoid,
      hβ, hβzero, hβlimit, hβray, hβavoid⟩ := hbranches q hqW
    have heqU : vertexPoint d e = L.outgoing.equilibrium (q, 0) :=
      (H.outgoing_endpoint e _ hq).symm
    have heqS : vertexPoint d (ChebyshevGeometry.next e) =
        L.incoming.equilibrium (q, 0) := (H.incoming_endpoint e _ hq).symm
    constructor
    · obtain ⟨hs, t, γ, _, hγ, hγzero, hγlimit, hγray, _, _, hγavoid⟩ :=
        L.unstable_hit _ hq
      have hc := SeparatrixGap.saddleHalfOrbitComparison isOpen_univ hsmooth
        (globalRoute L.outgoing) (q, 0) hq 1 (Or.inl rfl)
        (by simpa using L.outgoing_rate_pos _ hq) γ (α q)
        (hγ.mono (by intro t ht; simpa using ht))
        (hα.mono (by intro t ht; simpa using ht))
        (by simp) (by simp)
        (by simpa using hγlimit) (by simpa [globalRoute, heqU] using hαlimit)
        (by simpa using hγray) (by simpa [globalRoute, heqU] using hαray)
      exact SeparatrixGap.signedEndpoint_eq_of_halfOrbitComparison L.crossSection
        1 one_ne_zero γ (α q) _ _ hs huS hγzero hαzero
        (fun t ht ↦ hγavoid t (by simpa using ht))
        (fun t ht ↦ hαavoid t (by simpa using ht)) hc
    · obtain ⟨hs, t, γ, _, hγ, hγzero, hγlimit, hγray, _, _, hγavoid⟩ :=
        L.stable_hit _ hq
      have hc := SeparatrixGap.saddleHalfOrbitComparison isOpen_univ hsmooth
        (globalRoute L.incoming) (q, 0) hq (-1) (Or.inr rfl)
        (by simpa using L.incoming_rate_neg _ hq) γ (β q)
        (hγ.mono (by intro t ht; simpa using ht))
        (hβ.mono (by intro t ht; simpa using ht))
        (by simp) (by simp)
        (by simpa only [neg_one_mul, Function.comp_def] using
          hγlimit.comp tendsto_neg_atBot_atTop)
        (by simpa only [neg_one_mul, Function.comp_def, heqS] using
          hβlimit.comp tendsto_neg_atBot_atTop)
        (by simpa only [neg_one_mul, Function.comp_def] using
          hγray.comp tendsto_neg_atBot_atTop)
        (by simpa only [neg_one_mul, Function.comp_def, heqS] using
          hβray.comp tendsto_neg_atBot_atTop)
      exact SeparatrixGap.signedEndpoint_eq_of_halfOrbitComparison L.crossSection
        (-1) (by norm_num) γ (β q) _ _ hs hvS hγzero hβzero
        (fun t ht ↦ hγavoid t (by simpa using ht))
        (fun t ht ↦ hβavoid t (by simpa using ht)) hc
  exact ⟨(hu.continuousOn.continuousAt (hW.mem_nhds h0)).congr_of_eventuallyEq
      (heq.mono fun _ h ↦ h.1),
    (hv.continuousOn.continuousAt (hW.mem_nhds h0)).congr_of_eventuallyEq
      (heq.mono fun _ h ↦ h.2)⟩

end Hilbert16.HostSectionGaps
