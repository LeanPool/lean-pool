/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import LeanPool.Hilbert16.Proof.Geometry.SourceEdgeSaddleData
public import LeanPool.Hilbert16.Proof.Geometry.VaryingRateLocalData
public import LeanPool.Hilbert16.Proof.Geometry.SeparatrixRestriction
public import LeanPool.Hilbert16.Proof.Analysis.EmbeddedArcCoordinate

/-! Assembly of source-compatible section data from the varying-rate local constructor.
Source: §2.3, lines 239–250, and §2.4, lines 269–280;
PROOF_ROUTE Section 2, items 3–5. DAG node G11D_SourceSectionLocalData. -/

@[expose] public section

noncomputable section
namespace Hilbert16.HostSectionGaps
open Set HostSourceFamily
open scoped ContDiff

/-- Assemble smooth local section data on a common source parameter neighborhood.
Source: §2.3, lines 239–250; §2.4, lines 269–280. This is the remaining construction
step of G11D_SmoothSourceSectionHits. It does not assert zero-slice or choice independence;
those follow separately from actual orbit comparison.

Proof to be formalized:
1. Let U be the open strip |p.2| < δ. Positivity of δ puts zero in U. For each edge
use A.orbit_exists at tau=0, centered at position e, as the reference orbit gamma.
Apply varyingRateLocalData with domain univ, the exact parameterField, endpoints
edgePoint d e 0 and edgePoint d e 1, rays outgoingRay and incomingRay, and rates
p ↦ deriv (A.speed e p.2) 0 and p ↦ deriv (A.speed e p.2) 1. Joint field smoothness,
fixed equilibria, opposite eigenvalues, and normalized tail limits are fields of A.
Continuity of the rates follows from A's smooth rate maps composed with Prod.snd.
The reference integral-curve and regularity hypotheses are the orbit_exists fields;
the section center and transverse determinant are the supplied hypotheses. No fixed
Jacobian across tau is required. Denote the output parameter neighborhood by W_e
and the output local datum by L_e. It retains the section functions and domain univ.

2. Convert its reference times Tminus,Tplus to spatial edge cuts. The closed edge
is a continuous injection on compact [0,1], so its inverse on its image is continuous.
Composing this inverse with gamma gives a continuous injective real function theta
with image (0,1), theta(0)=position e and limits 0 and 1 at negative and positive
infinity. A continuous injection from the real line is strictly monotone or strictly
antitone; the two limits exclude the latter. Thus theta is strictly increasing and
onto (0,1). Set l_e=theta(-Tminus) and u_e=theta(Tplus). The positive time windows give
0<l_e<position e<u_e<1. For any spatial parameter in (0,l_e], use surjectivity and
strict monotonicity to obtain its time t≤-Tminus; the constructor's backward ball
certificate proves outgoing_local_arc. The same argument for [u_e,1) proves the
incoming ball certificate. The preimages of [l_e,position e] and [position e,u_e]
are [-Tminus,0] and [0,Tplus], giving the two corridor fields. Endpoint labels use
A.edge_start and A.edge_finish. Direction fields use the positive inverse tangent
norms; A.edge_regular guarantees these norms are nonzero.

3. Intersect all the finitely many W_e to obtain W. This is open, contains zero,
and lies in U. Restrict every L_e with LocalData.restrict, preserving its domain,
section, reference balls, corridors, time windows, total coordinate maps and actual
hit witnesses. Assemble HostSectionGaps.Data with the supplied position, the spatial
cuts from step 2, and these restricted data. Restrict all four smooth maps by
ContDiffOn.mono. The unchanged section functions give all section equalities and
the radius inequality. The strip inclusion gives the bound on p.2.

4. The constructor says gamma meets its shortened section only at time zero.
Every z on the open edge is gamma(t) for some t by orbit_exists.range. If z is
also in that section, the constructor forces t=0, so z is its section origin.
Parameter restriction does not change this geometric property. This establishes
the final clause without selecting or differentiating any orbit for nonzero q.

All four spatial-arc certificates concern the reference edge only. Each edge may
have different cuts, local radii and crossing windows. There is no uniformity in T.
-/
theorem sourceSectionLocalData {s : ℕ} {d : HostSourceFamily.Data s} {T δ : ℝ}
    (A : SourceEdgeSaddleData.Data d T δ) (hδ : 0 < δ)
    (sections : Edge s → SeparatrixGap.SignedSection)
    (position : Edge s → ℝ) (hposition : ∀ e, position e ∈ Ioo (0 : ℝ) 1)
    (hcenter : ∀ e, (sections e).parametrization 0 = edgePoint d e (position e))
    (htransverse : ∀ e,
      (deriv (sections e).parametrization 0) 0 *
          parameterField d T 0 (edgePoint d e (position e)) 1 -
        (deriv (sections e).parametrization 0) 1 *
          parameterField d T 0 (edgePoint d e (position e)) 0 ≠ 0) :
    ∃ D : HostSectionGaps.Data d T,
      IsOpen D.parameters ∧ (0 : Parameters s) ∈ D.parameters ∧
      (∀ p ∈ D.parameters, |p.2| < δ) ∧
      D.sectionPosition = position ∧
      (∀ e, (D.localData e).domain = univ) ∧
      (∀ e, (D.localData e).crossSection.radius ≤ (sections e).radius ∧
        (D.localData e).crossSection.parametrization = (sections e).parametrization ∧
        (D.localData e).crossSection.coordinateDomain = (sections e).coordinateDomain ∧
        (D.localData e).crossSection.coordinate = (sections e).coordinate) ∧
      (∀ e, ContDiffOn ℝ ∞ (D.localData e).unstableCoordinate D.parameters ∧
        ContDiffOn ℝ ∞ (D.localData e).stableCoordinate D.parameters ∧
        ContDiffOn ℝ ∞ (D.localData e).unstableIntersection D.parameters ∧
        ContDiffOn ℝ ∞ (D.localData e).stableIntersection D.parameters) ∧
      (∀ e z, z ∈ edgePoint d e '' Ioo (0 : ℝ) 1 →
        z ∈ (D.localData e).crossSection.image →
        z = (D.localData e).crossSection.parametrization 0) := by
  classical
  have hzeroτ : |(0 : ℝ)| < δ := by simpa using hδ
  let U : Set (Parameters s) := {p | |p.2| < δ}
  have hU : IsOpen U := isOpen_lt continuous_snd.abs continuous_const
  have hzero : (0 : Parameters s) ∈ U := hzeroτ
  choose γ hγzero hγinj hγrange hγderiv hγregular hγback hγforward hγout hγin hγends
    using fun e ↦ A.orbit_exists e 0 hzeroτ (position e) (hposition e)
  have hlocal (e : Edge s) := SeparatrixGap.varyingRateLocalData
    U hU hzero univ isOpen_univ (parameterField d T) A.field_smooth.contDiffOn
    (edgePoint d e 0) (edgePoint d e 1) (A.endpoints_distinct e)
    (by simp)
    (by
      intro p hp
      rw [A.edge_start, A.edge_finish]
      exact ⟨A.vertex_zero p.1 p.2 hp e, A.vertex_zero p.1 p.2 hp _⟩)
    (SourceEdgeSaddleData.outgoingRay d e) (SourceEdgeSaddleData.incomingRay d e)
    ⟨A.outgoing_unit e, A.incoming_unit e⟩
    (fun p ↦ deriv (A.speed e p.2) 0) (fun p ↦ deriv (A.speed e p.2) 1)
    ((A.outgoing_rate_smooth e).continuousOn.comp continuous_snd.continuousOn
      (fun p hp ↦ abs_lt.mp hp))
    ((A.incoming_rate_smooth e).continuousOn.comp continuous_snd.continuousOn
      (fun p hp ↦ abs_lt.mp hp))
    (fun p hp ↦ ⟨A.outgoing_rate_pos e p.2 hp, A.incoming_rate_neg e p.2 hp⟩)
    (fun p hp ↦ ⟨A.outgoing_eigenvector e p.1 p.2 hp,
      A.incoming_eigenvector e p.1 p.2 hp⟩)
    (by
      intro p hp
      obtain ⟨r, v, hr, hv, he⟩ := A.outgoing_opposite e p.1 p.2 hp
      obtain ⟨k, w, hk, hw, hf⟩ := A.incoming_opposite e p.1 p.2 hp
      exact ⟨⟨r, v, mul_neg_of_pos_of_neg (A.outgoing_rate_pos e p.2 hp) hr, hv, he⟩,
        ⟨k, w, mul_neg_of_neg_of_pos (A.incoming_rate_neg e p.2 hp) hk, hw, hf⟩⟩)
    (γ e) (hγderiv e) (by simp) (hγregular e) (hγback e) (hγforward e)
    (hγout e) (hγin e) (sections e) ((hcenter e).trans (hγzero e).symm)
    (by simpa only [hγzero e] using htransverse e)
  choose W L hWU hdomain hradius hparam hcoordDomain hcoord hequilibrium hrays hrates
    href hunique hu hs hui hsi using hlocal
  choose tm tp htm htp hback hforward hcorrOut hcorrIn using href
  have hcoordinate (e : Edge s) := embeddedArcCoordinate (edgePoint d e)
    (fun r hr ↦ (A.edge_smooth e r hr).continuousAt.continuousWithinAt)
    (A.edge_injective e) (γ e) (continuous_iff_continuousAt.mpr
      (fun t ↦ (hγderiv e t).continuousAt)) (hγinj e) (hγrange e) (hγback e)
  choose θ hθcont hθmono hθrange hθeq using hcoordinate
  have hθmem (e : Edge s) (t : ℝ) : θ e t ∈ Ioo (0 : ℝ) 1 :=
    hθrange e ▸ mem_range_self t
  have hθzero (e : Edge s) : θ e 0 = position e :=
    A.edge_injective e (Ioo_subset_Icc_self (hθmem e 0))
      (Ioo_subset_Icc_self (hposition e)) ((hθeq e 0).trans (hγzero e))
  have htmpos (e : Edge s) : 0 < tm e := (L e).outgoing.timeMin_pos.trans (htm e).1
  have htppos (e : Edge s) : 0 < tp e := (L e).incoming.timeMin_pos.trans (htp e).1
  have hpreimage (e : Edge s) (r : ℝ) (hr : r ∈ Ioo (0 : ℝ) 1) :
      ∃ t, θ e t = r := by
    change r ∈ range (θ e)
    rw [hθrange e]
    exact hr
  let P := ⋂ e, W e
  have hP : IsOpen P := isOpen_iInter_of_finite (fun e ↦ (L e).parameters_open)
  have hzP : (0 : Parameters s) ∈ P := mem_iInter.mpr (fun e ↦ (L e).zero_mem)
  have hPW (e : Edge s) : P ⊆ W e := iInter_subset W e
  let D : HostSectionGaps.Data d T := {
    parameters := P
    localData := fun e ↦ (L e).restrict (hPW e) hP hzP
    sectionPosition := position
    sectionPosition_mem := hposition
    section_origin := fun e ↦ (congrFun (hparam e) 0).trans (hcenter e)
    outgoing_endpoint := fun e p hp ↦
      ((hequilibrium e p (hPW e hp)).1).trans (A.edge_start e)
    incoming_endpoint := fun e p hp ↦
      ((hequilibrium e p (hPW e hp)).2).trans (A.edge_finish e)
    outgoing_direction := by
      intro e p hp
      refine ⟨‖deriv (edgePoint d e) 0‖⁻¹,
        inv_pos.mpr (norm_pos_iff.mpr (A.edge_regular e 0 (by norm_num))), ?_⟩
      exact (hrays e p (hPW e hp)).1
    incoming_direction := by
      intro e p hp
      refine ⟨‖deriv (edgePoint d e) 1‖⁻¹,
        inv_pos.mpr (norm_pos_iff.mpr (A.edge_regular e 1 (by norm_num))), ?_⟩
      exact (hrays e p (hPW e hp)).2
    outgoingCut := fun e ↦ θ e (-tm e)
    outgoingCut_mem := fun e ↦ ⟨(hθmem e _).1,
      hθzero e ▸ hθmono e (neg_neg_of_pos (htmpos e))⟩
    incomingCut := fun e ↦ θ e (tp e)
    incomingCut_mem := fun e ↦ ⟨hθzero e ▸ hθmono e (htppos e), (hθmem e _).2⟩
    outgoing_local_arc := by
      intro e r hr
      obtain ⟨t, ht⟩ := hpreimage e r ⟨hr.1, hr.2.trans_lt (hθmem e _).2⟩
      rw [← ht, hθeq e, ← A.edge_start e]
      exact hback e t ((hθmono e).le_iff_le.mp (ht.symm ▸ hr.2))
    incoming_local_arc := by
      intro e r hr
      obtain ⟨t, ht⟩ := hpreimage e r ⟨(hθmem e _).1.trans_le hr.1, hr.2⟩
      rw [← ht, hθeq e, ← A.edge_finish e]
      exact hforward e t ((hθmono e).le_iff_le.mp (ht.symm ▸ hr.1))
    outgoing_corridor_arc := by
      intro e r hr
      obtain ⟨t, ht⟩ := hpreimage e r
        ⟨(hθmem e _).1.trans_le hr.1, hr.2.trans_lt (hposition e).2⟩
      rw [← ht, hθeq e]
      exact hcorrOut e t ⟨(hθmono e).le_iff_le.mp (ht.symm ▸ hr.1),
        (hθmono e).le_iff_le.mp (by rw [ht, hθzero]; exact hr.2)⟩
    incoming_corridor_arc := by
      intro e r hr
      obtain ⟨t, ht⟩ := hpreimage e r
        ⟨(hposition e).1.trans_le hr.1, hr.2.trans_lt (hθmem e _).2⟩
      rw [← ht, hθeq e]
      exact hcorrIn e t ⟨(hθmono e).le_iff_le.mp (by rw [ht, hθzero]; exact hr.1),
        (hθmono e).le_iff_le.mp (ht.symm ▸ hr.2)⟩ }
  refine ⟨D, hP, hzP, (fun p hp ↦ hWU (last s) (hPW (last s) hp)), rfl,
    hdomain, (fun e ↦ ⟨hradius e, hparam e, hcoordDomain e, hcoord e⟩),
    (fun e ↦ ⟨(hu e).mono (hPW e), (hs e).mono (hPW e),
      (hui e).mono (hPW e), (hsi e).mono (hPW e)⟩), ?_⟩
  intro e z hz hsection
  obtain ⟨t, rfl⟩ := (hγrange e).symm ▸ hz
  have ht := hunique e t hsection
  rw [ht, hγzero e]
  exact ((congrFun (hparam e) 0).trans (hcenter e)).symm

end Hilbert16.HostSectionGaps
