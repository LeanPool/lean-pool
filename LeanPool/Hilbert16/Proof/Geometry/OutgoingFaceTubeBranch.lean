/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import LeanPool.Hilbert16.Proof.Geometry.HostCyclicPassage
public import LeanPool.Hilbert16.Proof.Geometry.OutgoingFaceAxisTail
public import LeanPool.Hilbert16.Proof.Geometry.OutgoingTubeTransport
public import LeanPool.Hilbert16.Proof.Geometry.HostSourceSmoothness
public import LeanPool.Hilbert16.Proof.Geometry.SaddleHalfOrbitComparison
public import LeanPool.Hilbert16.Proof.Geometry.FirstHitEndpoint
public import LeanPool.Hilbert16.Proof.Analysis.HalfOrbitGluing

/-! # The moving outgoing branch in tube coordinates
Source: manuscript §2.4, lines 253–280; corrected forward draft Lemma 2.3 (published as Lemma 7.1).
-/

@[expose] public section

noncomputable section
open Set
open scoped ContDiff
namespace Hilbert16.HostCyclicPassage
open HostSourceFamily HostSectionGaps
open Hilbert16Target (Plane)

/-- The inverse tube coordinate of the moving unstable axis is the specified
unstable section hit on one parameter neighborhood.

Source: manuscript §2.4, lines 253–280; PROOF_ROUTE Section 2 items 4–5.
DAG: G11_OutgoingFaceTubeBranch.

Proof to be formalized: apply outgoingTubeTransport to the smooth moving outer
face. This supplies positive finite supported trajectories, expressed in the
inverse tube's transverse coordinate. Continue the zero face input backward
inside the chart on its positive unstable axis. The scalar equation is v'=v B;
on the compact chart axis B is bounded above and below by positive constants.
Its reciprocal-time integral diverges at zero, giving a half-orbit tending to
the vertex as time tends to minus infinity. Its normalized tangent tends to the
positive image of the vertical tangent under the chart derivative at the vertex.
The nominal axis through the prescribed outgoing cut is the source edge, by ODE
uniqueness. The sign of its limiting ray agrees with outgoing.ray at zero and
hence nearby, by continuity and nonvanishing of both eigenvectors for the simple
positive eigenvalue. At zero the whole axis from vertex to cut lies in the
section-avoiding outgoing local ball by outgoing_local_arc. Compactness, including
the vertex, keeps this axis in that ball for nearby parameters. The local segment
therefore avoids the section. On the regular segment hclock makes the tube time
strictly increasing up to zero. The hwidth premise and the tube's time-zero slice
put every point of the retained section at clock zero, so this regular segment
has no earlier section hit either. Concatenate the axis half-orbit with the
supported finite trajectory. Apply saddleHalfOrbitComparison in the global smooth
polynomial field domain to compare with LocalData.unstable_hit. Their common
limiting ray makes the two half-orbits time translates. Neither can have an
earlier section hit, so their endpoints agree. Injectivity of the retained signed
section identifies the transverse tube coordinate with unstableCoordinate.
Intersect the finitely many parameter neighborhoods used above. -/
theorem outgoingFaceTubeBranch {s : ℕ} {d : HostSourceFamily.Data s} {T : ℝ}
    (hT : 0 < T) (D : HostSectionGaps.Data d T) (N : Neighborhoods D)
    (H : Edge s → Parameters s → OpenPartialHomeomorph (ℝ × ℝ) Plane)
    (u v speed : Edge s → ℝ) (A B : Edge s → Parameters s → (ℝ × ℝ) → ℝ)
    (tube : Edge s → OpenPartialHomeomorph
      (Parameters s × (ℝ × ℝ)) (Parameters s × Plane))
    (lo hi width : Edge s → ℝ) (k : Edge s)
    (hchart : 0 < u k ∧ 0 < v k ∧ 0 < speed k ∧
        (∀ p ∈ D.parameters,
          (Ioo (-3 * u k) (3 * u k) ×ˢ Ioo (-3 * v k) (3 * v k)) ⊆ (H k p).source ∧
          H k p 0 = HostSectionGaps.vertexPoint d k ∧
          H k p '' (Icc (0 : ℝ) (2 * u k) ×ˢ Icc (0 : ℝ) (2 * v k)) ⊆ N.corner k ∧
          N.sector p k = H k p '' (Ioo (0 : ℝ) (2 * u k) ×ˢ Ioo (0 : ℝ) (2 * v k))) ∧
        ContDiffOn ℝ ∞ (fun z : Parameters s × (ℝ × ℝ) ↦ H k z.1 z.2)
          (D.parameters ×ˢ (Ioo (-3 * u k) (3 * u k) ×ˢ Ioo (-3 * v k) (3 * v k))) ∧
        ContDiffOn ℝ ∞ (fun z : Parameters s × Plane ↦ (H k z.1).symm z.2)
          {z | z.1 ∈ D.parameters ∧
            z.2 ∈ H k z.1 '' (Ioo (-3 * u k) (3 * u k) ×ˢ Ioo (-3 * v k) (3 * v k))} ∧
        ContDiffOn ℝ ∞ (fun z : Parameters s × (ℝ × ℝ) ↦ A k z.1 z.2)
          (D.parameters ×ˢ (Ioo (-3 * u k) (3 * u k) ×ˢ Ioo (-3 * v k) (3 * v k))) ∧
        ContDiffOn ℝ ∞ (fun z : Parameters s × (ℝ × ℝ) ↦ B k z.1 z.2)
          (D.parameters ×ˢ (Ioo (-3 * u k) (3 * u k) ×ˢ Ioo (-3 * v k) (3 * v k))) ∧
        (∀ p ∈ D.parameters,
          A k p 0 / B k p 0 = perturbedRatio d p.2 k ∧
          ∀ z ∈ (Ioo (-3 * u k) (3 * u k) ×ˢ Ioo (-3 * v k) (3 * v k)),
            speed k ≤ A k p z ∧ speed k ≤ B k p z ∧
            fderiv ℝ (H k p) z (-z.1 * A k p z, z.2 * B k p z) =
              parameterField d T p (H k p z)) ∧
        H k 0 (u k, 0) =
          HostSectionGaps.edgePoint d (previous k) (D.incomingCut (previous k)) ∧
        H k 0 (0, v k) = HostSectionGaps.edgePoint d k (D.outgoingCut k) ∧
        (finTwoArrowEquiv ℝ) ''
          (H k 0 '' (Ioo (0 : ℝ) (2 * u k) ×ˢ Ioo (0 : ℝ) (2 * v k))) ⊆
            ChebyshevData.domain s)
    (htube : lo k < 0 ∧ 0 < hi k ∧ 0 < width k ∧
        (tube k).source =
          D.parameters ×ˢ (Ioo (lo k) (hi k) ×ˢ Ioo (-width k) (width k)) ∧
        ContDiffOn ℝ ∞ (tube k) (tube k).source ∧
        ContDiffOn ℝ ∞ (tube k).symm (tube k).target ∧
        (∀ z ∈ (tube k).source, (tube k z).1 = z.1) ∧
        (∀ z ∈ (tube k).target, ((tube k).symm z).1 = z.1) ∧
        D.parameters ×ˢ (N.outgoing k ∪ N.incoming (ChebyshevGeometry.next k)) ⊆
          (tube k).target ∧
        (∀ p ∈ D.parameters, ∀ r ∈ Ioo (-width k) (width k),
          (tube k (p, (0, r))).2 = (D.localData k).crossSection.parametrization r) ∧
        (∀ p ∈ D.parameters, ∀ t ∈ Ioo (lo k) (hi k),
          ∀ r ∈ Ioo (-width k) (width k),
            HasDerivAt (fun a ↦ (tube k (p, (a, r))).2)
              (parameterField d T p (tube k (p, (t, r))).2) t))
    (hclock : ∀ p ∈ D.parameters, ∀ L : ℝ, 0 < L → ∀ path : ℝ → Plane,
        IsIntegralCurveOn path (fun _ ↦ parameterField d T p) (Icc 0 L) →
        (∀ t ∈ Icc 0 L, path t ∈ N.outgoing k ∪ N.incoming (ChebyshevGeometry.next k)) →
        ∀ t ∈ Icc 0 L,
          ((tube k).symm (p, path t)).2.1 = ((tube k).symm (p, path 0)).2.1 + t ∧
          ((tube k).symm (p, path t)).2.2 = ((tube k).symm (p, path 0)).2.2)
    (hwidth : (D.localData k).crossSection.radius < width k)
    : ∃ U : Set (Parameters s),
      IsOpen U ∧ (0 : Parameters s) ∈ U ∧ U ⊆ D.parameters ∧
      ∀ p ∈ U, ((tube k).symm (p, H k p (0, v k))).2.2 =
        (D.localData k).unstableCoordinate p := by
  classical
  obtain ⟨hu, hv, hs, hbox, hH, hHi, hA, hB, hfield, _, hcut, _⟩ := hchart
  obtain ⟨Wa, hWa, h0Wa, hWaD, htail⟩ := outgoingFaceAxisTail hT D k
    (H k) (u k) (v k) (speed k) (A k) (B k) hu hv hs
    (fun p hp ↦ ⟨(hbox p hp).1, (hbox p hp).2.1⟩)
    hH hHi hA hB (fun p hp ↦ (hfield p hp).2) hcut
  let f : Parameters s × ℝ → Plane := fun z ↦ H k z.1 (0, v k)
  have hf : ContDiffOn ℝ ∞ f (D.parameters ×ˢ Ioo (-1 : ℝ) 1) := by
    apply hH.comp (contDiffOn_fst.prodMk contDiffOn_const)
    intro z hz
    exact ⟨hz.1, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  obtain ⟨Wt, r, hWt, h0Wt, hWtD, hr, _, _, htransport⟩ :=
    outgoingTubeTransport hT D N k (tube k) (lo k) (hi k) (width k)
      htube f 1 zero_lt_one hf hcut
  refine ⟨Wa ∩ Wt, hWa.inter hWt, ⟨h0Wa, h0Wt⟩,
    fun p hp ↦ hWaD hp.1, ?_⟩
  intro p hp
  have hpD := hWaD hp.1
  let S := (D.localData k).crossSection
  let x := ((tube k).symm (p, H k p (0, v k))).2.2
  obtain ⟨hx, L, α, hL, hα, hα0, hαL, hαsupport⟩ :=
    htransport p hp.2 0 ⟨neg_neg_of_pos hr, hr⟩
  obtain ⟨β, hβ, hβ0, hβlim, hβray, hβavoid⟩ := htail p hp.1
  obtain ⟨hl, hh, _, hsource, _, _, hparam, _, _, hsection, _⟩ := htube
  -- Every point of the entire retained section has tube clock zero.
  have section_clock (z : Plane) (hz : z ∈ S.image) :
      ((tube k).symm (p, z)).2.1 = 0 := by
    obtain ⟨b, hb, rfl⟩ := hz
    have hbw : b ∈ Ioo (-width k) (width k) :=
      ⟨(neg_lt_neg hwidth).trans hb.1, hb.2.trans hwidth⟩
    have hmem : (p, (0, b)) ∈ (tube k).source := by
      rw [hsource]
      exact ⟨hpD, ⟨hl, hh⟩, hbw⟩
    have he : tube k (p, (0, b)) = (p, S.parametrization b) :=
      Prod.ext (hparam _ hmem) (hsection p hpD b hbw)
    have hinv := (tube k).left_inv hmem
    rw [he] at hinv
    exact congrArg (fun z ↦ z.2.1) hinv
  have hclockα := hclock p hpD L hL α hα
    (fun t ht ↦ Or.inl (hαsupport t ht))
  have hαavoid : ∀ t ∈ Ico 0 L, α t ∉ S.image := by
    intro t ht hhit
    have htclock := (hclockα t ⟨ht.1, ht.2.le⟩).1
    have hLclock := (hclockα L ⟨hL.le, le_rfl⟩).1
    have hLmem : α L ∈ S.image := ⟨x, hx, hαL.symm⟩
    rw [section_clock (α t) hhit] at htclock
    rw [section_clock (α L) hLmem] at hLclock
    linarith [ht.2]
  obtain ⟨δ, hδ, hδleft, hδright⟩ := halfOrbitGluing
    (fun _ ↦ parameterField d T p) 0 L hL.le β α hβ hα (hβ0.trans hα0.symm)
  let γ : ℝ → Plane := fun t ↦ δ (t + L)
  have hγ : IsIntegralCurveOn γ (fun _ ↦ parameterField d T p) (Iic 0) := by
    apply (hδ.comp_add L).mono
    intro t ht
    rw [mem_vadd_set_iff_neg_vadd_mem]
    change -(-L) + t ≤ L
    linarith [show t ≤ 0 from ht]
  have hγ0 : γ 0 = S.parametrization x := by
    change δ (0 + L) = _
    rw [zero_add, hδright ⟨hL.le, le_rfl⟩]
    exact hαL
  have hγevent : Filter.EventuallyEq Filter.atBot γ (fun t ↦ β (t + L)) := by
    filter_upwards [Filter.eventually_le_atBot (-L)] with t ht
    exact hδleft (show t + L ≤ 0 by linarith)
  have htime : Filter.Tendsto (fun t : ℝ ↦ t + L) Filter.atBot Filter.atBot :=
    Filter.tendsto_atBot_add_const_right Filter.atBot L Filter.tendsto_id
  have hγlim : Filter.Tendsto γ Filter.atBot
      (nhds ((D.localData k).outgoing.equilibrium p)) :=
    (hβlim.comp htime).congr' hγevent.symm
  have hγray : Filter.Tendsto
      (fun t ↦ ‖γ t - (D.localData k).outgoing.equilibrium p‖⁻¹ •
        (γ t - (D.localData k).outgoing.equilibrium p)) Filter.atBot
      (nhds ((D.localData k).outgoing.ray p)) := by
    apply (hβray.comp htime).congr'
    filter_upwards [hγevent] with t ht
    simp only [Function.comp_def, ht]
  have hγavoid : ∀ t < 0, γ t ∉ S.image := by
    intro t ht
    change δ (t + L) ∉ S.image
    by_cases htL : t + L ≤ 0
    · rw [hδleft htL]
      exact hβavoid _ htL
    · have hleft : 0 ≤ t + L := (lt_of_not_ge htL).le
      have hright : t + L < L := by linarith
      rw [hδright ⟨hleft, hright.le⟩]
      exact hαavoid _ ⟨hleft, hright⟩
  obtain ⟨hy, R, η, _, hη, hη0, hηlim, hηray, _, _, hηavoid⟩ :=
    (D.localData k).unstable_hit p hpD
  -- The finite leg is supported by N; use the global polynomial field domain.
  let route : SeparatrixGap.BranchRoute D.parameters (parameterField d T) univ S := {
    (D.localData k).outgoing with
    ball_in_domain := fun _ _ _ _ ↦ mem_univ _
    corridor_in_domain := fun _ _ _ _ ↦ mem_univ _ }
  have hcompare := SeparatrixGap.saddleHalfOrbitComparison isOpen_univ
    (parameterField_contDiff d T).contDiffOn route p hpD 1 (Or.inl rfl)
    (by simpa only [one_mul] using (D.localData k).outgoing_rate_pos p hpD) γ η
    (by simpa only [one_mul, Set.Iic] using hγ)
    (by simpa only [one_mul, Set.Iic] using hη)
    (by simp) (by simp)
    (by simpa only [one_mul] using hγlim)
    (by simpa only [one_mul] using hηlim)
    (by simpa only [one_mul] using hγray)
    (by simpa only [one_mul] using hηray)
  exact SeparatrixGap.signedEndpoint_eq_of_halfOrbitComparison S 1 one_ne_zero γ η
    x ((D.localData k).unstableCoordinate p) hx hy hγ0 hη0
    (fun t ht ↦ hγavoid t (by simpa only [one_mul] using ht))
    (fun t ht ↦ hηavoid t (by simpa only [one_mul] using ht)) hcompare

end Hilbert16.HostCyclicPassage
