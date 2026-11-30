/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import LeanPool.Hilbert16.Proof.Geometry.HostCyclicPassage
public import LeanPool.Hilbert16.Proof.Geometry.OutgoingTubeTransport
public import LeanPool.Hilbert16.Proof.Geometry.OutgoingFaceTubeBranch
public import LeanPool.Hilbert16.Proof.Geometry.OutgoingFaceTubeOrientation

/-! # The regular outgoing germ on the original outer face

Source: manuscript §2.4, lines 253–280; corrected forward draft Lemma 2.3 (published as Lemma 7.1).
This result uses just one supplied corner and its outgoing regular tube.
-/

@[expose] public section

noncomputable section
open Set
open scoped ContDiff
namespace Hilbert16.HostCyclicPassage
open HostSourceFamily HostSectionGaps
open Hilbert16Target (Plane)

/-- The original outer unstable face has a smooth centered passage to the physical
section, with positive nominal slope and actual supported trajectories.

Source: manuscript §2.4, lines 253–280; PROOF_ROUTE Section 2 items 4–5.
DAG: G11_OutgoingFaceRegularGerm.

Proof: The nominal outer-face center equals the specified outgoing edge cut.
The positive source edge speed gives a finite positive trajectory from that cut
to sectionPosition, whose closed image lies in the open N.outgoing by
N.outgoing_reference. Apply localPassage with the supplied moving face and fixed
physical section, restricting its regular domain to N.outgoing. Transversality
of the face follows from v*B>0 and invertibility of the smooth chart derivative;
the physical section is transverse by LocalData. Restrict the signed input and
parameter neighborhoods so all these regular trajectories stay in N.outgoing.

Continue the zero input backward on the positive unstable chart axis. Its scalar
speed is bounded below by speed times its coordinate, so it exists for all
negative time and converges exponentially to the vertex. The derivative of H
identifies its normalized limiting ray. The nominal cut and ODE uniqueness
identify that ray with the prescribed outgoing ray; continuity preserves the
sign on a smaller parameter neighborhood. The compact nominal axis segment is
the prescribed local edge arc, which lies in the section-avoiding local branch
ball. Restrict parameters to retain that containment. The regular tube clock
increases at unit speed, and every point of the entire retained section has
clock zero, since hwidth puts the entire section inside the tube slice. Thus the continued
  half-orbit has no additional section hit.
Compare it with LocalData's unstable half-orbit using saddleHalfOrbitComparison,
in the globally smooth polynomial field domain. The no-additional-hit facts
force their section endpoints to agree. Injectivity of the signed section
identifies the uncentered zero output with unstableCoordinate.

At nominal parameters the regular inverse preserves the strict source domain:
the scalar cofactor identities underlying nominalDomainInvariance preserve
strict factor signs in either time direction. Near the outer cut the incident
boundary factor vanishes on the unstable axis and has nonzero transverse
coordinate derivative. The positive quadrant inclusion fixes its negative
side to be exactly the positive first-coordinate side. Hence the inverse
regular passage sends small positive physical section coordinates to positive
face coordinates. Its nonzero scalar derivative is therefore positive, and
so is the forward derivative. Subtract the smooth stableCoordinate from the
uncentered output. This preserves the spatial derivative, gives zero output
equal to gap, and expresses every endpoint in centeredParametrization. Shrink
once more to keep outputs in centeredInterval. No internal face or intermediate
seam is asserted here. -/
theorem outgoingFaceRegularGerm {s : ℕ} {d : HostSourceFamily.Data s} {T : ℝ}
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
    (hhits : ContDiffOn ℝ ∞ (D.localData k).stableCoordinate D.parameters ∧
      ContDiffOn ℝ ∞ (D.localData k).unstableCoordinate D.parameters)
    (hinward : ∃ a : ℝ, 0 < a ∧ ∀ x ∈ Ioo 0 a,
      finTwoArrowEquiv ℝ ((D.localData k).crossSection.parametrization x) ∈
        ChebyshevData.domain s) :
    ∃ (U : Set (Parameters s)) (r : ℝ) (g : Parameters s → ℝ → ℝ),
      IsOpen U ∧ (0 : Parameters s) ∈ U ∧ U ⊆ D.parameters ∧ 0 < r ∧
      ContDiffOn ℝ ∞ (fun z : Parameters s × ℝ ↦ g z.1 z.2)
        (U ×ˢ Ioo (-r) r) ∧
      (∀ p ∈ U, g p 0 = gap D p k) ∧ 0 < deriv (g 0) 0 ∧
      ∀ p ∈ U, ∀ y ∈ Ioo (-r) r,
        g p y ∈ centeredInterval D p k ∧
        ∃ (L : ℝ) (path : ℝ → Plane), 0 < L ∧
          IsIntegralCurveOn path (fun _ ↦ parameterField d T p) (Icc 0 L) ∧
          path 0 = H k p (y, v k) ∧
          path L = centeredParametrization D p k (g p y) ∧
          ∀ t ∈ Icc 0 L, path t ∈ N.outgoing k := by
  have hchartCopy := hchart
  obtain ⟨hu, hv, _, _, hHs, _, _, _, _, _, hface, _⟩ := hchartCopy
  have hf : ContDiffOn ℝ ∞
      (fun z : Parameters s × ℝ ↦ H k z.1 (z.2, v k))
      (D.parameters ×ˢ Ioo (-u k) (u k)) := by
    apply hHs.comp (contDiffOn_fst.prodMk (contDiffOn_snd.prodMk contDiffOn_const))
    intro z hz
    exact ⟨hz.1, ⟨by linarith [hz.2.1], by linarith [hz.2.2]⟩,
      ⟨by linarith, by linarith⟩⟩
  obtain ⟨U, r, hU, h0U, hUD, hr, hc, _, hpaths⟩ :=
    outgoingTubeTransport hT D N k (tube k) (lo k) (hi k) (width k) htube
      (fun z : Parameters s × ℝ ↦ H k z.1 (z.2, v k)) (u k) hu hf hface
  obtain ⟨V, hV, h0V, _, hbranch⟩ :=
    outgoingFaceTubeBranch hT D N H u v speed A B tube lo hi width k
      hchart htube hclock hwidth
  have hpos := outgoingFaceTubeOrientation hT D N H u v speed A B tube lo hi width k
    hchart htube hinward
  let g : Parameters s → ℝ → ℝ := fun p y ↦
    ((tube k).symm (p, H k p (y, v k))).2.2 - (D.localData k).stableCoordinate p
  refine ⟨U ∩ V, r, g, hU.inter hV, ⟨h0U, h0V⟩,
    (fun p hp ↦ hUD hp.1), hr, ?_, ?_, ?_, ?_⟩
  · have hsubset : (U ∩ V) ×ˢ Ioo (-r) r ⊆ U ×ˢ Ioo (-r) r :=
      Set.prod_mono inter_subset_left Subset.rfl
    exact (hc.mono hsubset).sub
      (hhits.1.comp (s := (U ∩ V) ×ˢ Ioo (-r) r) contDiffOn_fst (fun _ hz ↦ hUD hz.1.1))
  · intro p hp
    change ((tube k).symm (p, H k p (0, v k))).2.2 - _ = _
    rw [hbranch p hp.2]
    rfl
  · simpa only [g, deriv_sub_const] using hpos
  · intro p hp y hy
    obtain ⟨hrange, L, path, hL, hode, hstart, hend, hsupport⟩ := hpaths p hp.1 y hy
    refine ⟨?_, L, path, hL, hode, hstart, ?_, hsupport⟩
    · change -(D.localData k).crossSection.radius - (D.localData k).stableCoordinate p <
          ((tube k).symm (p, H k p (y, v k))).2.2 - (D.localData k).stableCoordinate p ∧
        ((tube k).symm (p, H k p (y, v k))).2.2 - (D.localData k).stableCoordinate p <
          (D.localData k).crossSection.radius - (D.localData k).stableCoordinate p
      exact ⟨sub_lt_sub_right hrange.1 _, sub_lt_sub_right hrange.2 _⟩
    · simpa only [centeredParametrization, movingCenter, g, add_sub_cancel] using hend

end Hilbert16.HostCyclicPassage
