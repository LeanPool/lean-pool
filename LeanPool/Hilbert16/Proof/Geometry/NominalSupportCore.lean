/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import LeanPool.Hilbert16.Proof.Geometry.CyclicCompactSupports
public import Mathlib.Topology.OpenPartialHomeomorph.Defs

/-! # Cyclic geometry before adding support interior margins

Source: §2.4, lines 253–280; PROOF_ROUTE Section 2 items 4–5.
This intermediate package has all the geometry required by NominalSupportGeometry,
except that the reference arcs need only belong to the compact supports. A separate
finite compact enlargement supplies their interior margins without changing any
charts, sections, cuts, parameters or tubes.
-/

@[expose] public section

noncomputable section
open Set
open scoped ContDiff
namespace Hilbert16.HostCyclicPassage
open HostSourceFamily
open Hilbert16Target (Plane)

/-- Source geometry with separated compact cores. No actual perturbed transition is
assumed, and no reference arc is yet required to lie in a support interior.
Source: §2.4, expanded neighborhood preparation before compact enlargement. -/
structure NominalSupportCore {s : ℕ} {d : HostSourceFamily.Data s} {T : ℝ}
    (D₀ : HostSectionGaps.Data d T) where
  /-- Section and gap data for the selected family. -/
  D : HostSectionGaps.Data d T
  /-- Local geometric data of the nominal supports. -/
  N : Neighborhoods D
  /-- Positive margin between the chosen section patch and its boundary. -/
  buffer : ℝ
  /-- Quantitative bound used by the accompanying estimates. -/
  K : CompactSupports D
  /-- Parameter-dependent local coordinate homeomorphism. -/
  H : Edge s → Parameters s → OpenPartialHomeomorph (ℝ × ℝ) Plane
  /-- First coordinate radius of the local saddle box. -/
  u : Edge s → ℝ
  /-- Second coordinate radius of the local saddle box. -/
  v : Edge s → ℝ
  /-- Positive scalar speed used to parameterize the local field. -/
  speed : Edge s → ℝ
  /-- Stable coordinate rate in the factorized saddle field. -/
  A : Edge s → Parameters s → (ℝ × ℝ) → ℝ
  /-- Unstable coordinate rate in the factorized saddle field. -/
  B : Edge s → Parameters s → (ℝ × ℝ) → ℝ
  /-- Regular-flow tube chart along the selected edge. -/
  tube : Edge s → OpenPartialHomeomorph
    (Parameters s × (ℝ × ℝ)) (Parameters s × Plane)
  /-- Lower time bound for the regular-flow tube. -/
  lo : Edge s → ℝ
  /-- Upper time bound for the regular-flow tube. -/
  hi : Edge s → ℝ
  /-- Transverse width of the regular-flow tube. -/
  width : Edge s → ℝ
  parameters_sub : D.parameters ⊆ D₀.parameters
  parameters_open : IsOpen D.parameters
  zero_mem : (0 : Parameters s) ∈ D.parameters
  position : D.sectionPosition = D₀.sectionPosition
  sections : ∀ k,
    (D.localData k).crossSection.radius ≤ (D₀.localData k).crossSection.radius ∧
    (D.localData k).crossSection.parametrization =
      (D₀.localData k).crossSection.parametrization ∧
    (D.localData k).crossSection.coordinate = (D₀.localData k).crossSection.coordinate ∧
    ∀ p ∈ D.parameters,
      (D.localData k).stableCoordinate p = (D₀.localData k).stableCoordinate p ∧
      (D.localData k).unstableCoordinate p = (D₀.localData k).unstableCoordinate p
  buffer_pos : 0 < buffer
  radius_buffer : (D.localData (last s)).crossSection.radius < buffer
  buffer_width : buffer < width (last s)
  widths : ∀ k, (D.localData k).crossSection.radius < width k ∧
    width k < (D₀.localData k).crossSection.radius
  support_sub : ∀ k, K.incoming k ⊆ N.incoming k ∧ K.corner k ⊆ N.corner k ∧
    K.outgoing k ⊆ N.outgoing k
  corner_corner : ∀ k l, k ≠ l → Disjoint (K.corner k) (K.corner l)
  incoming_incoming : ∀ k l, k ≠ l → Disjoint (K.incoming k) (K.incoming l)
  outgoing_outgoing : ∀ k l, k ≠ l → Disjoint (K.outgoing k) (K.outgoing l)
  incoming_corner : ∀ k l, k ≠ l → Disjoint (K.incoming k) (K.corner l)
  outgoing_corner : ∀ k l, k ≠ l → Disjoint (K.outgoing k) (K.corner l)
  incoming_outgoing : ∀ k l, k ≠ ChebyshevGeometry.next l →
    Disjoint (K.incoming k) (K.outgoing l)
  corner_patch : ∀ k, Disjoint (K.corner k)
    ((D.localData (last s)).crossSection.parametrization '' Icc (-buffer) buffer)
  incoming_patch : ∀ k, k ≠ ChebyshevGeometry.next (last s) → Disjoint (K.incoming k)
    ((D.localData (last s)).crossSection.parametrization '' Icc (-buffer) buffer)
  outgoing_patch : ∀ k, k ≠ last s → Disjoint (K.outgoing k)
    ((D.localData (last s)).crossSection.parametrization '' Icc (-buffer) buffer)
  charts : ∀ k, 0 < u k ∧ 0 < v k ∧ 0 < speed k ∧
        (∀ p ∈ D.parameters, (Ioo (-3 * u k) (3 * u k) ×ˢ Ioo (-3 * v k) (3 * v k)) ⊆ (H k
          p).source ∧
          H k p 0 = HostSectionGaps.vertexPoint d k ∧
          H k p '' (Icc (0 : ℝ) (2 * u k) ×ˢ Icc (0 : ℝ) (2 * v k)) ⊆ K.corner k ∧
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
        (finTwoArrowEquiv ℝ) '' (H k 0 ''
          (Ioo (0 : ℝ) (2 * u k) ×ˢ Ioo (0 : ℝ) (2 * v k))) ⊆ ChebyshevData.domain s
  tubes : ∀ e, lo e < 0 ∧ 0 < hi e ∧ 0 < width e ∧
        (tube e).source =
          D.parameters ×ˢ (Ioo (lo e) (hi e) ×ˢ Ioo (-width e) (width e)) ∧
        ContDiffOn ℝ ∞ (tube e) (tube e).source ∧
        ContDiffOn ℝ ∞ (tube e).symm (tube e).target ∧
        (∀ z ∈ (tube e).source, (tube e z).1 = z.1) ∧
        (∀ z ∈ (tube e).target, ((tube e).symm z).1 = z.1) ∧
        (∀ z ∈ K.outgoing e ∪ K.incoming (ChebyshevGeometry.next e),
          ((0 : Parameters s), z) ∈ (tube e).target) ∧
        (∀ p ∈ D.parameters, ∀ r ∈ Ioo (-width e) (width e),
          (tube e (p, (0, r))).2 = (D.localData e).crossSection.parametrization r) ∧
        (∀ p ∈ D.parameters, ∀ t ∈ Ioo (lo e) (hi e),
          ∀ r ∈ Ioo (-width e) (width e),
            HasDerivAt (fun a ↦ (tube e (p, (a, r))).2)
              (parameterField d T p (tube e (p, (t, r))).2) t)

end Hilbert16.HostCyclicPassage
