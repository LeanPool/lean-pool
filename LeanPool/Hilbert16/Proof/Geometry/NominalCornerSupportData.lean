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

/-! # Nominal corner data before adjoining regular edge tubes

Source: §2.4, lines 253–280; PROOF_ROUTE Section 2 items 4–5.
This package isolates oriented charts, recut reference arcs and separated corner supports.
Complete regular edge tubes are adjoined by a separately proved construction.
-/

@[expose] public section

noncomputable section
open Set
open scoped ContDiff
namespace Hilbert16.HostCyclicPassage
open HostSourceFamily
open Hilbert16Target (Plane)

/-- Exact nominal corner charts and compact supports, with regular supports equal to
closed source arcs. Source: §2.4, lines 253–280. This data contains no regular tube and
no existence assumption; the tubes are supplied by the proved regular-edge construction.
DAG: D_NominalCornerSupportData. -/
structure NominalCornerSupportData {s : ℕ} {d : HostSourceFamily.Data s} {T : ℝ}
    (D₀ : HostSectionGaps.Data d T) where
  /-- Section and gap data for the selected family. -/
  D : HostSectionGaps.Data d T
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
  corner_corner : ∀ k l, k ≠ l → Disjoint (K.corner k) (K.corner l)
  incoming_incoming : ∀ k l, k ≠ l → Disjoint (K.incoming k) (K.incoming l)
  outgoing_outgoing : ∀ k l, k ≠ l → Disjoint (K.outgoing k) (K.outgoing l)
  incoming_corner : ∀ k l, k ≠ l → Disjoint (K.incoming k) (K.corner l)
  outgoing_corner : ∀ k l, k ≠ l → Disjoint (K.outgoing k) (K.corner l)
  incoming_outgoing : ∀ k l, k ≠ ChebyshevGeometry.next l →
    Disjoint (K.incoming k) (K.outgoing l)
  charts : ∀ k, 0 < u k ∧ 0 < v k ∧ 0 < speed k ∧
        (∀ p ∈ D.parameters,
          (Ioo (-3 * u k) (3 * u k) ×ˢ Ioo (-3 * v k) (3 * v k)) ⊆ (H k p).source ∧
          H k p 0 = HostSectionGaps.vertexPoint d k) ∧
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
  nominal_box_subset : ∀ k,
    H k 0 '' (Icc (0 : ℝ) (2 * u k) ×ˢ Icc (0 : ℝ) (2 * v k)) ⊆ K.corner k
  incoming_eq : ∀ k, K.incoming k = HostSectionGaps.edgePoint d (previous k) ''
    Icc (D.sectionPosition (previous k)) (D.incomingCut (previous k))
  outgoing_eq : ∀ k, K.outgoing k = HostSectionGaps.edgePoint d k ''
    Icc (D.outgoingCut k) (D.sectionPosition k)

end Hilbert16.HostCyclicPassage
