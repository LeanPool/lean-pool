/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import LeanPool.Hilbert16.Proof.Geometry.HostCyclicPassage

/-! # Incoming chart geometry on supplied open supports

Source: manuscript §2.4, corrected forward draft Lemma 2.3 (published as Lemma 7.1). This
retains the supplied
charts, sections, and tubes; it does not select replacement compact supports.
The following lemmas adapt the corresponding nominal-support proofs to open supports.
-/

@[expose] public section

noncomputable section
open Set
open scoped ContDiff
namespace Hilbert16.HostCyclicPassage.OpenIncoming
open HostSourceFamily
open Hilbert16Target (Plane)

/-- Geometric input for incoming regular transport. Every field is supplied geometry;
no transport, centering, or orientation conclusion is included. -/
structure Geometry {s : ℕ} {d : HostSourceFamily.Data s} {T : ℝ}
    (D : HostSectionGaps.Data d T) where
  /-- Local geometric data of the nominal supports. -/
  N : Neighborhoods D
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
  widths : ∀ e, (D.localData e).crossSection.radius < width e
  charts : ∀ k, 0 < u k ∧ 0 < v k ∧ 0 < speed k ∧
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
        (finTwoArrowEquiv ℝ) '' (H k 0 ''
          (Ioo (0 : ℝ) (2 * u k) ×ˢ Ioo (0 : ℝ) (2 * v k))) ⊆ ChebyshevData.domain s
  tubes : ∀ e, lo e < 0 ∧ 0 < hi e ∧ 0 < width e ∧
        (tube e).source =
          D.parameters ×ˢ (Ioo (lo e) (hi e) ×ˢ Ioo (-width e) (width e)) ∧
        ContDiffOn ℝ ∞ (tube e) (tube e).source ∧
        ContDiffOn ℝ ∞ (tube e).symm (tube e).target ∧
        (∀ z ∈ (tube e).source, (tube e z).1 = z.1) ∧
        (∀ z ∈ (tube e).target, ((tube e).symm z).1 = z.1) ∧
        D.parameters ×ˢ (N.outgoing e ∪ N.incoming (ChebyshevGeometry.next e)) ⊆
          (tube e).target ∧
        (∀ p ∈ D.parameters, ∀ r ∈ Ioo (-width e) (width e),
          (tube e (p, (0, r))).2 = (D.localData e).crossSection.parametrization r) ∧
        (∀ p ∈ D.parameters, ∀ t ∈ Ioo (lo e) (hi e),
          ∀ r ∈ Ioo (-width e) (width e),
            HasDerivAt (fun a ↦ (tube e (p, (a, r))).2)
              (parameterField d T p (tube e (p, (t, r))).2) t)

variable {s : ℕ} {d : HostSourceFamily.Data s} {T : ℝ} {D₀ : HostSectionGaps.Data d T}

/-- The supplied section data, without any restriction or replacement. -/
abbrev Geometry.D (_G : Geometry D₀) := D₀

/-- The supplied parameter set is open. -/
theorem Geometry.parameters_open (G : Geometry D₀) : IsOpen G.D.parameters :=
  (G.D.localData (last s)).parameters_open

/-- The nominal parameter belongs to the supplied parameter set. -/
theorem Geometry.zero_mem (G : Geometry D₀) : (0 : Parameters s) ∈ G.D.parameters :=
  (G.D.localData (last s)).zero_mem

/-- The closed reference incoming leg lies in the open incoming support. -/
theorem Geometry.incoming_interior (G : Geometry D₀) (k : Edge s) :
    ∀ t ∈ Icc (G.D.sectionPosition (previous k)) (G.D.incomingCut (previous k)),
      HostSectionGaps.edgePoint d (previous k) t ∈ interior (G.N.incoming k) := by
  rw [(G.N.incoming_open k).interior_eq]
  exact G.N.incoming_reference k

end Hilbert16.HostCyclicPassage.OpenIncoming
