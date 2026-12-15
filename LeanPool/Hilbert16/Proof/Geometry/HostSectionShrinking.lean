/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import LeanPool.Hilbert16.Proof.Geometry.HostSectionGaps
public import LeanPool.Hilbert16.Proof.Geometry.SignedSectionRestriction
public import LeanPool.Hilbert16.Proof.Geometry.BranchSeedPassageRestriction

/-! # Shrinking signed host sections while retaining actual branch hits

Source: §2.4, lines 269–280, final section restriction in the cyclic neighborhood
construction. The original trajectories and all their route choices are retained.
-/

@[expose] public section

noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace Hilbert16.SeparatrixGap
open Hilbert16Target (Plane)

variable {Q : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q]
variable {U : Set Q} {V : Q → Plane → Plane}

/-- Restrict parameters and the section, retaining both complete half-orbit witnesses.
Source: §2.4. The smaller section image inherits the absence of other intersections. -/
def LocalData.shrinkSection (D : LocalData U V) (W : Set Q)
    (hW : IsOpen W) (h0 : (0 : Q) ∈ W) (hsub : W ⊆ U)
    (r : ℝ) (hr : 0 < r) (hle : r ≤ D.crossSection.radius)
    (hhits : ∀ p ∈ W, D.stableCoordinate p ∈ Ioo (-r) r ∧
      D.unstableCoordinate p ∈ Ioo (-r) r) : LocalData W V := by
  let R := D.crossSection.shorten r hr hle
  have hRS : R.image ⊆ D.crossSection.image :=
    SignedSection.image_subset_of_radius_le hle rfl
  have hinterval : Ioo (-r) r ⊆ Ioo (-D.crossSection.radius) D.crossSection.radius :=
    Ioo_subset_Ioo (neg_le_neg hle) hle
  refine {
    parameters_open := hW, zero_mem := h0
    domain := D.domain, domain_open := D.domain_open, field_smooth := D.field_smooth
    crossSection := R
    section_in_domain := fun p hp x hx ↦ D.section_in_domain p (hsub hp) x (hinterval hx)
    transverse := fun p hp x hx ↦ D.transverse p (hsub hp) x (hinterval hx)
    outgoing := D.outgoing.restrictSection hsub hRS
    incoming := D.incoming.restrictSection hsub hRS
    outgoing_rate_pos := fun p hp ↦ D.outgoing_rate_pos p (hsub hp)
    incoming_rate_neg := fun p hp ↦ D.incoming_rate_neg p (hsub hp)
    unstableCoordinate := D.unstableCoordinate, stableCoordinate := D.stableCoordinate
    unstable_zero := D.unstable_zero, stable_zero := D.stable_zero
    unstable_hit := ?_, stable_hit := ?_ }
  · intro p hp
    obtain ⟨_, t, γ, ht, hode, hstart, hlim, hray, hball, hcorr, havoid⟩ :=
      D.unstable_hit p (hsub hp)
    exact ⟨(hhits p hp).2, t, γ, ht, hode, hstart, hlim, hray, hball, hcorr,
      fun a ha hh ↦ havoid a ha (hRS hh)⟩
  · intro p hp
    obtain ⟨_, t, γ, ht, hode, hstart, hlim, hray, hball, hcorr, havoid⟩ :=
      D.stable_hit p (hsub hp)
    exact ⟨(hhits p hp).1, t, γ, ht, hode, hstart, hlim, hray, hball, hcorr,
      fun a ha hh ↦ havoid a ha (hRS hh)⟩

end Hilbert16.SeparatrixGap

namespace Hilbert16.HostSectionGaps
open HostSourceFamily

/-- Shrink every physical section on a common parameter neighborhood, preserving cuts,
section positions, hit coordinates, branch labels and corridors. Source: §2.4. -/
def Data.shrinkSections {s : ℕ} {d : HostSourceFamily.Data s} {T : ℝ}
    (D : Data d T) (W : Set (Parameters s)) (hW : IsOpen W)
    (h0 : (0 : Parameters s) ∈ W) (hsub : W ⊆ D.parameters)
    (r : Edge s → ℝ) (hr : ∀ k, 0 < r k)
    (hle : ∀ k, r k ≤ (D.localData k).crossSection.radius)
    (hhits : ∀ k p, p ∈ W →
      (D.localData k).stableCoordinate p ∈ Ioo (-r k) (r k) ∧
      (D.localData k).unstableCoordinate p ∈ Ioo (-r k) (r k)) : Data d T where
  parameters := W
  localData := fun k ↦ (D.localData k).shrinkSection W hW h0 hsub (r k) (hr k) (hle k)
    (hhits k)
  sectionPosition := D.sectionPosition
  sectionPosition_mem := D.sectionPosition_mem
  section_origin := D.section_origin
  outgoingCut := D.outgoingCut
  outgoingCut_mem := D.outgoingCut_mem
  incomingCut := D.incomingCut
  incomingCut_mem := D.incomingCut_mem
  outgoing_local_arc := D.outgoing_local_arc
  incoming_local_arc := D.incoming_local_arc
  outgoing_corridor_arc := D.outgoing_corridor_arc
  incoming_corridor_arc := D.incoming_corridor_arc
  outgoing_endpoint := fun k p hp ↦ D.outgoing_endpoint k p (hsub hp)
  incoming_endpoint := fun k p hp ↦ D.incoming_endpoint k p (hsub hp)
  outgoing_direction := fun k p hp ↦ D.outgoing_direction k p (hsub hp)
  incoming_direction := fun k p hp ↦ D.incoming_direction k p (hsub hp)

/-- Any prescribed positive section radii contain all hit coordinates on one open
parameter neighborhood of zero.

Source: §2.4, lines 269–280, finite shrinking step. Proof: continuity at zero and the
zero base coordinates give each of the finitely many interval conditions eventually.
Intersect these neighborhoods with the original open parameter neighborhood and take
an open neighborhood inside that intersection. -/
theorem Data.exists_hitNeighborhood {s : ℕ} {d : HostSourceFamily.Data s} {T : ℝ}
    (D : Data d T)
    (hhits : ∀ k, ContinuousOn (D.localData k).stableCoordinate D.parameters ∧
      ContinuousOn (D.localData k).unstableCoordinate D.parameters)
    (r : Edge s → ℝ) (hr : ∀ k, 0 < r k) :
    ∃ W : Set (Parameters s), IsOpen W ∧ (0 : Parameters s) ∈ W ∧
      W ⊆ D.parameters ∧ ∀ k p, p ∈ W →
        (D.localData k).stableCoordinate p ∈ Ioo (-r k) (r k) ∧
        (D.localData k).unstableCoordinate p ∈ Ioo (-r k) (r k) := by
  have hU := (D.localData (last s)).parameters_open.mem_nhds
    (D.localData (last s)).zero_mem
  have hevent : ∀ k, ∀ᶠ p in 𝓝 (0 : Parameters s),
      (D.localData k).stableCoordinate p ∈ Ioo (-r k) (r k) ∧
      (D.localData k).unstableCoordinate p ∈ Ioo (-r k) (r k) := by
    intro k
    have hs := ((hhits k).1.continuousAt hU).eventually
      (isOpen_Ioo.mem_nhds (by simpa only [(D.localData k).stable_zero] using
        (show (0 : ℝ) ∈ Ioo (-r k) (r k) from ⟨neg_neg_of_pos (hr k), hr k⟩)))
    have hu := ((hhits k).2.continuousAt hU).eventually
      (isOpen_Ioo.mem_nhds (by simpa only [(D.localData k).unstable_zero] using
        (show (0 : ℝ) ∈ Ioo (-r k) (r k) from ⟨neg_neg_of_pos (hr k), hr k⟩)))
    exact hs.and hu
  have hall := (Filter.eventually_all.mpr hevent).and hU
  obtain ⟨W, hWsub, hW, h0⟩ := mem_nhds_iff.mp hall
  exact ⟨W, hW, h0, fun p hp ↦ (hWsub hp).2,
    fun k p hp ↦ (hWsub hp).1 k⟩

end Hilbert16.HostSectionGaps
