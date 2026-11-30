/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import LeanPool.Hilbert16.Proof.Geometry.NominalSupportSeed
public import LeanPool.Hilbert16.Proof.Geometry.NominalSupportPreparation
public import LeanPool.Hilbert16.Proof.Geometry.HostSectionParameterRestriction
public import LeanPool.Hilbert16.Topology.FiniteCompactTube

/-! # Uniform moving corner boxes from strict nominal margins

Source: §2.4, lines 253–280, compact parameter restriction in the cyclic
neighborhood construction. The analytic charts and regular tubes are supplied.
-/

@[expose] public section

noncomputable section
open Set
open scoped ContDiff
namespace Hilbert16.HostCyclicPassage
open HostSourceFamily
open Hilbert16Target (Plane)

/-- Strict nominal corner margins imply uniform moving-box containment after
restricting parameters, and give the required open sectors.

Source: §2.4, lines 253–280, finite compact-neighborhood step. Proof: on each open
chart product, joint continuity makes the preimage of the interior of the corner
support relatively open. The closed coordinate rectangle is compact and its nominal
image lies in this interior. Apply finiteCompactTube to obtain one open parameter
neighborhood for all rectangles. Restrict the existing host data and augmented tubes
to it, retaining all physical sections, cuts and actual orbit witnesses. The positive
quadrant image is open by the chart homeomorphism, and excludes the vertex by
injectivity and positivity of both coordinates. Open ambient neighborhoods can be
taken to be the whole plane, since separation is imposed on the compact supports.
The nominal tube targets survive restriction because their inverse maps preserve the
parameter and the common neighborhood contains zero. -/
theorem NominalSupportSeed.toPreparation
    {s : ℕ} {d : HostSourceFamily.Data s} {T : ℝ} {D₀ : HostSectionGaps.Data d T}
    (G : NominalSupportSeed D₀) : Nonempty (NominalSupportPreparation D₀) := by
  let box : Edge s → Set (ℝ × ℝ) := fun k ↦
    Ioo (-3 * G.u k) (3 * G.u k) ×ˢ Ioo (-3 * G.v k) (3 * G.v k)
  let closedBox : Edge s → Set (ℝ × ℝ) := fun k ↦
    Icc (0 : ℝ) (2 * G.u k) ×ˢ Icc (0 : ℝ) (2 * G.v k)
  let quadrant : Edge s → Set (ℝ × ℝ) := fun k ↦
    Ioo (0 : ℝ) (2 * G.u k) ×ˢ Ioo (0 : ℝ) (2 * G.v k)
  have hbox (k) : IsOpen (box k) := isOpen_Ioo.prod isOpen_Ioo
  have hcbox (k) : IsCompact (closedBox k) := isCompact_Icc.prod isCompact_Icc
  have hcb (k) : closedBox k ⊆ box k := by
    intro z hz
    have hu := (G.charts k).1
    have hv := (G.charts k).2.1
    rcases hz with ⟨hx, hy⟩
    constructor <;> constructor <;> dsimp only [box] at * <;>
      linarith [hx.1, hx.2, hy.1, hy.2]
  have hqc (k) : quadrant k ⊆ closedBox k :=
    Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self
  let O : Edge s → Set (Parameters s × (ℝ × ℝ)) := fun k ↦
    (G.D.parameters ×ˢ box k) ∩
      (fun z : Parameters s × (ℝ × ℝ) ↦ G.H k z.1 z.2) ⁻¹' interior (G.K.corner k)
  have hO (k) : IsOpen (O k) :=
    (G.charts k).2.2.2.2.1.continuousOn.isOpen_inter_preimage
      (G.parameters_open.prod (hbox k)) isOpen_interior
  have hbase (k) (z) (hz : z ∈ closedBox k) : ((0 : Parameters s), z) ∈ O k :=
    ⟨⟨G.zero_mem, hcb k hz⟩, G.nominal_box_interior k ⟨z, hz, rfl⟩⟩
  obtain ⟨W, V, hW, h0, hsub, hWV⟩ := finiteCompactTube (0 : Parameters s)
    G.D.parameters G.parameters_open G.zero_mem closedBox hcbox O hO hbase
  have hmoving (k) (p) (hp : p ∈ W) : G.H k p '' closedBox k ⊆ G.K.corner k := by
    rintro _ ⟨z, hz, rfl⟩
    have hmem : (p, z) ∈ O k := (hWV k).2.2 ⟨hp, (hWV k).2.1 hz⟩
    exact interior_subset hmem.2
  let D' := G.D.restrictParameters W hW h0 hsub
  let N' : Neighborhoods D' := {
    incoming := fun _ ↦ univ
    corner := fun _ ↦ univ
    outgoing := fun _ ↦ univ
    incoming_open := fun _ ↦ isOpen_univ
    corner_open := fun _ ↦ isOpen_univ
    outgoing_open := fun _ ↦ isOpen_univ
    vertex_mem := fun _ ↦ mem_univ _
    incoming_reference := fun _ _ _ ↦ mem_univ _
    outgoing_reference := fun _ _ _ ↦ mem_univ _
    corner_incoming_reference := fun _ _ _ ↦ mem_univ _
    corner_outgoing_reference := fun _ _ _ ↦ mem_univ _
    sector := fun p k ↦ G.H k p '' quadrant k
    sector_open := fun p hp k ↦ (G.H k p).isOpen_image_of_subset_source
      (isOpen_Ioo.prod isOpen_Ioo)
      ((hqc k).trans ((hcb k).trans ((G.charts k).2.2.2.1 p (hsub hp)).1))
    sector_sub := fun _ _ _ ↦ subset_univ _
    sector_avoids_vertex := by
      intro p hp k
      rintro ⟨z, hz, heq⟩
      have hu := (G.charts k).1
      have hv := (G.charts k).2.1
      have hchart := (G.charts k).2.2.2.1 p (hsub hp)
      have hzsrc := hchart.1 (hcb k (hqc k hz))
      have hzerosrc : (0 : ℝ × ℝ) ∈ (G.H k p).source := by
        apply hchart.1
        change (-3 * G.u k < 0 ∧ 0 < 3 * G.u k) ∧
          (-3 * G.v k < 0 ∧ 0 < 3 * G.v k)
        constructor <;> constructor <;> linarith
      have heq0 : z = 0 := (G.H k p).injOn hzsrc hzerosrc (heq.trans hchart.2.symm)
      have hpositive : 0 < z.1 := hz.1.1
      simp [heq0] at hpositive }
  let K' : CompactSupports D' := {
    incoming := G.K.incoming
    corner := G.K.corner
    outgoing := G.K.outgoing
    incoming_compact := G.K.incoming_compact
    corner_compact := G.K.corner_compact
    outgoing_compact := G.K.outgoing_compact
    vertex_mem := G.K.vertex_mem
    incoming_reference := G.K.incoming_reference
    outgoing_reference := G.K.outgoing_reference
    corner_incoming_reference := G.K.corner_incoming_reference
    corner_outgoing_reference := G.K.corner_outgoing_reference }
  let tube' := fun e ↦
    (G.tube e).restrOpen (Prod.fst ⁻¹' W) (hW.preimage continuous_fst)
  refine ⟨{
    D := D', N := N', buffer := G.buffer, K := K', H := G.H
    u := G.u, v := G.v, speed := G.speed, A := G.A, B := G.B
    tube := tube', lo := G.lo, hi := G.hi, width := G.width
    parameters_sub := hsub.trans G.parameters_sub
    parameters_open := hW, zero_mem := h0, position := G.position
    sections := fun k ↦ ⟨(G.sections k).1, (G.sections k).2.1,
      (G.sections k).2.2.1, fun p hp ↦ (G.sections k).2.2.2 p (hsub hp)⟩
    buffer_pos := G.buffer_pos, buffer_width := G.buffer_width, widths := G.widths
    support_sub := fun _ ↦ ⟨subset_univ _, subset_univ _, subset_univ _⟩
    corner_corner := G.corner_corner, incoming_incoming := G.incoming_incoming
    outgoing_outgoing := G.outgoing_outgoing, incoming_corner := G.incoming_corner
    outgoing_corner := G.outgoing_corner, incoming_outgoing := G.incoming_outgoing
    corner_patch := G.corner_patch, incoming_patch := G.incoming_patch
    outgoing_patch := G.outgoing_patch
    charts := ?_, tubes := ?_ }⟩
  · intro k
    obtain ⟨hu, hv, hs, hdomain, hH, hHi, hA, hB, hfield, hinface, houtface, hquad⟩ :=
      G.charts k
    exact ⟨hu, hv, hs,
      fun p hp ↦ ⟨(hdomain p (hsub hp)).1, (hdomain p (hsub hp)).2,
        hmoving k p hp, rfl⟩,
      hH.mono (Set.prod_mono hsub Subset.rfl),
      hHi.mono (fun z hz ↦ ⟨hsub hz.1, hz.2⟩),
      hA.mono (Set.prod_mono hsub Subset.rfl),
      hB.mono (Set.prod_mono hsub Subset.rfl),
      fun p hp ↦ hfield p (hsub hp), hinface, houtface, hquad⟩
  · intro e
    obtain ⟨hl, hh, hw, hsource, ht, hti, hforward, hback, hbase, hstart, hode⟩ :=
      G.tubes e
    have hsource' : (tube' e).source =
        W ×ˢ (Ioo (G.lo e) (G.hi e) ×ˢ Ioo (-G.width e) (G.width e)) := by
      change (G.tube e).source ∩ (Prod.fst ⁻¹' W) = _
      rw [hsource]
      ext z
      constructor
      · exact fun hz ↦ ⟨hz.2, hz.1.2⟩
      · exact fun hz ↦ ⟨⟨hsub hz.1, hz.2⟩, hz.1⟩
    refine ⟨hl, hh, hw, hsource', ht.mono inter_subset_left,
      hti.mono inter_subset_left, fun z hz ↦ hforward z hz.1,
      fun z hz ↦ hback z hz.1, ?_,
      fun p hp r hr ↦ hstart p (hsub hp) r hr,
      fun p hp t ht r hr ↦ hode p (hsub hp) t ht r hr⟩
    intro z hz
    have hzT := hbase z hz
    change (0, z) ∈ (G.tube e).target ∩
      (G.tube e).symm ⁻¹' (Prod.fst ⁻¹' W)
    exact ⟨hzT, by change ((G.tube e).symm (0, z)).1 ∈ W; rw [hback _ hzT]; exact h0⟩

end Hilbert16.HostCyclicPassage
