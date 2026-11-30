/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import LeanPool.Hilbert16.Proof.Geometry.SeparatrixCorridorEnlargement
public import LeanPool.Hilbert16.Proof.Geometry.SeparatrixRestriction
public import LeanPool.Hilbert16.Proof.Geometry.HostSectionGaps
public import LeanPool.Hilbert16.Proof.Geometry.HostSourceSmoothness
public import LeanPool.Hilbert16.Proof.Geometry.HostEdgeSpeed
public import Mathlib.Topology.Compactness.Compact

/-! # Recutting source edges while retaining their actual section hits

Source: §2.4, lines 269–280; PROOF_ROUTE Section 2 items 4–5.
-/

@[expose] public section

noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace Hilbert16.HostSectionGaps
open HostSourceFamily
open Hilbert16Target (Plane)

/-- Move the nominal cuts toward their respective saddles, in any prescribed parameter
neighborhood, retaining the original sections, hit coordinates and local balls.

Source: §2.4, lines 269–280, the omitted cyclic neighborhood construction.
DAG: G11B_HostSectionRecut.
Proof: each closed arc between the new cuts is compact and stays strictly inside its
source edge. The positive source edge speed and its nonzero tangent imply that the
nominal field has no zero there. The finite union of these arcs is compact. Joint
continuity and the compact product-neighborhood lemma give one parameter neighborhood
on which the field remains nonzero along the whole union. Intersect it with the original
parameters and the prescribed neighborhood. Enlarge each old compact corridor by its
new closed regular half-arc. These finite unions are compact and regular throughout the
smaller parameter neighborhood. Global polynomial smoothness allows the full field
domain. Corridor inclusion retains the original ODE witnesses and their time windows.
The new local tails are subsets of the old tails, so the same local balls still contain
them. All other fields of HostSectionGaps.Data follow from the retained local data. -/
theorem hostSectionRecut {s : ℕ} (d : HostSourceFamily.Data s) (T : ℝ) (hT : 0 ≤ T)
    (D₀ : HostSectionGaps.Data d T) (outCut inCut : Edge s → ℝ)
    (hout : ∀ e, outCut e ∈ Ioc (0 : ℝ) (D₀.outgoingCut e))
    (hin : ∀ e, inCut e ∈ Ico (D₀.incomingCut e) 1)
    (W : Set (Parameters s)) (hW : IsOpen W) (hW0 : (0 : Parameters s) ∈ W) :
    ∃ D : HostSectionGaps.Data d T,
      D.parameters ⊆ D₀.parameters ∩ W ∧ D.sectionPosition = D₀.sectionPosition ∧
      D.outgoingCut = outCut ∧ D.incomingCut = inCut ∧
      ∀ e, (D.localData e).crossSection = (D₀.localData e).crossSection ∧
        (D.localData e).stableCoordinate = (D₀.localData e).stableCoordinate ∧
        (D.localData e).unstableCoordinate = (D₀.localData e).unstableCoordinate ∧
        (D.localData e).outgoing.radius = (D₀.localData e).outgoing.radius ∧
        (D.localData e).incoming.radius = (D₀.localData e).incoming.radius ∧
        (D₀.localData e).outgoing.corridor ⊆ (D.localData e).outgoing.corridor ∧
        (D₀.localData e).incoming.corridor ⊆ (D.localData e).incoming.corridor := by
  let C := (ContinuousLinearEquiv.finTwoArrow ℝ ℝ).symm
  have hb (e : Edge s) :
      0 < outCut e ∧ outCut e < D₀.sectionPosition e ∧
        D₀.sectionPosition e < inCut e ∧ inCut e < 1 :=
    ⟨(hout e).1, (hout e).2.trans_lt (D₀.outgoingCut_mem e).2,
      (D₀.incomingCut_mem e).1.trans_le (hin e).1, (hin e).2⟩
  have hc (e : Edge s) : ContinuousOn (edgePoint d e) (Icc (0 : ℝ) 1) :=
    C.continuous.comp_continuousOn
      (fun r hr ↦ (d.labeling.geometry.edge_smooth e r hr).continuousAt.continuousWithinAt)
  have hnonzero (e : Edge s) (r : ℝ) (hr : r ∈ Ioo (0 : ℝ) 1) :
      parameterField d T 0 (edgePoint d e r) ≠ 0 := by
    obtain ⟨a, _, _, _, _, _, _, _, _, _, _, hapos, hspeed⟩ :=
      hostEdgeSpeed d T hT 0
        (by simpa [ratioRadius] using half_pos (d.ratio_pos (last s))) e
    intro hz
    have hz' := congrArg C.symm hz
    change InvariantSaddles.pairValue (polynomialField d T 0 0)
      (d.labeling.geometry.edge e r) = 0 at hz'
    rw [hspeed r ⟨hr.1.le, hr.2.le⟩] at hz'
    exact (smul_ne_zero (hapos r hr).ne'
      (d.labeling.geometry.edge_regular e r ⟨hr.1.le, hr.2.le⟩)) hz'
  let K : Set Plane := ⋃ e : Edge s, edgePoint d e '' Icc (outCut e) (inCut e)
  have hK : IsCompact K := by
    apply isCompact_iUnion
    intro e
    apply isCompact_Icc.image_of_continuousOn ((hc e).mono ?_)
    intro r hr
    exact ⟨(hb e).1.le.trans hr.1, hr.2.trans (hb e).2.2.2.le⟩
  have hKregular : ∀ z ∈ K, parameterField d T 0 z ≠ 0 := by
    intro z hz
    obtain ⟨e, r, hr, rfl⟩ := mem_iUnion.mp hz
    exact hnonzero e r ⟨(hb e).1.trans_le hr.1, hr.2.trans_lt (hb e).2.2.2⟩
  let R : Set (Parameters s × Plane) := {z | parameterField d T z.1 z.2 ≠ 0}
  have hR : IsOpen R := isOpen_ne_fun (parameterField_contDiff d T).continuous
    continuous_const
  have hnear : R ∈ 𝓝 (0 : Parameters s) ×ˢ 𝓝ˢ K :=
    hK.mem_prod_nhdsSet_of_forall (fun z hz ↦ by
      rw [← nhds_prod_eq]
      exact hR.mem_nhds (x := ((0 : Parameters s), z)) (hKregular z hz))
  obtain ⟨P, hP, B, hB, hPB⟩ := Filter.mem_prod_iff.mp hnear
  obtain ⟨V, hVP, hV, hV0⟩ := mem_nhds_iff.mp hP
  obtain ⟨O, _, hKO, hOB⟩ := mem_nhdsSet_iff_exists.mp hB
  let U := (D₀.parameters ∩ W) ∩ V
  have hU : IsOpen U := ((D₀.localData (last s)).parameters_open.inter hW).inter hV
  have hU0 : (0 : Parameters s) ∈ U := ⟨⟨(D₀.localData (last s)).zero_mem, hW0⟩, hV0⟩
  have hUD : U ⊆ D₀.parameters := fun _ hp ↦ hp.1.1
  have hregular (p : Parameters s) (hp : p ∈ U) (z : Plane) (hz : z ∈ K) :
      parameterField d T p z ≠ 0 :=
    hPB (a := (p, z)) (show (p, z) ∈ P ×ˢ B from ⟨hVP hp.2, hOB (hKO hz)⟩)
  let Ko (e : Edge s) := edgePoint d e '' Icc (outCut e) (D₀.sectionPosition e)
  let Ki (e : Edge s) := edgePoint d e '' Icc (D₀.sectionPosition e) (inCut e)
  have hKo (e : Edge s) : IsCompact (Ko e) :=
    isCompact_Icc.image_of_continuousOn ((hc e).mono
      (fun _ hr ↦ ⟨(hb e).1.le.trans hr.1,
        hr.2.trans (D₀.sectionPosition_mem e).2.le⟩))
  have hKi (e : Edge s) : IsCompact (Ki e) :=
    isCompact_Icc.image_of_continuousOn ((hc e).mono
      (fun _ hr ↦ ⟨(D₀.sectionPosition_mem e).1.le.trans hr.1,
        hr.2.trans (hb e).2.2.2.le⟩))
  have hoK (e : Edge s) : Ko e ⊆ K := by
    rintro z ⟨r, hr, rfl⟩
    exact mem_iUnion.mpr ⟨e, r, ⟨hr.1, hr.2.trans (hb e).2.2.1.le⟩, rfl⟩
  have hiK (e : Edge s) : Ki e ⊆ K := by
    rintro z ⟨r, hr, rfl⟩
    exact mem_iUnion.mpr ⟨e, r, ⟨(hb e).2.1.le.trans hr.1, hr.2⟩, rfl⟩
  let L (e : Edge s) : SeparatrixGap.LocalData U (parameterField d T) :=
    ((D₀.localData e).restrict hUD hU hU0).enlargeCorridors
      (parameterField_contDiff d T)
      ((D₀.localData e).outgoing.corridor ∪ Ko e)
      ((D₀.localData e).incoming.corridor ∪ Ki e)
      ((D₀.localData e).outgoing.corridor_compact.union (hKo e))
      ((D₀.localData e).incoming.corridor_compact.union (hKi e))
      subset_union_left subset_union_left
      (fun p hp z hz ↦ hz.elim
        ((D₀.localData e).outgoing.corridor_regular p (hUD hp) z)
        (fun hz ↦ hregular p hp z (hoK e hz)))
      (fun p hp z hz ↦ hz.elim
        ((D₀.localData e).incoming.corridor_regular p (hUD hp) z)
        (fun hz ↦ hregular p hp z (hiK e hz)))
  let D : HostSectionGaps.Data d T := {
    parameters := U
    localData := L
    sectionPosition := D₀.sectionPosition
    sectionPosition_mem := D₀.sectionPosition_mem
    section_origin := D₀.section_origin
    outgoing_endpoint := fun e p hp ↦ D₀.outgoing_endpoint e p (hUD hp)
    incoming_endpoint := fun e p hp ↦ D₀.incoming_endpoint e p (hUD hp)
    outgoing_direction := fun e p hp ↦ D₀.outgoing_direction e p (hUD hp)
    incoming_direction := fun e p hp ↦ D₀.incoming_direction e p (hUD hp)
    outgoingCut := outCut
    outgoingCut_mem := fun e ↦ ⟨(hb e).1, (hb e).2.1⟩
    incomingCut := inCut
    incomingCut_mem := fun e ↦ ⟨(hb e).2.2.1, (hb e).2.2.2⟩
    outgoing_local_arc := fun e r hr ↦
      D₀.outgoing_local_arc e r ⟨hr.1, hr.2.trans (hout e).2⟩
    incoming_local_arc := fun e r hr ↦
      D₀.incoming_local_arc e r ⟨(hin e).1.trans hr.1, hr.2⟩
    outgoing_corridor_arc := fun e r hr ↦ Or.inr ⟨r, hr, rfl⟩
    incoming_corridor_arc := fun e r hr ↦ Or.inr ⟨r, hr, rfl⟩ }
  exact ⟨D, (fun _ hp ↦ hp.1), rfl, rfl, rfl,
    fun _ ↦ ⟨rfl, rfl, rfl, rfl, rfl, subset_union_left, subset_union_left⟩⟩

end Hilbert16.HostSectionGaps
