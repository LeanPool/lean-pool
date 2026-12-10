/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import LeanPool.TopologyByExample.Theorems.HomeomorphContinuousMap
public import LeanPool.TopologyByExample.Theorems.DendritePrefixAttachments
public import LeanPool.TopologyByExample.Theorems.MarkedDendriteExtensions

/-!
# Compatible marked embeddings of source prefix trees

The countable set of all future source gates is fixed before the embeddings
are chosen. Each finite prefix can then be embedded with all its marks in
infinitely branching target ports. The actual one-arc extension preserves the
old embedding exactly and changes its retraction approximation by any desired
positive amount.

This file was written by Codex (OpenAI's AI model) working under the direction
of David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public section
noncomputable section

open Set Topology unitInterval

namespace TopologyByExample.DendriteTheory

variable {X Y : Type*} [MetricSpace X] [CompactSpace X] [LocallyPathConnectedSpace X]
variable [ArcConnectedSpace X] [MetricSpace Y]
variable (hX : NoSimpleClosedCurve X) (a : X) (d : ℕ → X) (P : Set Y)

/-- An actual prefix-tree embedding carrying every prescribed source mark to a target port. -/
structure MarkedPrefixEmbedding (n : ℕ) where
  /-- The actual continuous map on the finite prefix hull. -/
  map : C(PrefixStage a d n, Y)
  /-- The map is injective. -/
  injective : Function.Injective map
  /-- Every prescribed mark already in the hull is sent to a port. -/
  marks : ∀ x, x.val ∈ sourceMarks hX a d → map x ∈ P

/-- Compose a finite prefix embedding with its first-point retraction. -/
def MarkedPrefixEmbedding.approximation {n : ℕ} (E : MarkedPrefixEmbedding hX a d P n) :
    C(X, Y) := E.map.comp (prefixCoordinate hX a d n)

omit [CompactSpace X] in
/-- A target port supplies an embedding of the initial singleton prefix. -/
theorem exists_initial_markedPrefix (hP : P.Nonempty) :
    Nonempty (MarkedPrefixEmbedding hX a d P 0) := by
  obtain ⟨p, hp⟩ := hP
  refine ⟨{ map := ContinuousMap.const _ p
            injective := ?_
            marks := fun _ _ ↦ hp }⟩
  intro x y _
  apply Subtype.ext
  have hx := x.property
  have hy := y.property
  change x.val ∈ prefixCarrier a d 0 at hx
  change y.val ∈ prefixCarrier a d 0 at hy
  rw [prefixCarrier_zero] at hx hy
  exact (mem_singleton_iff.mp hx).trans (mem_singleton_iff.mp hy).symm

variable [LocallyPathConnectedSpace Y] [ArcConnectedSpace Y]
variable (hY : NoSimpleClosedCurve Y) (hP : MeetsSubcontinua P) (hPc : P.Countable)
variable (hbranch : ∀ p ∈ P, Infinite (ConnectedComponents ({p}ᶜ : Set Y)))

include hY hP hPc hbranch in
/-- One source prefix step extends the embedding exactly and as little as desired. -/
theorem exists_next_markedPrefix (n : ℕ) (E : MarkedPrefixEmbedding hX a d P n)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ Q : MarkedPrefixEmbedding hX a d P (n + 1),
      (∀ x : PrefixStage a d n,
        Q.map ⟨x.val, monotone_prefixCarrier a d (Nat.le_succ n) x.property⟩ = E.map x) ∧
      dist (E.approximation hX a d P) (Q.approximation hX a d P) < ε := by
  classical
  let : CompactSpace (PrefixStage a d n) := compactSpace_prefixStage hX a d n
  by_cases hn : d n ∈ prefixCarrier a d n
  · have heq := prefixCarrier_succ_eq hX a d n hn
    let r : C(PrefixStage a d (n + 1), PrefixStage a d n) :=
      (prefixCoordinate hX a d n).comp ⟨Subtype.val, continuous_subtype_val⟩
    have hr (z : PrefixStage a d (n + 1)) : (r z).val = z.val := by
      exact congrArg Subtype.val (prefixCoordinate_apply hX a d n
        ⟨z.val, by
          change z.val ∈ prefixCarrier a d n
          rw [← heq]
          exact z.property⟩)
    let Q : MarkedPrefixEmbedding hX a d P (n + 1) :=
      { map := E.map.comp r
        injective := fun x y he ↦ Subtype.ext
          ((hr x).symm.trans ((congrArg Subtype.val (E.injective he)).trans (hr y)))
        marks := fun z hz ↦ E.marks (r z) (by rw [hr]; exact hz) }
    refine ⟨Q, ?_, ?_⟩
    · intro x
      exact congrArg E.map (prefixCoordinate_apply hX a d n x)
    · have he : E.approximation hX a d P = Q.approximation hX a d P := by
        ext x
        exact congrArg E.map (prefixCoordinate_comp hX a d (Nat.le_succ n) x).symm
      rw [he, dist_self]
      exact hε
  · let p := prefixGate hX a d n
    let H := prefixAttachmentHomeomorph hX a d n hn
    let g := prefixArc hX a d n hn
    let D : Set I := g ⁻¹' sourceMarks hX a d ∩ Ioo 0 1
    have hD : D.Countable := ((countable_sourceMarks hX a d).preimage
      (injective_prefixArc hX a d n hn)).mono inter_subset_left
    let : Infinite (ConnectedComponents ({E.map p}ᶜ : Set Y)) :=
      hbranch (E.map p) (E.marks p (gate_mem_sourceMarks hX a d n))
    obtain ⟨F, hFinj, hFbase, hFD, hFtip, hFsmall⟩ := exists_marked_attachment_extension hY
      (hasFiniteArcCover_prefixCarrier hX a d n) hP hPc E.map E.injective p hD
      inter_subset_right hε
    let Q : MarkedPrefixEmbedding hX a d P (n + 1) :=
      { map := F.comp H.symm.asContinuousMap
        injective := hFinj.comp H.symm.injective
        marks := by
          intro z hz
          let w := H.symm z
          have hw : H w = z := H.apply_symm_apply z
          have hcover : w ∈ range (ArcAttachment.base p) ∪ range (ArcAttachment.arm p) :=
            ArcAttachment.range_base_union_range_arm p ▸ mem_univ w
          change F w ∈ P
          rcases hcover with ⟨x, hx⟩ | ⟨t, ht⟩
          · rw [← hx, hFbase]
            apply E.marks
            have he : x.val = z.val :=
              (prefixAttachmentHomeomorph_base hX a d n hn x).symm.trans
                (congrArg Subtype.val ((congrArg H hx).trans hw))
            rw [he]
            exact hz
          · rw [← ht]
            by_cases ht0 : t = 0
            · rw [ht0, ArcAttachment.arm_zero, hFbase]
              exact E.marks p (gate_mem_sourceMarks hX a d n)
            · by_cases ht1 : t = 1
              · rw [ht1]
                exact hFtip
              · apply hFD t
                refine ⟨?_, ?_⟩
                · have he : g t = z.val :=
                    (prefixAttachmentHomeomorph_arm hX a d n hn t).symm.trans
                      (congrArg Subtype.val ((congrArg H ht).trans hw))
                  change g t ∈ sourceMarks hX a d
                  rw [he]
                  exact hz
                · exact ⟨lt_of_le_of_ne bot_le (Ne.symm ht0),
                    lt_of_le_of_ne le_top ht1⟩ }
    refine ⟨Q, ?_, ?_⟩
    · intro x
      have hx : H (ArcAttachment.base p x) =
          (⟨x.val, monotone_prefixCarrier a d (Nat.le_succ n) x.property⟩ :
            PrefixStage a d (n + 1)) :=
        Subtype.ext (prefixAttachmentHomeomorph_base hX a d n hn x)
      change F (H.symm _) = E.map x
      rw [← hx, H.symm_apply_apply, hFbase]
    · apply (ContinuousMap.dist_lt_iff hε).mpr
      intro x
      let z := prefixCoordinate hX a d (n + 1) x
      let w := H.symm z
      have hw : H w = z := H.apply_symm_apply z
      have hp : ArcAttachment.projection p w = prefixCoordinate hX a d n x := by
        rw [← prefixCoordinate_attachment hX a d n hn w, hw]
        exact prefixCoordinate_comp hX a d (Nat.le_succ n) x
      have hb := hFsmall w
      rw [hp] at hb
      exact (dist_comm _ _).trans_lt hb

end TopologyByExample.DendriteTheory
