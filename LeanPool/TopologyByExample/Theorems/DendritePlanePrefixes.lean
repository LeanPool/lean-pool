/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import LeanPool.TopologyByExample.Theorems.HomeomorphContinuousMap
public import LeanPool.TopologyByExample.Theorems.PlaneLineExtensions
public import LeanPool.TopologyByExample.Theorems.DendritePrefixAttachments

/-!
# Actual finite-prefix embeddings in the plane

Embed a source prefix hull with its range contained in finitely many affine
lines. A short straight segment in an admissible direction extends the map
over its next gate arc. Closed-piece gluing and the exact source attachment
homeomorphism preserve the old embedding. Every step can change the full
retraction approximation by an arbitrarily small amount.

This file was written by Codex (OpenAI's AI model) working under the direction
of David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public section
noncomputable section

open Set Topology unitInterval

namespace TopologyByExample.DendriteTheory

open PlaneGeometry

variable {X : Type*} [MetricSpace X] [CompactSpace X] [LocallyPathConnectedSpace X]
variable [ArcConnectedSpace X] (hX : NoSimpleClosedCurve X) (a : X) (d : ℕ → X)

/-- A finite-prefix embedding contained in a finite union of genuine plane lines. -/
structure PlanePrefixEmbedding (n : ℕ) where
  /-- The actual continuous plane map. -/
  map : C(PrefixStage a d n, ℝ × ℝ)
  /-- The map is injective. -/
  injective : Function.Injective map
  /-- A finite family of genuine affine lines covering its range. -/
  lines : Finset Line
  /-- Every image point lies on one of the specified lines. -/
  covers : range map ⊆ ⋃ L ∈ lines, L.carrier

/-- The corresponding continuous approximation on the whole source dendrite. -/
def PlanePrefixEmbedding.approximation {n : ℕ} (E : PlanePrefixEmbedding a d n) :
    C(X, ℝ × ℝ) := E.map.comp (prefixCoordinate hX a d n)

omit [CompactSpace X] [LocallyPathConnectedSpace X] [ArcConnectedSpace X] in
/-- The initial singleton embeds at the origin in a genuine line. -/
theorem exists_initial_planePrefix : Nonempty (PlanePrefixEmbedding a d 0) := by
  classical
  let L : Line := ⟨1, 0, 0, Or.inl one_ne_zero⟩
  refine ⟨{ map := ContinuousMap.const _ (0, 0)
            injective := ?_
            lines := {L}
            covers := ?_ }⟩
  · intro x y _
    apply Subtype.ext
    have hx : x.val ∈ prefixCarrier a d 0 := x.property
    have hy : y.val ∈ prefixCarrier a d 0 := y.property
    rw [prefixCarrier_zero] at hx hy
    exact (mem_singleton_iff.mp hx).trans (mem_singleton_iff.mp hy).symm
  · rintro z ⟨x, rfl⟩
    refine mem_iUnion₂.mpr ⟨L, Finset.mem_singleton_self _, ?_⟩
    change (1 : ℝ) * 0 + 0 * 0 + 0 = 0
    norm_num

/-- A prefix step has an actual plane extension preserving the old hull and any error budget. -/
theorem exists_next_planePrefix (n : ℕ) (E : PlanePrefixEmbedding a d n)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ Q : PlanePrefixEmbedding a d (n + 1),
      (∀ x : PrefixStage a d n,
        Q.map ⟨x.val, monotone_prefixCarrier a d (Nat.le_succ n) x.property⟩ = E.map x) ∧
      dist (E.approximation hX a d) (Q.approximation hX a d) < ε := by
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
    let Q : PlanePrefixEmbedding a d (n + 1) :=
      { map := E.map.comp r
        injective := fun x y he ↦ Subtype.ext
          ((hr x).symm.trans ((congrArg Subtype.val (E.injective he)).trans (hr y)))
        lines := E.lines
        covers := by
          rintro z ⟨x, rfl⟩
          exact E.covers (mem_range_self (r x)) }
    refine ⟨Q, ?_, ?_⟩
    · intro x
      exact congrArg E.map (prefixCoordinate_apply hX a d n x)
    · have he : E.approximation hX a d = Q.approximation hX a d := by
        apply ContinuousMap.ext
        intro x
        exact congrArg E.map (prefixCoordinate_comp hX a d (Nat.le_succ n) x).symm
      rw [he, dist_self]
      exact hε
  · let p := prefixGate hX a d n
    let H := prefixAttachmentHomeomorph hX a d n hn
    obtain ⟨g, hginj, hg0, hgsmall, hgavoid, L, hgL⟩ := exists_short_segment E.lines (E.map p) hε
    let F := ArcAttachment.extend p E.map g hg0
    have hFinj : Function.Injective F := by
      apply ArcAttachment.injective_extend p E.map g hg0 E.injective hginj
      intro z hz
      exact hgavoid ⟨hz.2, E.covers hz.1⟩
    have hFsmall (w : ArcAttachment.Space p) :
        dist (F w) (E.map (ArcAttachment.projection p w)) < ε := by
      have hw : w ∈ range (ArcAttachment.base p) ∪ range (ArcAttachment.arm p) :=
        ArcAttachment.range_base_union_range_arm p ▸ mem_univ w
      rcases hw with ⟨x, rfl⟩ | ⟨t, rfl⟩
      · change dist (ArcAttachment.extend p E.map g hg0 (ArcAttachment.base p x)) (E.map x) < ε
        rw [ArcAttachment.extend_base, dist_self]
        exact hε
      · change dist (ArcAttachment.extend p E.map g hg0 (ArcAttachment.arm p t)) (E.map p) < ε
        rw [ArcAttachment.extend_arm]
        exact hgsmall t
    let Q : PlanePrefixEmbedding a d (n + 1) :=
      { map := F.comp H.symm.asContinuousMap
        injective := hFinj.comp H.symm.injective
        lines := insert L E.lines
        covers := by
          rintro z ⟨x, rfl⟩
          have hr : F (H.symm x) ∈ range E.map ∪ range g :=
            ArcAttachment.range_extend p E.map g hg0 ▸ mem_range_self (H.symm x)
          rcases hr with hr | hr
          · obtain ⟨M, hM, hz⟩ := mem_iUnion₂.mp (E.covers hr)
            exact mem_iUnion₂.mpr ⟨M, Finset.mem_insert_of_mem hM, hz⟩
          · exact mem_iUnion₂.mpr ⟨L, Finset.mem_insert_self _ _, hgL hr⟩ }
    refine ⟨Q, ?_, ?_⟩
    · intro x
      have hx : H (ArcAttachment.base p x) =
          (⟨x.val, monotone_prefixCarrier a d (Nat.le_succ n) x.property⟩ :
            PrefixStage a d (n + 1)) :=
        Subtype.ext (prefixAttachmentHomeomorph_base hX a d n hn x)
      change F (H.symm _) = E.map x
      rw [← hx, H.symm_apply_apply]
      exact ArcAttachment.extend_base p E.map g hg0 x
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
