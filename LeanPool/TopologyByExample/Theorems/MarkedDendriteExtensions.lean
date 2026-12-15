/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import LeanPool.TopologyByExample.Theorems.HomeomorphContinuousMap
public import LeanPool.TopologyByExample.Theorems.DendriteBranchExtensions
public import LeanPool.TopologyByExample.Theorems.ArcAttachmentMaps

/-!
# Small marked extensions of finite-tree embeddings

An embedding of a compact finite union of arcs can be extended over one actual
interval attachment at an infinitely branching image point. The new interval
can have arbitrarily small image. Any countable set of its interior parameters,
and its new endpoint, can be sent into a prescribed countable set meeting all
nondegenerate subcontinua. The old embedding is preserved exactly.

This file was written by Codex (OpenAI's AI model) working under the direction
of David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public section
noncomputable section

open Set Topology unitInterval Metric

namespace TopologyByExample.DendriteTheory

variable {X Y : Type*} [TopologicalSpace X] [T2Space X] [CompactSpace X]
variable [MetricSpace Y] [LocallyPathConnectedSpace Y] [ArcConnectedSpace Y]

/-- Extend a finite-tree embedding over one new arc, preserving countably many marks. -/
theorem exists_marked_attachment_extension (hY : NoSimpleClosedCurve Y)
    (hX : HasFiniteArcCover X) {P : Set Y} (hP : MeetsSubcontinua P) (hPc : P.Countable)
    (f : C(X, Y)) (hf : Function.Injective f) (p : X)
    [Infinite (ConnectedComponents ({f p}ᶜ : Set Y))]
    {D : Set I} (hD : D.Countable) (hDint : D ⊆ Ioo 0 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ F : C(ArcAttachment.Space p, Y), Function.Injective F ∧
      (∀ x, F (ArcAttachment.base p x) = f x) ∧
      (∀ t ∈ D, F (ArcAttachment.arm p t) ∈ P) ∧ F (ArcAttachment.arm p 1) ∈ P ∧
      ∀ z, dist (F z) (f (ArcAttachment.projection p z)) < ε := by
  obtain ⟨q, hqP, _, g, hg, havoid, hsmall⟩ := exists_short_arc_avoiding hY hP (f p)
    (hX.finite_componentTrace_image f hf (f p)) hε
  obtain ⟨e, he0, he1, heD⟩ := hP.exists_arc_reparametrization hPc g.toContinuousMap hg
    hD hDint
  let a : C(I, Y) := g.toContinuousMap.comp e.asContinuousMap
  have ha0 : a 0 = f p := by
    change g (e 0) = f p
    rw [he0]
    exact g.source
  let F := ArcAttachment.extend p f a ha0
  refine ⟨F, ?_, ?_, ?_, ?_, ?_⟩
  · apply ArcAttachment.injective_extend p f a ha0 hf (hg.comp e.injective)
    rintro z ⟨hzf, t, rfl⟩
    exact havoid ⟨mem_range_self (e t), hzf⟩
  · intro x
    exact ArcAttachment.extend_base p f a ha0 x
  · intro t ht
    change ArcAttachment.extend p f a ha0 (ArcAttachment.arm p t) ∈ P
    rw [ArcAttachment.extend_arm]
    exact heD t ht
  · change ArcAttachment.extend p f a ha0 (ArcAttachment.arm p 1) ∈ P
    rw [ArcAttachment.extend_arm]
    change g (e 1) ∈ P
    rw [he1, g.target]
    exact hqP
  · intro z
    have hz : z ∈ range (ArcAttachment.base p) ∪ range (ArcAttachment.arm p) :=
      ArcAttachment.range_base_union_range_arm p ▸ mem_univ z
    rcases hz with ⟨x, rfl⟩ | ⟨t, rfl⟩
    · change dist (ArcAttachment.extend p f a ha0 (ArcAttachment.base p x)) (f x) < ε
      rw [ArcAttachment.extend_base, dist_self]
      exact hε
    · change dist (ArcAttachment.extend p f a ha0 (ArcAttachment.arm p t)) (f p) < ε
      rw [ArcAttachment.extend_arm]
      exact hsmall (e t)

end TopologyByExample.DendriteTheory
