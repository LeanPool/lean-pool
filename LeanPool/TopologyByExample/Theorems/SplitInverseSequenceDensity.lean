/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import LeanPool.TopologyByExample.Theorems.SplitInverseSequences

/-!
# Density of the retained finite stages

In a split inverse sequence, retaining the nth projection of a point converges
to that point: every fixed earlier coordinate eventually agrees exactly.
Thus the increasing union of retained stages is dense. When the stages are
connected, deleting a point outside that union leaves a connected set.

This file was written by Codex (OpenAI's AI model) working under the direction
of David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public section
noncomputable section

open Set Topology Filter

namespace TopologyByExample.SequentialInverseLimit

variable {X : ℕ → Type*} [∀ n, TopologicalSpace (X n)] [∀ n, Nonempty (X n)]
variable (f : ∀ n, C(X (n + 1), X n)) (s : ∀ n, C(X n, X (n + 1)))
variable (hfs : ∀ n x, f n (s n x) = x)

/-- Retained copies of the finite stages form an increasing family. -/
theorem monotone_retainedStage_range : Monotone (fun n ↦ range (retainedStage f s hfs n)) := by
  apply monotone_nat_of_le_succ
  intro n z hz
  obtain ⟨x, rfl⟩ := hz
  exact ⟨s n x, retainedStage_inclusion f s hfs n x⟩

/-- Retaining successive projections converges to the original inverse-limit point. -/
theorem tendsto_retainedStage_projection (z : Limit f) :
    Tendsto (fun n ↦ retainedStage f s hfs n (projection f n z)) atTop (𝓝 z) := by
  apply tendsto_subtype_rng.mpr
  apply tendsto_pi_nhds.mpr
  intro i
  have he : (fun n ↦ (retainedStage f s hfs n (projection f n z)).val i)
      =ᶠ[atTop] (fun _ ↦ z.val i) := by
    filter_upwards [eventually_ge_atTop i] with n hn
    exact projection_eq_of_le f hn (projection_retainedStage_self f s hfs n _)
  exact tendsto_const_nhds.congr' he.symm

/-- The retained-stage union is dense in the actual inverse limit. -/
theorem dense_retainedStage_union : Dense (⋃ n, range (retainedStage f s hfs n)) := by
  intro z
  exact mem_closure_of_tendsto (tendsto_retainedStage_projection f s hfs z)
    (Eventually.of_forall fun n ↦ mem_iUnion.mpr ⟨n, mem_range_self _⟩)

variable [∀ n, PreconnectedSpace (X n)]

/-- The increasing retained-stage union is connected. -/
theorem isPreconnected_retainedStage_union :
    IsPreconnected (⋃ n, range (retainedStage f s hfs n)) := by
  let x : X 0 := Classical.choice inferInstance
  apply isPreconnected_iUnion ⟨retainedStage f s hfs 0 x, ?_⟩
    (fun n ↦ isPreconnected_range (retainedStage f s hfs n).continuous)
  exact mem_iInter.mpr fun n ↦ monotone_retainedStage_range f s hfs
    (Nat.zero_le n) (mem_range_self x)

/-- A point outside every retained stage is an endpoint in the connected-complement sense. -/
theorem isPreconnected_puncture_of_not_retained {c : Limit f}
    (hc : c ∉ ⋃ n, range (retainedStage f s hfs n)) :
    IsPreconnected ({c}ᶜ : Set (Limit f)) := by
  apply (isPreconnected_retainedStage_union f s hfs).subset_closure
  · intro x hx he
    exact hc ((mem_singleton_iff.mp he) ▸ hx)
  · intro x _
    exact dense_retainedStage_union f s hfs x

end TopologyByExample.SequentialInverseLimit
