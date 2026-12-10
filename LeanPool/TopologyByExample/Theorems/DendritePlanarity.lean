/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import LeanPool.TopologyByExample.Theorems.DendritePlanePrefixes
public import LeanPool.TopologyByExample.Theorems.SmallFiberEmbeddings

/-!
# Plane embeddings of dendrites

Short affine-line extensions of finite prefix trees and a controlled uniform
limit give an actual closed plane embedding of every dendrite.

This file was written by Codex (OpenAI's AI model) working under the direction
of David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public section
noncomputable section

open Set Topology TopologicalSpace

namespace TopologyByExample.DendriteTheory

variable {X : Type*} [MetricSpace X] [CompactSpace X] [LocallyPathConnectedSpace X]
variable [ArcConnectedSpace X] (hX : NoSimpleClosedCurve X) (a : X) (d : ℕ → X)

/-- Finitely many source-prefix extensions fit within any prescribed total plane error. -/
theorem exists_later_planePrefix {n m : ℕ} (hnm : n ≤ m)
    (E : PlanePrefixEmbedding a d n) {ε : ℝ} (hε : 0 < ε) :
    ∃ Q : PlanePrefixEmbedding a d m,
      dist (E.approximation hX a d) (Q.approximation hX a d) < ε := by
  induction m, hnm using Nat.le_induction generalizing ε with
  | base => exact ⟨E, by simpa using hε⟩
  | succ m hnm ih =>
    obtain ⟨Q, hQ⟩ := ih (ε := ε / 2) (by positivity)
    obtain ⟨R, _, hR⟩ := exists_next_planePrefix hX a d m Q (ε := ε / 2) (by positivity)
    exact ⟨R, lt_of_le_of_lt (dist_triangle _ _ _) (by linarith)⟩

/-- All actual finite-prefix plane maps composed with their source retractions. -/
def planePrefixFamily : Set C(X, ℝ × ℝ) :=
  {f | ∃ n, ∃ E : PlanePrefixEmbedding a d n, E.approximation hX a d = f}

include hX a in
/-- A compact metric dendrite has an actual closed plane embedding. -/
theorem exists_plane_embedding (hd : DenseRange d) :
    ∃ e : C(X, ℝ × ℝ), IsClosedEmbedding e := by
  apply SmallFiberEmbeddings.exists_embedding (planePrefixFamily hX a d)
  · intro f hf ε hε η hη
    obtain ⟨n, E, rfl⟩ := hf
    obtain ⟨N, hN⟩ := prefixCoordinate_eventually_small hX a d hd hη
    obtain ⟨Q, hQ⟩ := exists_later_planePrefix hX a d
      (show n ≤ max n N from le_max_left _ _) E hε
    refine ⟨Q.approximation hX a d, ⟨max n N, Q, rfl⟩, hQ, ?_⟩
    intro x y he
    exact hN (max n N) (le_max_right _ _) x y (Q.injective he)
  · obtain ⟨E⟩ := exists_initial_planePrefix a d
    exact ⟨E.approximation hX a d, 0, E, rfl⟩

end TopologyByExample.DendriteTheory

namespace TopologyByExample

/-- Every dendrite in the standard topological definition embeds as a closed subset of the plane. -/
theorem DendriteSpace.exists_plane_embedding {X : Type*} [TopologicalSpace X]
    (hX : DendriteSpace X) : ∃ e : C(X, ℝ × ℝ), IsClosedEmbedding e := by
  let : CompactSpace X := hX.1
  let : MetrizableSpace X := hX.2.1
  let : ConnectedSpace X := hX.2.2.1
  let : LocallyConnectedSpace X := hX.2.2.2.1
  let := metrizableSpaceMetric X
  let : LocallyPathConnectedSpace X := LocallyConnectedPaths.locallyPathConnectedSpace
  let : ArcConnectedSpace X := Peano.arcConnectedSpace
  let a : X := Classical.choice inferInstance
  exact DendriteTheory.exists_plane_embedding hX.2.2.2.2 a (denseSeq X) (denseRange_denseSeq X)

end TopologyByExample
