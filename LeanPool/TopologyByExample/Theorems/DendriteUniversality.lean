/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import LeanPool.TopologyByExample.Theorems.DendritePrefixEmbeddings
public import LeanPool.TopologyByExample.Theorems.SmallFiberEmbeddings

/-!
# Embeddings into infinitely branching dendrites

Marked finite-hull extensions and retained separation bounds construct actual
closed embeddings into any target with countably many continuumwise-dense
infinitely branching ports.

This file was written by Codex (OpenAI's AI model) working under the direction
of David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public section
noncomputable section

open Set Topology TopologicalSpace

namespace TopologyByExample.DendriteTheory

variable {X Y : Type*} [MetricSpace X] [CompactSpace X] [LocallyPathConnectedSpace X]
variable [ArcConnectedSpace X] [MetricSpace Y] [LocallyPathConnectedSpace Y] [ArcConnectedSpace Y]
variable (hX : NoSimpleClosedCurve X) (a : X) (d : ℕ → X) (P : Set Y)
variable (hY : NoSimpleClosedCurve Y) (hP : MeetsSubcontinua P) (hPc : P.Countable)
variable (hbranch : ∀ p ∈ P, Infinite (ConnectedComponents ({p}ᶜ : Set Y)))

include hY hP hPc hbranch in
/-- Any finite number of marked prefix extensions fits within a prescribed total error budget. -/
theorem exists_later_markedPrefix {n m : ℕ} (hnm : n ≤ m)
    (E : MarkedPrefixEmbedding hX a d P n) {ε : ℝ} (hε : 0 < ε) :
    ∃ Q : MarkedPrefixEmbedding hX a d P m,
      dist (E.approximation hX a d P) (Q.approximation hX a d P) < ε := by
  induction m, hnm using Nat.le_induction generalizing ε with
  | base => exact ⟨E, by simpa using hε⟩
  | succ m hnm ih =>
    obtain ⟨Q, hQ⟩ := ih (ε := ε / 2) (by positivity)
    obtain ⟨R, _, hR⟩ := exists_next_markedPrefix hX a d P hY hP hPc hbranch m Q
      (ε := ε / 2) (by positivity)
    exact ⟨R, lt_of_le_of_lt (dist_triangle _ _ _) (by linarith)⟩

/-- The family of retraction approximations of all marked finite-prefix embeddings. -/
def prefixEmbeddingFamily : Set C(X, Y) :=
  {f | ∃ n, ∃ E : MarkedPrefixEmbedding hX a d P n, E.approximation hX a d P = f}

include hX a hY hP hPc hbranch in
/-- A complete target with continuumwise-dense infinite branching contains every source dendrite. -/
theorem exists_embedding_into_branching_target [CompleteSpace Y] (hd : DenseRange d)
    (hne : P.Nonempty) : ∃ e : C(X, Y), IsClosedEmbedding e := by
  apply SmallFiberEmbeddings.exists_embedding (prefixEmbeddingFamily hX a d P)
  · intro f hf ε hε η hη
    obtain ⟨n, E, rfl⟩ := hf
    obtain ⟨N, hN⟩ := prefixCoordinate_eventually_small hX a d hd hη
    obtain ⟨Q, hQ⟩ := exists_later_markedPrefix hX a d P hY hP hPc hbranch
      (show n ≤ max n N from le_max_left _ _) E hε
    refine ⟨Q.approximation hX a d P, ⟨max n N, Q, rfl⟩, hQ, ?_⟩
    intro x y he
    exact hN (max n N) (le_max_right _ _) x y (Q.injective he)
  · obtain ⟨E⟩ := exists_initial_markedPrefix hX a d P hne
    exact ⟨E.approximation hX a d P, 0, E, rfl⟩

end TopologyByExample.DendriteTheory

namespace TopologyByExample

/-- A dendrite with a nonempty countable continuumwise-dense set of infinite branch points
contains an embedded copy of every dendrite. -/
theorem DendriteSpace.exists_embedding_into_branching {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] (hX : DendriteSpace X) (hY : DendriteSpace Y)
    (P : Set Y) (hPne : P.Nonempty) (hPc : P.Countable) (hP : DendriteTheory.MeetsSubcontinua P)
    (hbranch : ∀ p ∈ P, Infinite (ConnectedComponents ({p}ᶜ : Set Y))) :
    ∃ e : C(X, Y), IsClosedEmbedding e := by
  let : CompactSpace X := hX.1
  let : MetrizableSpace X := hX.2.1
  let : ConnectedSpace X := hX.2.2.1
  let : LocallyConnectedSpace X := hX.2.2.2.1
  let : CompactSpace Y := hY.1
  let : MetrizableSpace Y := hY.2.1
  let : ConnectedSpace Y := hY.2.2.1
  let : LocallyConnectedSpace Y := hY.2.2.2.1
  let := metrizableSpaceMetric X
  let := metrizableSpaceMetric Y
  let : LocallyPathConnectedSpace X := LocallyConnectedPaths.locallyPathConnectedSpace
  let : ArcConnectedSpace X := Peano.arcConnectedSpace
  let : LocallyPathConnectedSpace Y := LocallyConnectedPaths.locallyPathConnectedSpace
  let : ArcConnectedSpace Y := Peano.arcConnectedSpace
  let a : X := Classical.choice inferInstance
  exact DendriteTheory.exists_embedding_into_branching_target hX.2.2.2.2 a (denseSeq X) P
    hY.2.2.2.2 hP hPc hbranch (denseRange_denseSeq X) hPne

end TopologyByExample
