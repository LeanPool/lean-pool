/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.EventStructures.Replay
public import LeanPool.EventStructures.Rollback
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

open EventStructures

public theorem problem_minReplaySet_is_minimal_replay :
    ∀ (es : EventStructures.EventStructure.{0})
      {l : Set.{0} (EventStructures.EventStructure.Event.{0} es)}
      {σ : EventStructures.Computations es},
      @Eq.{1} (Set.{0} (EventStructures.EventStructure.Event.{0} es))
          (@Subtype.val.{1} (Set.{0} (EventStructures.EventStructure.Event.{0} es))
            (fun X ↦ EventStructures.isConf.{0} es X) (EventStructures.Replay.conf es σ))
          (EventStructures.Replay.minReplaySet.{0} es l) →
        EventStructures.Log.compatibleWithLog es σ l → EventStructures.Replay.isMinReplay es l σ :=
  _root_.EventStructures.Replay.minReplaySet_is_minimal_replay

public theorem problem_rollback_correctness_finite :
    ∀ (es : EventStructure) [DecidableEventStructure es] {c : Conf es} {e : es.Event}
      (cF : Finset es.Event), (∀ x, x ∈ cF ↔ x ∈ c.val) →
        Nonempty (Path es (@Rollback.rollbackFuture es c e) c) :=
  _root_.EventStructures.Rollback.rollback_correctness_finite

public theorem problem_rollback_causal_safety :
    ∀ (es : EventStructure) {c : Conf es} {e x : es.Event},
      x ∈ (@Rollback.rollbackFuture es c e).val → x ∉ es.future e :=
  _root_.EventStructures.Rollback.rollback_causal_safety

public theorem problem_minReplay_unique :
    ∀ (es : EventStructure) {l : Set es.Event} {σ₁ σ₂ : Computations es},
      Replay.isMinReplay es l σ₁ → Replay.isMinReplay es l σ₂ →
        Replay.conf es σ₁ = Replay.conf es σ₂ :=
  _root_.EventStructures.Replay.minReplay_unique
