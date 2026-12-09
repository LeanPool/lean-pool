/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.EventStructures.Replay
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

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
