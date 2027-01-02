/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Oscillator.Gaze.Cast
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Oscillator.Aura.Twist

/-! # Replaying keys by packet permutations -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Ramp

open NSA Growth ScaleSeq Igneous Leaf
open scoped Rack

variable {E : EC.Env}

open HChannel

theorem pull_out (K : PipeKey E) (p : Packet E ⟶ᵢ Packet E) :
    out (pull K p) = out K := by standardize; rfl

theorem Tuneful.pull {K : PipeKey E} (t : Tuneful K) {p : Packet E ⟶ᵢ Packet E}
    (b : Briefly p) : Tuneful (pull K p) :=
  ⟨by brief [t.name], by rw [Gentle,pull_out]; exact t.gentle⟩

theorem replay_eval (k : Keys E) (p : ReadPerm E) (n) :
    replay k p n = pull (k n) (opack fun x => p x) := by standardize; rfl

theorem replay_playable {k : Keys E} (w : Playable k)
    {p : ReadPerm E} (b : Briefly p) : Playable (replay k p) := by
  apply playable; intro n h; rw [replay_eval]
  exact (w.ok n h).pull (by brief)

end OAI.NumberTheory.RankCircuits.Ramp
