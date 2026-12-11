/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun, Lean Pool contributors
-/

module

public import LeanPool.Hilbert16.Proof.Certificate.Replay.IntervalSum
public meta import LeanPool.Hilbert16.Proof.Certificate.Replay.IntervalSum

/-! # Sign checks for witness bracket 156 -/

namespace Hilbert16.Certificate.Replay

/-- The exact interval signs for witness bracket 156. -/
public theorem bracket156 : BracketSigns 156 := by
  check_bracket_signs_fast 156

end Hilbert16.Certificate.Replay
