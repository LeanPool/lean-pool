/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun, Lean Pool contributors
-/

module

public import LeanPool.Hilbert16.Proof.Certificate.Replay.IntervalSum
public meta import LeanPool.Hilbert16.Proof.Certificate.Replay.IntervalSum

/-! # Sign checks for witness bracket 133 -/

namespace Hilbert16.Certificate.Replay

/-- The exact interval signs for witness bracket 133. -/
public theorem bracket133 : BracketSigns 133 := by
  check_bracket_signs_fast 133

end Hilbert16.Certificate.Replay
