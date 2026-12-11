/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun, Lean Pool contributors
-/

module

public import LeanPool.Hilbert16.Proof.Certificate.Replay.IntervalSum
public meta import LeanPool.Hilbert16.Proof.Certificate.Replay.IntervalSum

/-! # Sign checks for witness bracket 2 -/

namespace Hilbert16.Certificate.Replay

/-- The exact interval signs for witness bracket 2. -/
public theorem bracket002 : BracketSigns 2 := by
  check_bracket_signs_fast 2

end Hilbert16.Certificate.Replay
