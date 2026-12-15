/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module


public import LeanPool.Hilbert16.Proof.Certificate.Replay.IntervalSum
public meta import LeanPool.Hilbert16.Proof.Certificate.Replay.IntervalSum

/-!
# Derivative sign at the origin

The interval evaluator checks the original singleton input at zero.
-/

public section

namespace Hilbert16.Certificate
open TemplateProgram

/-- The derivative interval at the origin is strictly negative. -/
theorem origin_acceptance :
    IntervalProgram.strictSign (TemplateProgram.witnessH (0, 0) true) = some (-1 : ℤ) := by
  check_origin_sign

/-- The Boolean origin test accepts the checked derivative sign. -/
theorem origin_boolean_acceptance : TemplateProgram.originOK = true := by
  unfold TemplateProgram.originOK
  rw [origin_acceptance]
  rfl

end Hilbert16.Certificate
