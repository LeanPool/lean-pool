/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import LeanPool.Hilbert16.Proof.PositiveWord

/-! # Positive-power words: EvalAppend

Source: `literature/source/Hilbert16_PowerLowerBound_Proof.tex`, §1.1, lines 53–58.
-/

@[expose] public section

namespace Hilbert16.PositiveWord

/-- Traversal concatenation evaluates the first block before the second, by `foldl_append`.
Source: source §1.1, definition of the word composite. -/
theorem eval_append (W Z : PositiveWord) (x : ℝ) :
    (W ++ Z).eval x = Z.eval (W.eval x) := by
  simp [eval, List.foldl_append]

end Hilbert16.PositiveWord
