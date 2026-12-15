/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import LeanPool.Hilbert16.Proof.PositiveWord.EvalAppend

/-! # Positive-power words: AppendLegality

Source: `literature/source/Hilbert16_PowerLowerBound_Proof.tex`, §1.1, lines 53–58.
-/

@[expose] public section

namespace Hilbert16.PositiveWord

/-- Two legal successive blocks give a legal concatenation. Source: §1.1.
Proof: a prefix either stays in the first block or contains it and a prefix of the second. -/
theorem LegalOn.append {W Z : PositiveWord} {K : Set ℝ} (hW : W.LegalOn K)
    (hZ : Z.LegalOn (W.eval '' K)) : (W ++ Z).LegalOn K := by
  intro x hx k hk
  by_cases h : k ≤ W.length
  · simpa [prefixEval, List.take_append_of_le_length h] using hW x hx k h
  · have he : (W ++ Z).take k = W ++ Z.take (k - W.length) := by
      rw [List.take_append, List.take_of_length_le (by omega)]
    rw [prefixEval, he, eval_append]
    exact hZ (W.eval x) ⟨x, hx, rfl⟩ (k - W.length) (by simp at hk; omega)

end Hilbert16.PositiveWord
