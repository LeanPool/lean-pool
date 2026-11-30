/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import LeanPool.Hilbert16.Proof.AnalyticFamily

/-!
# A positive selected-root count gives a nondegenerate family tube

Source: `literature/source/Hilbert16_PowerLowerBound_Proof.tex`, Definition `def:family`,
line 76, and its use at every depth in §4.2, line 412.
DAG node: `C11_NondegenerateOfPositiveRoots`.

The terminal-closure argument uses an interval with nonempty interior to extend the
stored inverse identities to local analytic identities. A family with a positive number
of selected interior roots already supplies that requirement.
-/

@[expose] public section

namespace Hilbert16

/-- A positive root count forces the common compact tube to be nondegenerate.

Source: the interior-root clause in Definition `def:family`, line 76 of
`literature/source/Hilbert16_PowerLowerBound_Proof.tex`.

Proof: `hM` provides the index `0 : Fin M`. Its selected root is strictly above `lower`
and strictly below `upper`, by `roots_mem`. Transitivity gives `lower < upper`.
No derivative, simplicity or inverse property is needed for this elementary implication.
In the source iteration, `M = 367 ^ j > 0` even at depth zero.
-/
theorem AnalyticFamily.lower_lt_upper_of_pos {n b M : ℕ}
    (F : AnalyticFamily n b M) (hM : 0 < M) : F.lower < F.upper := by
  have hi := F.roots_mem ⟨0, hM⟩
  exact hi.1.trans hi.2

end Hilbert16
