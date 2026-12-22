/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import LeanPool.Hilbert16.Proof.Certificate.Replay.RawOrder.Rows000
public import LeanPool.Hilbert16.Proof.Certificate.Replay.RawOrder.Rows032
public import LeanPool.Hilbert16.Proof.Certificate.Replay.RawOrder.Rows064
public import LeanPool.Hilbert16.Proof.Certificate.Replay.RawOrder.Rows096
public import LeanPool.Hilbert16.Proof.Certificate.Replay.RawOrder.Rows128
public import LeanPool.Hilbert16.Proof.Certificate.Replay.RawOrder.Rows160
public import LeanPool.Hilbert16.Proof.Certificate.Replay.RawOrder.Neighbors000
public import LeanPool.Hilbert16.Proof.Certificate.Replay.RawOrder.Neighbors032
public import LeanPool.Hilbert16.Proof.Certificate.Replay.RawOrder.Neighbors064
public import LeanPool.Hilbert16.Proof.Certificate.Replay.RawOrder.Neighbors096
public import LeanPool.Hilbert16.Proof.Certificate.Replay.RawOrder.Neighbors128
public import LeanPool.Hilbert16.Proof.Certificate.Replay.RawOrder.Neighbors160

/-!
# Integer order of the fixed raw root brackets

The original 183 rows all have exponent −82. Each left mantissa is positive and
below the right mantissa. The right mantissas are bounded by 22 after decoding
and each is smaller than the next left mantissa.
-/

@[expose] public section

namespace Hilbert16.Certificate

private theorem valid_brackets : ∀ index, RawBracketValid index := by
  exact CheckedSpan.complete (valid_brackets_000
    |>.append valid_brackets_008
    |>.append valid_brackets_016
    |>.append valid_brackets_024
    |>.append valid_brackets_032
    |>.append valid_brackets_040
    |>.append valid_brackets_048
    |>.append valid_brackets_056
    |>.append valid_brackets_064
    |>.append valid_brackets_072
    |>.append valid_brackets_080
    |>.append valid_brackets_088
    |>.append valid_brackets_096
    |>.append valid_brackets_104
    |>.append valid_brackets_112
    |>.append valid_brackets_120
    |>.append valid_brackets_128
    |>.append valid_brackets_136
    |>.append valid_brackets_144
    |>.append valid_brackets_152
    |>.append valid_brackets_160
    |>.append valid_brackets_168
    |>.append valid_brackets_176)

private theorem separate_neighbors : ∀ index, RawNeighborsSeparate index := by
  exact CheckedSpan.complete (separate_neighbors_000
    |>.append separate_neighbors_008
    |>.append separate_neighbors_016
    |>.append separate_neighbors_024
    |>.append separate_neighbors_032
    |>.append separate_neighbors_040
    |>.append separate_neighbors_048
    |>.append separate_neighbors_056
    |>.append separate_neighbors_064
    |>.append separate_neighbors_072
    |>.append separate_neighbors_080
    |>.append separate_neighbors_088
    |>.append separate_neighbors_096
    |>.append separate_neighbors_104
    |>.append separate_neighbors_112
    |>.append separate_neighbors_120
    |>.append separate_neighbors_128
    |>.append separate_neighbors_136
    |>.append separate_neighbors_144
    |>.append separate_neighbors_152
    |>.append separate_neighbors_160
    |>.append separate_neighbors_168
    |>.append separate_neighbors_176)

/-- The fixed raw brackets have common exponent −82 and strictly ordered
positive mantissas. The block proofs use the shared whole-table row and neighbor
checks in `Replay/RawOrder/Specification.lean`, which also documents how to locate
a failing entry. -/
theorem raw_bracket_order :
    (∀ k : Fin 183,
      (WitnessData.bracketRaw k).1.2 = -82 ∧
        (WitnessData.bracketRaw k).2.2 = -82 ∧
        0 < (WitnessData.bracketRaw k).1.1 ∧
        (WitnessData.bracketRaw k).1.1 < (WitnessData.bracketRaw k).2.1 ∧
        (WitnessData.bracketRaw k).2.1 < 22 * (2 : ℤ) ^ (82 : ℕ)) ∧
    (∀ j : Fin 182,
      (WitnessData.bracketRaw j.castSucc).2.1 < (WitnessData.bracketRaw j.succ).1.1) :=
  ⟨valid_brackets, separate_neighbors⟩

end Hilbert16.Certificate
