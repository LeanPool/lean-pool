/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import LeanPool.Hilbert16.Proof.Certificate.FiniteReplay
public import LeanPool.Hilbert16.Proof.Certificate.WitnessData

/-! # Integer conditions checked against the raw bracket table -/

@[expose] public section

namespace Hilbert16.Certificate

/-- Exact bounds and exponents of one row in the raw bracket table. -/
def RawBracketValid (k : Fin 183) : Prop :=
  (WitnessData.bracketRaw k).1.2 = -82 ∧
    (WitnessData.bracketRaw k).2.2 = -82 ∧
    0 < (WitnessData.bracketRaw k).1.1 ∧
    (WitnessData.bracketRaw k).1.1 < (WitnessData.bracketRaw k).2.1 ∧
    (WitnessData.bracketRaw k).2.1 < 22 * (2 : ℤ) ^ (82 : ℕ)

/-- The right endpoint of one row lies below the next left endpoint. -/
def RawNeighborsSeparate (j : Fin 182) : Prop :=
  (WitnessData.bracketRaw j.castSucc).2.1 < (WitnessData.bracketRaw j.succ).1.1

end Hilbert16.Certificate
