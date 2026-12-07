/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

-- Modified for Lean Pool's toolchain and module layout.

module

public import LeanPool.FiniteStateNormality.Agafonov.Becher.Bch54NullSet
public import LeanPool.FiniteStateNormality.Agafonov.Becher.Bch51AlmostSure

/-!
# Theorems 5.4 and 5.1

Becher, Carton and Heiber, *Finite-state independence*, Theory of Computing
Systems 62 (2018), Theorems 5.1 and 5.4. The null-set estimate for a fixed
compressor (`Bch54NullSet`) is fed into the measure-theoretic assembly
(`Bch51AlmostSure`).
-/

@[expose] public section



namespace Agafonov.Becher

/-- Theorem 5.4: for each normal oracle, the set of streams that the oracle helps to
compress is null. -/
theorem oracleDoesNotHelp : oracleDoesNotHelpStatement :=
  oracleDoesNotHelp_of_null fun hb C y K M h =>
    null_compressed_set_of_prefix_bound hb C y K M h

/-- Theorem 5.1: almost every pair of streams is finite-state independent. -/
theorem independentPairs : independentPairsStatement :=
  independentPairs_of_null fun hb C y K M h =>
    null_compressed_set_of_prefix_bound hb C y K M h

end Agafonov.Becher
