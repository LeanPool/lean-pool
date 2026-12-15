/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.MinModulusUniqueMultisetSum.ElemAbelian2
public import LeanPool.MinModulusUniqueMultisetSum.UniqueSums
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_nmin_eq :
    ∀ {n : ℕ},
      2 ≤ n → IsLeast {N : ℕ | 2 ≤ N ∧ MinModulus.Valid n N} (2 ^ n - 2 ^ Nat.log 2 n) :=
  _root_.MinModulus.nmin_eq

public theorem problem_elementaryAbelianTwoGroups_optimal :
    ∀ {n k : ℕ} (g : Fin n → Fin k → ZMod 2), MinModulus.UniqueMultisetSums g → n - 1 ≤ k :=
  _root_.MinModulus.elementaryAbelianTwoGroups_optimal
