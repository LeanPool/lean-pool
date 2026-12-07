/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.MacMahon.Theorems
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_minimum_size :
    IsLeast
      {n : ℕ |
        ∃ (a : MacMahon.Inventory),
          MacMahon.DiagonalZero a ∧ MacMahon.PhysicalUniversal a ∧ MacMahon.total a = n}
      12 :=
  _root_.MacMahon.minimum_size

public theorem problem_physical_exactly_ten :
    Nat.card MacMahon.MinimumPhysicalInventory = 10 :=
  _root_.MacMahon.physical_exactly_ten
