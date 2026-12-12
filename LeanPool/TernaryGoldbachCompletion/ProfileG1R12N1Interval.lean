/-
Copyright (c) 2026 Elliot Glazer and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elliot Glazer and contributors
-/
-- Modified for Lean Pool.

module

public import LeanPool.TernaryGoldbachCompletion.ProfileNumbers
public import LeanPool.TernaryGoldbachCompletion.ProfileG1R12N1Scalar

/-! # ProfileG1R12N1Interval

Part of the certified ternary Goldbach development. -/

@[expose] public section

open GoldbachEnergy GoldbachEnergy.Profile ScaledGrid
namespace ProfileG1R12N1
private theorem one12 : Between (Piece.Price 44.44 46.052 30 100000000 4047962620) pieces1 12 13
  := by
  apply Between.one
  have shape : pieces1[12]! = (⟨3413250864, 4202438405, 2, 5, 2⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row12
  norm_num [Piece.Price, point, v12, args12, val, scale] at h ⊢
  exact h
theorem interval : Between (Piece.Price 44.44 46.052 30 100000000 4047962620) pieces1 12 13 := one12
end ProfileG1R12N1
