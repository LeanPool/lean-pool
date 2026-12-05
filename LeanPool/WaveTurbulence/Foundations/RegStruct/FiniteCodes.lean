/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
/- Imports adapted for Lean Pool from WaveTurbulence-dev at 139ea3aa8612. -/

module

public import LeanPool.WaveTurbulence.Frozen.Defs.RegChainIsNil
public import LeanPool.WaveTurbulence.Foundations.RegStruct.CodeOrders

/-! # Finiteness of bounded regular-object structure data (DH21 Corollary 4.9)

The finite-carrier construction is adapted from the audited B2 probe, independently
of all unfinished characterizations.
-/

public section

namespace WaveTurbulence.Reg

theorem chain_size_pos_of_not_isNil {X : RegChain} (h : X.isNil = false) : 2 ≤ X.size := by
  cases X with
  | nil => simp [RegChain.isNil] at h
  | pair => simp only [RegChain.size]; omega


end WaveTurbulence.Reg
