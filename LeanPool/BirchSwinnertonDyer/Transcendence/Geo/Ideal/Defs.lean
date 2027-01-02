/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module

public import LeanPool.BirchSwinnertonDyer.Transcendence.Geo.Scheme.Stalk
public import Mathlib.AlgebraicGeometry.IdealSheaf.Basic

/-! # Ideal sheaves, stalks and effective Cartier divisors
Definitions complementing Mathlib's `IdealSheafData`.
-/

@[expose] public section
noncomputable section

namespace AlgebraicGeometry.Scheme

open scoped nonZeroDivisors

universe u

namespace IdealSheafData

variable {X : Scheme.{u}}

/-- The stalk of a quasi-coherent ideal. -/
def stalk (I : X.IdealSheafData) (x : X) : Ideal (X.Os x) :=
  ⨆ (U : X.affineOpens) (hx : x ∈ U.val), (I.ideal U).map (X.germOs U x hx)

/-- Ideal of finite type. -/
def FG (I : X.IdealSheafData) : Prop :=
  ∀ U, (I.ideal U).FG

/-- Condition that this ideal defines an effective Cartier divisor. -/
structure IsCartier (I : X.IdealSheafData) : Prop where
  fg : I.FG
  exists_stalk (x : X) : ∃ a ∈ (X.Os x)⁰, I.stalk x = Ideal.span {a}

end IdealSheafData

end AlgebraicGeometry.Scheme
