/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.36.0 and Mathlib port.

module

public import LeanPool.EllipticCurveModularity.RankCircuits.XL.EC.Flint
public import LeanPool.EllipticCurveModularity.RankCircuits.XL.EC.Mirror
public import Mathlib.FieldTheory.IsAlgClosed.Basic

/-! # Transcendental points and full torsion -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.EC

open Reef

/-- The curve has a point over `F` with transcendental `x`-coordinate. -/
def Spill (E : WeierstrassCurve ℚ) (F : Type*) [Field F] [CharZero F] : Prop :=
  ∃ P : Pt (spread E F), Transcendental ℚ P.x

/-- For every nonzero `n` the curve contains a copy of `(ZMod n)^2` in its group of points. -/
def Full {F : Type*} [Field F] (D : WeierstrassCurve F) : Prop :=
  ∀ n : ℕ, n ≠ 0 → ∃ P : ZMod n × ZMod n →+ Pt D, Function.Injective P

/-- Every field (here in Type) containing the roots of unity and supporting
a generic elliptic curve with full torsion also supports a nonconstant point. -/
def Beacon (E : WeierstrassCurve ℚ) : Prop :=
  ∀ {F : Type} [Field F] [CharZero F], Lights F →
    ∀ D : WeierstrassCurve F, ∀ [D.IsShortNF] [D.IsElliptic],
    Transcendental ℚ D.j → Full D → Spill E F

end OAI.NumberTheory.RankCircuits.XL.EC
