/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.36.0 and Mathlib port.

module

public import LeanPool.EllipticCurveModularity.RankCircuits.XL.EC.Garnet
public import LeanPool.EllipticCurveModularity.RankCircuits.XL.EC.Jasper
public import LeanPool.EllipticCurveModularity.RankCircuits.XL.EC.Catch
public import LeanPool.EllipticCurveModularity.RankCircuits.XL.EC.Shoal
public import LeanPool.EllipticCurveModularity.RankCircuits.XL.Reef.LedgeProof

/-! # The treasure theorem -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.EC

open Reef

/-- The curve has `a₄ = 0` and `a₆ = -135/4 * r^3` for some rational `r`. -/
def Shell (E : WeierstrassCurve ℚ) : Prop :=
  E.a₄ = 0 ∧ ∃ r : ℚ, E.a₆ = r^3*(-135/4)

theorem treasure
    {E : WeierstrassCurve ℚ} [E.IsShortNF] [E.IsElliptic]
    (no3 : ¬Clear p3 E) (no5 : ¬Clear p5 E) :
    Shell E ∨ Garnet E.j ∨ Jasper E.j := by
  have gold := Catch.five_golden no5
  by_cases j : E.j = 0
  · exact .inl ⟨short_ja.mp j,richZero gold j⟩
  rcases Catch.three_cases no3 with c|⟨_,f⟩
  · exact .inr (.inl (Garnet.classify j gold c))
  · exact .inr (.inr (Jasper.classify j gold f))

end OAI.NumberTheory.RankCircuits.XL.EC
