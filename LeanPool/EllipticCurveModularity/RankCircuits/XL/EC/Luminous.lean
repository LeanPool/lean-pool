/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.36.0 and Mathlib port.

module

public import LeanPool.EllipticCurveModularity.RankCircuits.XL.EC.Lamp
public import LeanPool.EllipticCurveModularity.RankCircuits.XL.EC.Shoal
public import LeanPool.EllipticCurveModularity.RankCircuits.XL.EC.Chest
public import LeanPool.EllipticCurveModularity.RankCircuits.XL.Reef.GeometryProof
public import LeanPool.EllipticCurveModularity.RankCircuits.XL.Reef.LedgeProof

/-! # Main statement for rational elliptic curves -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.EC

open Reef

theorem luminous {E : WeierstrassCurve ℚ}
    [E.IsShortNF] [E.IsElliptic]
    (n : ¬ Clear p3 E) (m : ¬ Clear p5 E) :
    Beacon E := by
  have := lowTide
  intro F _ _ l
  rcases treasure n m with ⟨a,r,b⟩|h|h
  · exact shellLight a r b l
  · exact Garnet.light h l
  · exact Jasper.light h l

end OAI.NumberTheory.RankCircuits.XL.EC
