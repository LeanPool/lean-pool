/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Lantern.Rays
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Oscillator.BaseBrief

/-! # Codon seed rays -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits

open NSA Growth ScaleSeq
open scoped Igneous.Rack

namespace Archive
open Igneous Square Ramp Tunnel Arena.Pt Leaf

variable (z : Archive) [z.Printer] [z.PrinterOK]
variable {B : Obj.{0}} {X : Packet z.E ⟶ᵢ B}

theorem seed_ray_nonneg (X : Packet z.E ⟶ᵢ B) (x : ThinArrow X) :
    0 ≤ₐ[pressS.v] (z.seed.pair (z.ray X)).val := by
  rw [seed_eq]
  rtrop [pair_superadd z.mt (z.ray (letterbook z.E)) (z.ray X),
    z.mt_ray_nonneg X x, z.ray_ray_nonneg (letterbook z.E) X (by brief) x]

theorem seed_ray (h : hFactors X (letterbook z.E)) (x : ThinArrow X) :
    Igneous.W * hH X ≤ₐ[pressS.v] (z.seed.pair (z.ray X)).val := by
  rw [seed_eq]
  have n := z.ray_nested h x (by brief)
  rw [pair_comm] at n
  rtrop [pair_superadd z.mt (z.ray (letterbook z.E)) (z.ray X),
    z.mt_ray_nonneg X x]

end Archive
end OAI.NumberTheory.RankCircuits
