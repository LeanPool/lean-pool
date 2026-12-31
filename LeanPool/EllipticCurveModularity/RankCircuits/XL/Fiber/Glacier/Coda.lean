/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.36.0 and Mathlib port.

module
public import LeanPool.EllipticCurveModularity.RankCircuits.XL.Fiber.Glacier.Spec
public import LeanPool.EllipticCurveModularity.RankCircuits.XL.Fiber.Glacier.Geometry
public import LeanPool.EllipticCurveModularity.RankCircuits.XL.Analytic.Globe
public import LeanPool.EllipticCurveModularity.RankCircuits.XL.Fiber.Glacier.Needle
public import LeanPool.EllipticCurveModularity.RankCircuits.XL.Fiber.Glacier.Basin
public import LeanPool.EllipticCurveModularity.RankCircuits.XL.Analytic.Spool
public import LeanPool.EllipticCurveModularity.RankCircuits.XL.Fiber.Geometry
public import LeanPool.EllipticCurveModularity.RankCircuits.XL.Analytic.Globe.Consequences

/-! # Soundness and specification of the analytic module -/
/- Following Taylor–Wiles et al. -/
@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Fiber
open Auto North
open Nat (Primes)
open Filter
open scoped Topology

open Glacier

lemma Glacier.sound (p : Primes) : Sound (Analytic.V p) where
  gal := Analytic.sect_action
  rat a γ hg hb w := by
    have h : a = Duo.rat cyclHat γ := Duo.ext hg hb
    rw [h, Analytic.rat_smul]
  center := Analytic.scalar_V

/-- The local geometry tests from the connected geometry and Globe API. -/
instance spec : Spec where
  holds p q ne := by
    obtain ⟨_, _, _, h⟩ := Geometry.holds p q ne
    obtain ⟨m⟩ := h.model (Glacier.sound p)
    exact m.limits

end OAI.NumberTheory.RankCircuits.XL.Fiber
