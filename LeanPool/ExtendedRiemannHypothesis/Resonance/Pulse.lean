/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.36.0 and Mathlib port.

module

public import LeanPool.ExtendedRiemannHypothesis.Resonance.Contract
public import LeanPool.ExtendedRiemannHypothesis.Resonance.Integration.Digits
public import LeanPool.ExtendedRiemannHypothesis.Resonance.Construct.Pulse
public import LeanPool.ExtendedRiemannHypothesis.Resonance.Propagate.Low
public import LeanPool.ExtendedRiemannHypothesis.Resonance.Propagate.Probe
public import LeanPool.ExtendedRiemannHypothesis.Resonance.Tangent.Transfer
public import LeanPool.ExtendedRiemannHypothesis.Resonance.Secant.Proof
public import LeanPool.ExtendedRiemannHypothesis.Resonance.Seed.Localize
public import LeanPool.ExtendedRiemannHypothesis.Reflection.Fan.Theorem
public import LeanPool.ExtendedRiemannHypothesis.Reflection.Mirror.Main
public import LeanPool.ExtendedRiemannHypothesis.Reflection.Probes.Main
public import LeanPool.ExtendedRiemannHypothesis.Read.CostBounds
public import LeanPool.ExtendedRiemannHypothesis.Pressure.Mask.Theorem

/-!
# Pulse theorem

Put the ingredients together. The integer circuit construction, the
propagation/tangent/secant price lower bound, and their integration
give low digits and high seeds. We include one more geometric split
on the seeds to facilitate upgrading them to full digits downstream.
-/

@[expose] public section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance

open Reflection.Mirror

/-- Pulse theorem (low digits and high seeds). -/
theorem pulse : PulseTheorem := by
  intro K _ _ Q hq sa H J
  have reads : FiniteRead := finiteRead
  have masks : Mask.Law := Mask.law
  have hc : Construction := construct Fan.splitting
  have hs : PulseSaturation :=
    pulseSaturation probePropagation depthTransfer (Probes.rulebook reads masks)
  obtain ⟨low, high⟩ := digits mirrorBound hc lowPropagation hs Q hq sa H J
  exact ⟨low, high.toCanSeed Fan.splitting⟩

end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance
