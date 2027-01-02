/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

/- Changed for OAI.NumberTheory.EllipticRank: sparse legality. -/
module
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.NSA.Horizon

/-! # One-point internal type and its probe -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.NSA

/-- The one-point internal type, the fixed object on `Unit`. -/
def Solo : Obj.{0} := fixed Unit
/-- The unique element of the one-point internal type `Solo`. -/
def solo : Solo := std ()

instance : Testable Solo := by
  unfold Solo
  exact ⟨by standardize; infer_instance, 0, by standardize; simp⟩

/-- The probe on the fixed internal type with a single point. -/
abbrev Probe.solo : Probe :=
  ⟨fixed PUnit, ⟨by standardize; infer_instance, 0, by standardize; simp⟩⟩

end OAI.NumberTheory.RankCircuits.NSA
