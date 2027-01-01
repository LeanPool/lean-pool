/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.NSA.InternalLaw

/-! # Lit lemmas for probes -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.NSA
universe u

/-- Use with `standardize` to establish Plot on an internally-defined family. -/
lemma lit {J : Probe} {A : J → Obj.{u}} {x : ∀ i, A i}
    (h : ∃ t : J ⟶ᵢ Dyn.{u}, ∀ i, ibox (x i) = t i) :
    Plot x := by
  obtain ⟨t,h⟩ := h
  exact ⟨t,funext h⟩

lemma litp {J : Probe} {x : J → Prop}
    (h : ∃ t : IPred J, ∀ i, x i ↔ i ∈ t) :
    Plot x :=
  (plot_prop _).mpr h

end OAI.NumberTheory.RankCircuits.NSA
