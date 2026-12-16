/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.36.0 and Mathlib port.

module

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.Analysis.Normed.Group.Constructions
public import Mathlib.Analysis.Normed.Group.Real

/-!
# Mahler compactness interface
-/

public section
namespace OAI.NumberTheory.Transcendence.Arith

open Matrix

universe u

/-- Mahler compactness for the lattices with the prescribed dimension and bounds. -/
class MahlerCompact : Prop where
  compact (n : Type u) [DecidableEq n] [Fintype n] (d : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ S : Set (GL n ℝ), IsCompact S ∧ ∀ L : GL n ℝ, |L.val.det| ≤ d →
      (∀ x : n → ℤ, x ≠ 0 → δ ≤ ‖L.val *ᵥ (Int.cast ∘ x)‖) →
      ∃ M : GL n ℤ, L * GeneralLinearGroup.map (Int.castRingHom ℝ) M ∈ S

end OAI.NumberTheory.Transcendence.Arith
