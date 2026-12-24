/-
Copyright (c) 2026 OpenAI, Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI, Vlado Vojdanovski
-/
-- General cube geometry adapted from openai/math.
-- Upstream revision: 0a7d702ba75db81ba09de7600adeefcd637588c1.

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Int.Interval

/-! # Supported cubes and the integer interval convention -/

@[expose] public section
open scoped BigOperators

namespace OAI.Erdos3

variable {H : Type*} [AddCommGroup H]

/-- Sum of the increments selected by the vertex. -/
def cubeShift {j : ℕ} (hs : Fin j → H) (ω : Fin j → Bool) : H :=
  ∑ i, if ω i then hs i else 0

variable {A : Type*} [AddCommGroup A]

/-- The point selected by a Boolean vertex of a cube with increments and a base point. -/
abbrev cubeVertex {j : ℕ} (p : (Fin j → A) × A) (ω : Fin j → Bool) : A :=
  p.2 + cubeShift p.1 ω

/-- Base point and increments whose cube has every vertex in `Q`. -/
abbrev SupportedCube (j : ℕ) (Q : Set A) :=
  {p : (Fin j → A) × A // ∀ ω : Fin j → Bool, p.2 + cubeShift p.1 ω ∈ Q}

end OAI.Erdos3

namespace OrdinaryChowla

/-- Integer interval from zero to `H` with the upper endpoint excluded. -/
abbrev intervalWindow (H : ℕ) : Finset ℤ := Finset.Ico 0 H

/-- The vertex of an integer cube with steps `p.1` and base point `p.2`. -/
def vertex {s : ℕ} (p : (Fin s → ℤ) × ℤ) (ω : Fin s → Bool) : ℤ :=
  OAI.Erdos3.cubeVertex p ω

/-- All ordered cubes contained in the integer interval [0,H).
Steps can be negative or zero, and repeated vertices are retained. -/
abbrev Cube (s H : ℕ) := OAI.Erdos3.SupportedCube s (intervalWindow H : Set ℤ)

end OrdinaryChowla
