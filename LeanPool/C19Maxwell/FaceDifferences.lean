/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/- Adapted from the MIT-licensed gpartin/LeanEinsteinDerivation
and gpartin/LeanMaxwellDerivation. -/
module

public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Basic.Real.Basic
public import Mathlib.Topology.Algebra.Group.Defs
import Mathlib.Tactic.FinCases

/-! # Shared data for Maxwell face differences -/

@[expose] public section

namespace LeanEinstein

open Filter Topology

/-- Time increment used by the reference corkscrew history and plane-wave sampling. -/
noncomputable def ApprovedLight.step : ℝ := 1 / 19

/-- Translate an integer site along one coordinate axis. -/
def Stage2.CorkscrewMaxwell.shift (i : Fin 3 → ℤ) (axis : Fin 3) (s : ℤ) : Fin 3 → ℤ :=
  fun j => i j + if j = axis then s else 0

/-- Oriented antisymmetric components of three rows of face differences. -/
def antisymmetricComponents {α : Type*} [Sub α] (differences : Fin 3 → Fin 3 → α) :
    Fin 3 → α :=
  ![differences 1 2 - differences 2 1, differences 2 0 - differences 0 2,
    differences 0 1 - differences 1 0]

theorem tendsto_antisymmetricComponents {α β : Type*}
    [Sub α] [TopologicalSpace α] [ContinuousSub α]
    {differences : β → Fin 3 → Fin 3 → α} {limit : Fin 3 → Fin 3 → α} {l : Filter β}
    (converges : ∀ a j, Tendsto (fun x => differences x a j) l (𝓝 (limit a j)))
    (j : Fin 3) :
    Tendsto (fun x => antisymmetricComponents (differences x) j) l
      (𝓝 (antisymmetricComponents limit j)) := by
  fin_cases j <;> exact (converges _ _).sub (converges _ _)

end LeanEinstein
