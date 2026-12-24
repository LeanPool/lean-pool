/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Direct.Geometry

/-! # A finite list of models with controlled geometry -/

@[expose] public section
open OAI.Erdos3
open scoped TensorProduct

namespace Chowla.Direct

attribute [local instance] Geometry.lie Geometry.algebra Geometry.topology
  Geometry.topologicalAdd Geometry.continuousSMul Geometry.hausdorff

/-- A grid lattice makes the lattice itself recoverable from its scale
and the rational coordinate arrays of the space. -/
structure Grid (s d : ℕ) (q : ℝ) where
  /-- Geometry underlying this choice of rational grid. -/
  base : Geometry s d
  budget : base.model.GeometryComplexityLE q
  lattice : bchSubgroupCoordinates base.model.basis base.model.lattice =
    scaledIntegerGrid base.model.grid

/-- The grid lattice is recorded explicitly because the rational
bracket and layer arrays alone would not determine it. -/
structure Roster (s : ℕ) (q : ℝ) where
  /-- Index type for the representative geometries. -/
  I : Type 1
  /-- Finite enumeration of the roster. -/
  [fin : Fintype I]
  /-- Dimension of each geometry on the roster. -/
  dim : I → ℕ
  /-- Representative geometry at a given index. -/
  space : ∀ i, Geometry s (dim i)
  bound : ∀ i, (space i).model.GeometryComplexityLE q
  grid : ∀ i, bchSubgroupCoordinates (space i).model.basis (space i).model.lattice =
    scaledIntegerGrid (space i).model.grid

namespace Roster

variable {s : ℕ} {q : ℝ} (B : Roster s q)

/-- Exact realization on a member of the list, before any observables
are frozen. -/
def Realizes (u : ℤ → ℂ) : Prop :=
  ∃ i : B.I, ∃ a : (B.space i).Observable q, ∃ g : (B.space i).Orbit,
    Geometry.word a g = u

theorem Realizes.nativeWord {B : Roster s q} {u : ℤ → ℂ}
    (hu : B.Realizes u) : NativeWord s q u := by
  obtain ⟨i, a, g, rfl⟩ := hu
  exact Geometry.native_word a g

end Roster
end Chowla.Direct
