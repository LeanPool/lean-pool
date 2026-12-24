/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Progressions.Nilpotent.NiltestBasepointNormalization

/-! # Bounded one-variable tests on a bundled rational nilmanifold

Dimensions and Lie algebras are allowed to vary across models. The
ambient topology and all instances are the ones used by the native
inverse theorem, so a test can be passed through without recoding its
orbit.
-/

@[expose] public section
open OAI.Erdos3
open scoped TensorProduct

namespace Chowla.Direct

/-- A rational filtered nilmanifold with its own ambient Lie algebra. -/
structure Geometry (s d : ℕ) where
  /-- Underlying Lie algebra of the geometry. -/
  L : Type
  /-- Lie bracket on the underlying additive group. -/
  [lie : LieRing L]
  /-- Rational scalar multiplication compatible with the bracket. -/
  [algebra : LieAlgebra ℚ L]
  /-- Topology on the realification of the Lie algebra. -/
  [topology : TopologicalSpace (ℝ ⊗[ℚ] L)]
  [topologicalAdd : IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
  [continuousSMul : ContinuousSMul ℝ (ℝ ⊗[ℚ] L)]
  [hausdorff : T2Space (ℝ ⊗[ℚ] L)]
  /-- Rational filtered nilmanifold of the prescribed step and dimension. -/
  model : RationalFilteredNilmanifold L s d

attribute [local instance] Geometry.lie Geometry.algebra Geometry.topology
  Geometry.topologicalAdd Geometry.continuousSMul Geometry.hausdorff

/-- A one-variable polynomial orbit tested against a function of
supremum norm at most one and prescribed log-complexity budget. -/
def NativeWord (s : ℕ) (q : ℝ) (u : ℤ → ℂ) : Prop :=
  ∃ d, ∃ D : Geometry s d, ∃ T : D.model.Niltest (fun _ : Unit => 1),
    T.ComplexityLE q ∧ T.normBound ≤ 1 ∧ (fun x : ℤ => T.eval (fun _ => x)) = u

namespace NativeWord

variable {s : ℕ} {q q' : ℝ} {u : ℤ → ℂ}

theorem bound (hu : NativeWord s q u) (x : ℤ) : ‖u x‖ ≤ 1 := by
  obtain ⟨_, _, T, _, hT, rfl⟩ := hu
  exact (T.norm_eval_le _).trans (by exact_mod_cast hT)

theorem mono (hu : NativeWord s q u) (hq : q ≤ q') : NativeWord s q' u := by
  obtain ⟨d, D, T, hT, hb, he⟩ := hu
  exact ⟨d, D, T, hT.mono hq, hb, he⟩

end NativeWord

namespace Geometry

variable {s d : ℕ} (D : Geometry s d)

/-- The original orbit stored in the observable is immaterial. It is
kept only to make the complexity predicate literal. -/
abbrev Observable (q : ℝ) :=
  {T : D.model.Niltest (fun _ : Unit => 1) // T.ComplexityLE q ∧ T.normBound ≤ 1}

/-- One-variable polynomial orbits in the realified filtration. -/
abbrev Orbit := D.model.filtration.realification.PolynomialOrbit (fun _ : Unit => 1)

variable {D} {q : ℝ}

/-- Keep the observable and replace its polynomial orbit by `g`. -/
def retest (a : D.Observable q) (g : D.Orbit) :
    D.model.Niltest (fun _ : Unit => 1) :=
  {a.val with orbit := g}

/-- The integer sequence obtained by testing the orbit `g`. -/
noncomputable def word (a : D.Observable q) (g : D.Orbit) (n : ℤ) : ℂ :=
  (retest a g).eval (fun _ => n)

theorem native_word (a : D.Observable q) (g : D.Orbit) :
    NativeWord s q (word a g) :=
  ⟨d, D, retest a g, a.property.1, a.property.2, rfl⟩

theorem word_bound (a : D.Observable q) (g : D.Orbit) (n : ℤ) :
    ‖word a g n‖ ≤ 1 := (native_word a g).bound n

end Geometry
end Chowla.Direct
