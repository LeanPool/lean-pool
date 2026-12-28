/-
Copyright (c) 2026 Ranbaixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ranbaixin
-/
module

public import LeanPool.PuncturedSimplex.SimplexRepeat
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! The intrinsic code, its columns and the usual coordinate Hamming radius. -/

@[expose] public section

namespace ThreeWeight.General.IntegralWalsh
open Finset
noncomputable section

variable {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] [Fintype V]

variable {I : Type*} [Fintype I] {g : I → V}

/-- A binary linear code with coordinate type I. -/
abbrev Binary (I : Type*) := Submodule (ZMod 2) (I → ZMod 2)

/-- Evaluate a linear form at all columns of g. -/
def send (g : I → V) : Form V →ₗ[ZMod 2] (I → ZMod 2) :=
  LinearMap.pi fun i => Module.Dual.eval (ZMod 2) V (g i)

/-- The image of the evaluation map for the given columns. -/
def code (g : I → V) : Binary I := LinearMap.range (send g)

/-- The coordinate projections restricted to the code. -/
def columns (C : Binary I) (i : I) : Form C :=
  (LinearMap.proj i).comp C.subtype

/-- Hamming distance in the fixed coordinate set. -/
def separation (x y : I → ZMod 2) : ℕ :=
  (univ.filter fun i => y i ≠ x i).card

/-- Every word is within q of the code and some word attains this bound. -/
def covering (C : Binary I) (q : ℕ) : Prop :=
  (∀ y, ∃ x ∈ C, separation x y ≤ q) ∧ ∃ y, ∀ x ∈ C, q ≤ separation x y

omit [Fintype I] [Fintype V] in
theorem encodes : full g ↔ Function.Injective (send g) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  exact ⟨fun h a e => h a (fun i => congrFun e i), fun h a m => h a (funext m)⟩

omit [Fintype I] [Fintype V] in
theorem code_rank (h : full g) :
    Module.finrank (ZMod 2) (code g) = Module.finrank (ZMod 2) V := by
  rw [code, LinearMap.finrank_range_of_inj (encodes.mp h)]
  exact Subspace.dual_finrank_eq

omit [Fintype V] in
theorem radius_cover {q : ℕ} : radius g q ↔ covering (code g) q := by
  constructor
  · rintro ⟨lo, y, hi⟩
    constructor
    · intro z
      obtain ⟨a, e⟩ := lo z
      exact ⟨_, ⟨a, rfl⟩, e⟩
    · refine ⟨y, ?_⟩
      rintro _ ⟨a, rfl⟩
      exact hi a
  · rintro ⟨lo, y, hi⟩
    refine ⟨?_, y, fun a => hi _ ⟨a, rfl⟩⟩
    intro z
    obtain ⟨_, ⟨a, rfl⟩, e⟩ := lo z
    exact ⟨a, e⟩

omit [Fintype I] in
theorem column_full [Finite I] (C : Binary I) : full (columns C) := by
  intro a e
  obtain ⟨x, rfl⟩ := (Module.evalEquiv (ZMod 2) C).surjective a
  have hx : x = 0 := Subtype.ext (funext e)
  rw [hx, map_zero]

omit [Fintype I] in
theorem column_code [Finite I] (C : Binary I) : code (columns C) = C := by
  apply Submodule.ext
  intro w
  constructor
  · rintro ⟨a, rfl⟩
    obtain ⟨x, rfl⟩ := (Module.evalEquiv (ZMod 2) C).surjective a
    exact x.property
  · intro hw
    exact ⟨Module.evalEquiv (ZMod 2) C ⟨w, hw⟩, rfl⟩

omit [Fintype I] in
theorem column_dim (C : Binary I) :
    Module.finrank (ZMod 2) (Form C) = Module.finrank (ZMod 2) C :=
  Subspace.dual_finrank_eq

end
end ThreeWeight.General.IntegralWalsh
