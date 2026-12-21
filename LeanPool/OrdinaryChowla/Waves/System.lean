/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Raising.Inputs
public import LeanPool.OrdinaryChowla.Levels.Best
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # A family of waves on integer arguments -/

@[expose] public section
open Filter Finset
open scoped Topology
noncomputable section
open scoped ComplexConjugate BigOperators
namespace Chowla.Wave
open Levels Levels.Harmonic Raise

/-- The uncut orbits are closed under positive integral affine restriction. -/
structure Source where
  /-- Set of complex test sequences on the integers. -/
  tests : Set (ℤ → ℂ)
  zero : (0 : ℤ → ℂ) ∈ tests
  bound {a} : a ∈ tests → ∀ n, ‖a n‖ ≤ 1
  affine {a} (u : ℤ) (p : ℕ) : 0 < p → a ∈ tests →
    (fun n => a (u + p * n)) ∈ tests

namespace Source

variable (A : Source)

open scoped Classical in
/-- Include unit phases and every interval cut. -/
def Piece (a : ℤ → ℂ) : Prop :=
  ∃ w ∈ A.tests, ∃ c : ℂ, ‖c‖ = 1 ∧ ∃ I : Set ℤ, I.OrdConnected ∧
    ∀ n, a n = if n ∈ I then c * w n else 0

open scoped Classical in
theorem mem_piece {A : Source} {a : ℤ → ℂ} (ha : a ∈ A.tests) : A.Piece a :=
  ⟨a, ha, 1, norm_one, Set.univ, Set.ordConnected_univ, fun n => by simp⟩

theorem Piece.phase {A : Source} {a : ℤ → ℂ} (h : A.Piece a)
    {z : ℂ} (hz : ‖z‖ = 1) : A.Piece fun n => z * a n := by
  classical
  obtain ⟨w, hw, c, hc, I, hI, h⟩ := h
  refine ⟨w, hw, z * c, by rw [norm_mul, hz, hc, one_mul], I, hI, fun n => ?_⟩
  dsimp only
  rw [h, mul_ite, mul_zero, mul_assoc]

/-- Integer wave system whose atoms are pieces of source tests. -/
def integer : IntegerWaves where
  atoms := {a | A.Piece a}
  zero := mem_piece A.zero
  neg := by
    intro a ha
    change A.Piece (fun n => -a n)
    simpa using Piece.phase ha (z := -1) (by simp)
  affine := by
    rintro a u p hp ⟨w, hw, c, hc, I, hI, h⟩
    have hm : Monotone (fun n : ℤ => u + p * n) := by
      intro x y hxy
      exact add_le_add_right (mul_le_mul_of_nonneg_left hxy (Int.natCast_nonneg p)) _
    exact ⟨_, A.affine u p hp hw, c, hc, _, hI.preimage_mono hm, fun n => h _⟩
  restrict := by
    rintro a l u ⟨w, hw, c, hc, I, hI, h⟩
    refine ⟨w, hw, c, hc, Set.Ioc l u ∩ I, Set.ordConnected_Ioc.inter hI, fun n => ?_⟩
    dsimp only
    rw [h, Set.mem_inter_iff, Set.mem_Ioc]
    split_ifs <;> grind
  bound := by
    rintro a ⟨w, hw, c, hc, I, hI, h⟩ n
    rw [h]
    split
    · rw [norm_mul, hc, one_mul]
      exact A.bound hw n
    simp

/-- Wave system on the natural numbers induced by the integer pieces. -/
def system : Waves := A.integer.toWaves

theorem relative : Relative A.system := A.integer.relative

theorem mem_system {a : ℤ → ℂ} (ha : A.Piece a) :
    (fun n : ℕ => a n) ∈ A.system.atoms := ⟨a, ha, rfl⟩

theorem plant {a : ℤ → ℂ} (ha : a ∈ A.tests)
    {c : ℂ} (hc : ‖c‖ = 1) (x H : ℕ) :
    Raise.plant x H (fun i : ℕ => c * a i) ∈ A.system.atoms :=
  A.relative.plant_mem _ _ (A.mem_system ((mem_piece ha).phase hc))

end Source
end Chowla.Wave
