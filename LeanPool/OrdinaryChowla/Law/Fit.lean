/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Law.Quadratic
public import LeanPool.OrdinaryChowla.Law.Cylinders
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Optimal prediction from the exterior signs -/

@[expose] public section
open Filter Finset
open scoped Topology
noncomputable section
namespace Chowla.Law

variable {u : Cut} {a b : ℕ} {f g : Obs} {δ ε : ℝ}

theorem Reads.bdd {J : Finset ℚ} (hf : Reads J f) : Bdd f := by
  obtain ⟨C, hC⟩ := (hf.finite_range.image (fun x : ℝ => |x|)).bddAbove
  exact ⟨C, fun X n => hC ⟨f X n, ⟨(X, n), rfl⟩, rfl⟩⟩

theorem Exterior.bdd {E : Finset ℚ} (hf : Exterior E f) : Bdd f := by
  obtain ⟨_, _, h⟩ := hf
  exact h.bdd

/-- The squared error of f on the prefix is within δ of the best exterior prediction. -/
structure Fit (u : Cut) (b : ℕ) (f : Obs) (δ : ℝ) : Prop where
  ext : Exterior {0} f
  bound : UnitBound f
  near : ∀ g : Obs, Exterior {0} g → loss u b f ≤ loss u b g + δ

theorem exists_fit (u : Cut) (b : ℕ) (hδ : 0 < δ) : ∃ f : Obs, Fit u b f δ := by
  let A : Set ℝ := {x | ∃ g : Obs, Exterior {0} g ∧ x = loss u b g}
  have hA : A.Nonempty := ⟨_, fun _ _ => 0, ⟨∅, by simp, Reads.const _⟩, rfl⟩
  have ha : BddBelow A := by
    refine ⟨0, ?_⟩
    rintro x ⟨g, hg, rfl⟩
    exact loss_nonneg u b hg.bdd
  obtain ⟨_, ⟨g, hg, rfl⟩, hg'⟩ := exists_lt_of_csInf_lt hA
    (show sInf A < sInf A + δ from lt_add_of_pos_right _ hδ)
  refine ⟨fun X n => clip (g X n), hg.map _, unit_clip g, ?_⟩
  intro k hk
  exact ((loss_clip u b hg.bdd).trans hg'.le).trans
    (add_le_add_left (csInf_le ha ⟨k, hk, rfl⟩) _)

theorem Fit.nonneg (hf : Fit u b f δ) : 0 ≤ δ := by
  linarith only [hf.near f hf.ext]

theorem Fit.sqerr_le (hf : Fit u b f δ) (hg : Fit u b g ε) :
    sqerr u b f g ≤ 2 * (δ + ε) := by
  have hm : Exterior {0} (fun X n => (f X n + g X n) / 2) :=
    hf.ext.map₂ hg.ext fun x y => (x + y) / 2
  linarith only [hf.near _ hm, hg.near _ hm,
    loss_midpoint u b hf.bound.bdd hg.bound.bdd]

end Chowla.Law
