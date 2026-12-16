/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.Convex.DoublyStochasticMatrix
public import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Tactic.Linarith

/-! Arc incidence matrices of walks and of walks closed through one extra vertex. -/

@[expose] public section

open Finset Matrix SimpleGraph
open scoped BigOperators

namespace FPPCurvature

variable {α β : Type*} [DecidableEq α]

/-- The mass assigned to a single ordered pair. -/
def flowArc (x y : α) : Matrix α α ℝ := fun i j =>
  if x = i ∧ y = j then 1 else 0

@[simp] theorem flowArc_row [Fintype α] (x y i : α) :
    ∑ j, flowArc x y i j = if x = i then 1 else 0 := by
  by_cases h : x = i
  · simp [flowArc, h]
  · simp [flowArc, h]

@[simp] theorem flowArc_col [Fintype α] (x y j : α) :
    ∑ i, flowArc x y i j = if y = j then 1 else 0 := by
  by_cases h : y = j
  · simp [flowArc, h]
  · simp [flowArc, h]

theorem flowArc_nonneg (x y i j : α) : 0 ≤ flowArc x y i j := by
  unfold flowArc
  split <;> simp

theorem flowArc_zero_of_not_allowed (R : α → α → Prop) {x y i j : α}
    (hxy : R x y) (hij : ¬ R i j) : flowArc x y i j = 0 := by
  unfold flowArc
  split
  · next h => exact (hij (h.1 ▸ h.2 ▸ hxy)).elim
  · rfl

@[simp] theorem flowArc_cost [Fintype α] (x y : α) (c : α → α → ℝ) :
    ∑ i, ∑ j, flowArc x y i j * c i j = c x y := by
  simp [flowArc, ite_mul, ite_and]

variable {G : SimpleGraph β} {x y : β}

/-- Each step of a walk contributes one unit to its arc. -/
def flowWalkMatrix (f : β → α) : {x y : β} → G.Walk x y → Matrix α α ℝ
  | _, _, .nil => 0
  | _, _, .cons (u := u) (v := v) _ q => flowArc (f u) (f v) + flowWalkMatrix f q

theorem flowWalkMatrix_nonneg (f : β → α) (p : G.Walk x y) (i j : α) :
    0 ≤ flowWalkMatrix f p i j := by
  induction p with
  | nil => simp [flowWalkMatrix]
  | cons h q ih => exact add_nonneg (flowArc_nonneg _ _ _ _) ih

theorem flowWalkMatrix_zero_of_not_allowed (f : β → α) (p : G.Walk x y)
    (R : α → α → Prop) (hR : ∀ d ∈ p.darts, R (f d.fst) (f d.snd))
    {i j : α} (hij : ¬ R i j) : flowWalkMatrix f p i j = 0 := by
  induction p with
  | nil => simp [flowWalkMatrix]
  | cons h q ih =>
    rw [flowWalkMatrix, Matrix.add_apply, flowArc_zero_of_not_allowed R ?_ hij,
      ih (fun d hd => hR d (by simp [hd])), zero_add]
    rename_i u v _
    exact hR ⟨(u, v), h⟩ (by simp)

theorem flowWalkMatrix_cost [Fintype α] (f : β → α) (p : G.Walk x y) (c : α → α → ℝ) :
    ∑ i, ∑ j, flowWalkMatrix f p i j * c i j =
      (p.darts.map (fun d => c (f d.fst) (f d.snd))).sum := by
  induction p with
  | nil => simp [flowWalkMatrix]
  | cons h q ih =>
    simp only [flowWalkMatrix, Matrix.add_apply, add_mul, sum_add_distrib,
      flowArc_cost, ih, Walk.darts_cons, List.map_cons, List.sum_cons]

theorem flowWalkMatrix_row [Fintype α] (f : β → α) (hf : Function.Injective f)
    (p : G.Walk x y) (hp : p.IsPath) (v : β) [DecidableEq β] :
    (∑ j, flowWalkMatrix f p (f v) j) + (if y = v then 1 else 0) =
      if v ∈ p.support then 1 else 0 := by
  induction p with
  | nil => simp [flowWalkMatrix, eq_comm]
  | cons h q ih =>
    rename_i u _ _
    have hd := hp.support_nodup
    simp only [Walk.support_cons, List.nodup_cons] at hd
    simp only [flowWalkMatrix, Matrix.add_apply, sum_add_distrib, flowArc_row, hf.eq_iff,
      add_assoc, ih (q.isPath_def.mpr hd.2), Walk.support_cons, List.mem_cons]
    by_cases hv : u = v
    · subst v
      simp [hd.1]
    · simp [hv, Ne.symm hv]

theorem flowWalkMatrix_col [Fintype α] (f : β → α) (hf : Function.Injective f)
    (p : G.Walk x y) (hp : p.IsPath) (v : β) [DecidableEq β] :
    (∑ i, flowWalkMatrix f p i (f v)) + (if x = v then 1 else 0) =
      if v ∈ p.support then 1 else 0 := by
  induction p with
  | nil => simp [flowWalkMatrix, eq_comm]
  | cons h q ih =>
    rename_i u z _
    have hd := hp.support_nodup
    simp only [Walk.support_cons, List.nodup_cons] at hd
    simp only [flowWalkMatrix, Matrix.add_apply, sum_add_distrib, flowArc_col, hf.eq_iff]
    rw [add_comm (if z = v then (1 : ℝ) else 0), ih (q.isPath_def.mpr hd.2)]
    simp only [Walk.support_cons, List.mem_cons]
    by_cases hv : u = v
    · subst v
      simp [hd.1]
    · simp [hv, Ne.symm hv]

theorem flowWalkMatrix_row_zero (f : β → α) (p : G.Walk x y) (i : α)
    (hi : ∀ v, f v ≠ i) (j : α) : flowWalkMatrix f p i j = 0 := by
  induction p with
  | nil => simp [flowWalkMatrix]
  | cons _ _ ih => simp [flowWalkMatrix, flowArc, hi, ih]

theorem flowWalkMatrix_col_zero (f : β → α) (p : G.Walk x y) (j : α)
    (hj : ∀ v, f v ≠ j) (i : α) : flowWalkMatrix f p i j = 0 := by
  induction p with
  | nil => simp [flowWalkMatrix]
  | cons _ _ ih => simp [flowWalkMatrix, flowArc, hj, ih]

end FPPCurvature
