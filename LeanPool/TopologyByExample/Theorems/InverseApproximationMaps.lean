/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import LeanPool.TopologyByExample.Theorems.SequentialInverseLimit
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Analysis.SpecificLimits.Basic
/-!
# Approximate coordinate maps for interval inverse sequences

Finite bonding compositions turn maps to later intervals into maps to earlier
ones. Extending each row constantly before its starting index gives ordinary
sequences of continuous maps, ready for uniform convergence arguments.

This file was written by Codex (OpenAI's AI model) working under the direction
of David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public section
noncomputable section

open Set Topology unitInterval

namespace TopologyByExample.InverseApproximation

/-- Compose bonding maps from a later index down to an earlier one. -/
def transition (f : ℕ → C(I, I)) (i : ℕ) : ℕ → C(I, I)
  | 0 => ContinuousMap.id I
  | n + 1 => if i ≤ n then (transition f i n).comp (f n) else ContinuousMap.id I

/-- A transition through no later coordinate is the identity. -/
theorem transition_eq_id (f : ℕ → C(I, I)) (i n : ℕ) (hn : n ≤ i) :
    transition f i n = ContinuousMap.id I := by
  cases n with
  | zero => rfl
  | succ n => simp only [transition, ite_eq_right (show ¬i ≤ n by omega)]

/-- A later transition is obtained by adjoining the final bonding map. -/
theorem transition_succ (f : ℕ → C(I, I)) (i n : ℕ) (hin : i ≤ n) :
    transition f i (n + 1) = (transition f i n).comp (f n) := by
  simp only [transition, ite_eq_left hin]

/-- Transitions to successive earlier coordinates satisfy their bonding equation. -/
theorem bonding_transition (f : ℕ → C(I, I)) (i n : ℕ) (hin : i + 1 ≤ n) :
    (f i).comp (transition f (i + 1) n) = transition f i n := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases he : n = i
    · subst n
      rw [transition_eq_id f (i + 1) (i + 1) le_rfl, transition_succ f i i le_rfl,
        transition_eq_id f i i le_rfl]
      rfl
    · have hn : i + 1 ≤ n := by omega
      rw [transition_succ f (i + 1) n hn, transition_succ f i n (by omega)]
      apply ContinuousMap.ext
      intro x
      exact congrArg (fun g : C(I, I) ↦ g (f n x)) (ih hn)

/-- Bonding transitions recover earlier coordinates of a limit point. -/
theorem transition_projection (f : ℕ → C(I, I)) (i n : ℕ) (hin : i ≤ n)
    (x : SequentialInverseLimit.Limit (X := fun _ ↦ I) f) :
    transition f i n (SequentialInverseLimit.projection (X := fun _ ↦ I) f n x) =
      SequentialInverseLimit.projection (X := fun _ ↦ I) f i x := by
  induction n with
  | zero =>
    have hi : i = 0 := by omega
    subst i
    rfl
  | succ n ih =>
    by_cases he : i = n + 1
    · subst i
      rw [transition_eq_id f (n + 1) (n + 1) le_rfl]
      rfl
    · have hn : i ≤ n := by omega
      rw [transition_succ f i n hn]
      change transition f i n
        (f n (SequentialInverseLimit.projection (X := fun _ ↦ I) f (n + 1) x)) = _
      rw [SequentialInverseLimit.bonding_projection (X := fun _ ↦ I) f n x]
      exact ih hn

/-- Approximate the ith coordinate using the nth map; indices before i keep the ith map. -/
def coordinateApproximation {X : Type*} [TopologicalSpace X]
    (f : ℕ → C(I, I)) (g : ℕ → C(X, I)) (i n : ℕ) : C(X, I) :=
  (transition f i n).comp (g (max i n))

/-- The initial part of each row is constant. -/
theorem coordinateApproximation_eq_initial {X : Type*} [TopologicalSpace X]
    (f : ℕ → C(I, I)) (g : ℕ → C(X, I)) (i n : ℕ) (hn : n ≤ i) :
    coordinateApproximation f g i n = g i := by
  rw [coordinateApproximation, transition_eq_id f i n hn, max_eq_left hn]
  rfl

/-- Later approximations use the map to the corresponding later interval. -/
theorem coordinateApproximation_eq_transition {X : Type*} [TopologicalSpace X]
    (f : ℕ → C(I, I)) (g : ℕ → C(X, I)) (i n : ℕ) (hin : i ≤ n) :
    coordinateApproximation f g i n = (transition f i n).comp (g n) := by
  rw [coordinateApproximation, max_eq_right hin]

/-- Every sufficiently late approximation satisfies the specified coordinate bonding equation. -/
theorem bonding_coordinateApproximation {X : Type*} [TopologicalSpace X]
    (f : ℕ → C(I, I)) (g : ℕ → C(X, I)) (i n : ℕ) (hin : i + 1 ≤ n) :
    (f i).comp (coordinateApproximation f g (i + 1) n) = coordinateApproximation f g i n := by
  rw [coordinateApproximation_eq_transition f g (i + 1) n hin,
    coordinateApproximation_eq_transition f g i n (by omega)]
  apply ContinuousMap.ext
  intro x
  exact congrArg (fun h : C(I, I) ↦ h (g n x)) (bonding_transition f i n hin)

end TopologyByExample.InverseApproximation
