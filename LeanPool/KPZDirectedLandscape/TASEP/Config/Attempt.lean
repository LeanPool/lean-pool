/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.TASEP.Config.Coordinates
public import Mathlib.Logic.Function.Basic
import LeanPool.KPZDirectedLandscape.TASEP.Config.Order
import Mathlib.Probability.ConditionalProbability

/-!
# Attempted TASEP jumps

Right attempts implement the exclusion rule in Schütz §2 and
Matetski–Quastel–Remenik §2. Left attempts recover incoming right transitions.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators ENNReal NNReal Topology

namespace KPZDirectedLandscape.TASEP

open Classical in
/-- An attempted right jump, with the original configuration on a blocked attempt. -/
noncomputable def attempt {N : ℕ} (x : Config N) (i : Fin N) : Config N := by
  classical
  let z := Function.update x.val i (x.val i + 1)
  exact if h : StrictAnti z then ⟨z, h⟩ else x

open Classical in
/-- An attempted left move for identifying incoming right transitions. -/
noncomputable def attemptLeft {N : ℕ} (x : Config N) (i : Fin N) : Config N := by
  classical
  let z := Function.update x.val i (x.val i - 1)
  exact if h : StrictAnti z then ⟨z, h⟩ else x

open Classical in
private theorem update_succeeds_iff {N : ℕ} (x : Config N) (i : Fin N) (a : ℤ)
    (ha : x.val i ≠ a) :
    (if h : StrictAnti (Function.update x.val i a) then
      (⟨Function.update x.val i a, h⟩ : Config N) else x).val i = a ↔
      StrictAnti (Function.update x.val i a) := by
  by_cases h : StrictAnti (Function.update x.val i a)
  · rw [dite_eq_left h]
    exact iff_of_true (Function.update_self i a x.val) h
  · rw [dite_eq_right h]
    exact iff_of_false ha h

open Classical in
theorem attempt_succeeds_iff {N : ℕ} (x : Config N) (i : Fin N) :
    (attempt x i).val i = x.val i + 1 ↔
      ∀ j : Fin N, j.val + 1 = i.val → x.val i + 1 < x.val j :=
  (update_succeeds_iff x i (x.val i + 1) (by omega)).trans
    (tasep_strictAnti_update_right_iff x i)

open Classical in
theorem attemptLeft_succeeds_iff {N : ℕ} (x : Config N) (i : Fin N) :
    (attemptLeft x i).val i = x.val i - 1 ↔
      ∀ j : Fin N, i.val + 1 = j.val → x.val j < x.val i - 1 :=
  (update_succeeds_iff x i (x.val i - 1) (by omega)).trans
    (tasep_strictAnti_update_left_iff x i)

open Classical in
private theorem undo_successful_update {N : ℕ} {x z : Config N} (i : Fin N)
    (step undo : ℤ → ℤ) (hundo : Function.LeftInverse undo step)
    (hmoved : x ≠ z)
    (hstep : (if h : StrictAnti (Function.update x.val i (step (x.val i))) then
      ⟨Function.update x.val i (step (x.val i)), h⟩ else x) = z) :
    (if h : StrictAnti (Function.update z.val i (undo (z.val i))) then
      ⟨Function.update z.val i (undo (z.val i)), h⟩ else z) = x := by
  have hvalid : StrictAnti (Function.update x.val i (step (x.val i))) := by
    by_contra hn
    rw [dite_eq_right hn] at hstep
    exact hmoved hstep
  rw [dite_eq_left hvalid] at hstep
  have hz : Function.update x.val i (step (x.val i)) = z.val :=
    congrArg Subtype.val hstep
  have hrestore : Function.update z.val i (undo (z.val i)) = x.val := by
    rw [← hz, Function.update_self, hundo, Function.update_idem, Function.update_eq_self]
  have hvalidUndo : StrictAnti (Function.update z.val i (undo (z.val i))) :=
    hrestore ▸ x.property
  rw [dite_eq_left hvalidUndo]
  exact Subtype.ext hrestore

open Classical in
theorem attempt_eq_iff_attemptLeft_eq {N : ℕ} (x z : Config N) (i : Fin N) :
    attempt x i = z ∧ x ≠ z ↔ attemptLeft z i = x ∧ x ≠ z := by
  constructor
  · rintro ⟨hstep, hne⟩
    have hinv : ∀ a : ℤ, a + 1 - 1 = a := fun a => by omega
    exact ⟨undo_successful_update i (· + 1) (· - 1) hinv hne hstep, hne⟩
  · rintro ⟨hstep, hne⟩
    have hinv : ∀ a : ℤ, a - 1 + 1 = a := fun a => by omega
    exact ⟨undo_successful_update i (· - 1) (· + 1) hinv hne.symm hstep, hne⟩

end KPZDirectedLandscape.TASEP
