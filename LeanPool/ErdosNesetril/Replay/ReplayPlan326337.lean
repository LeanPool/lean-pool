/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module
public import LeanPool.ErdosNesetril.Replay.ReplayPlan000325

/-! Keep the ReplayPlan326337 replay names for the shared ReplayPlan implementation. -/

@[expose] public section
namespace EN.Certificate.ReplayPlan326337

open scoped EN.Certificate.ReplayPlan000325

@[inherit_doc EN.Certificate.ReplayPlan000325.merge]
abbrev merge := @EN.Certificate.ReplayPlan000325.merge

theorem value (n w : ℕ) (u v : ReplayTerms) (p : PatternKey) :
    sparseCoefficient p (merge n w u v) = sparseCoefficient p u + sparseCoefficient p v :=
  EN.Certificate.ReplayPlan000325.value n w u v p

theorem support (n w : ℕ) (u v : ReplayTerms) (p : PatternKey) :
    p ∈ (merge n w u v).map Prod.fst ↔ p ∈ u.map Prod.fst ∨ p ∈ v.map Prod.fst :=
  EN.Certificate.ReplayPlan000325.support n w u v p

theorem coefficients {n w : ℕ} (u v rows : ReplayTerms) (h : merge n w u v = rows) :
    ReplayCoefficientsEq (u ++ v) rows :=
  EN.Certificate.ReplayPlan000325.coefficients u v rows h

theorem keys {n w : ℕ} (u v rows : ReplayTerms) (h : merge n w u v = rows) :
    ReplaySameKeys (u ++ v) rows :=
  EN.Certificate.ReplayPlan000325.keys u v rows h

@[inherit_doc EN.Certificate.ReplayPlan000325.slices]
def slices : List (ℕ × ℕ × ℕ) → ReplayTerms → ReplayTerms → ReplayTerms :=
  replay_plan_slices slices

private theorem slices_eq : slices = ReplayPlan000325.slices :=
  ReplayPlan000325.slices_eq_of_spec slices (fun _ _ => rfl) (fun _ _ _ _ _ _ => rfl)

theorem sliceValue
    (schedule : List (ℕ × ℕ × ℕ)) (u v : ReplayTerms) (p : PatternKey) :
    sparseCoefficient p (slices schedule u v) =
      sparseCoefficient p u + sparseCoefficient p v := by
  simpa only [slices_eq] using ReplayPlan000325.sliceValue schedule u v p

theorem sliceSupport
    (schedule : List (ℕ × ℕ × ℕ)) (u v : ReplayTerms) (p : PatternKey) :
    p ∈ (slices schedule u v).map Prod.fst ↔ p ∈ u.map Prod.fst ∨ p ∈ v.map Prod.fst := by
  simpa only [slices_eq] using ReplayPlan000325.sliceSupport schedule u v p

theorem sliceCoefficients
    (schedule : List (ℕ × ℕ × ℕ)) (u v rows : ReplayTerms) (h : slices schedule u v = rows) :
    ReplayCoefficientsEq (u ++ v) rows := by
  rw [slices_eq] at h
  exact ReplayPlan000325.sliceCoefficients schedule u v rows h

theorem sliceKeys
    (schedule : List (ℕ × ℕ × ℕ)) (u v rows : ReplayTerms) (h : slices schedule u v = rows) :
    ReplaySameKeys (u ++ v) rows := by
  rw [slices_eq] at h
  exact ReplayPlan000325.sliceKeys schedule u v rows h

end EN.Certificate.ReplayPlan326337
