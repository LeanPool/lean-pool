/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.DynamicTimeWarping.Fast
public import LeanPool.DynamicTimeWarping.LBKeogh
public import LeanPool.DynamicTimeWarping.LBKim
public import LeanPool.DynamicTimeWarping.Recurrence
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_isLeast_table.{u_1} :
    ∀ {β : Type u_1} [AddCommMonoid β] [LinearOrder β] [IsOrderedAddMonoid β]
      (C : ℕ → ℕ → β) (m n : ℕ), IsLeast (DTW.pathCosts C m n) (DTW.table C m n) :=
  _root_.DTW.isLeast_table

public theorem problem_lbKeoghRegion_le_dtwRegion :
    ∀ {R : ℕ → ℕ → Prop} [DecidableRel R] (f : ℝ → ℝ),
      MonotoneOn f (Set.Ici 0) →
        (∀ (t : ℝ), 0 ≤ t → 0 ≤ f t) →
          ∀ (x y : ℕ → ℝ) (m n : ℕ),
            (↑(DTW.lbKeoghRegion R f x y m n) : WithTop ℝ) ≤
              DTW.dtwRegion R (fun a b ↦ f |a - b|) x y m n :=
  _root_.DTW.lbKeoghRegion_le_dtwRegion

public theorem problem_lbKim_le_dtw :
    ∀ (f : ℝ → ℝ),
      MonotoneOn f (Set.Ici 0) →
        (∀ (t : ℝ), 0 ≤ t → 0 ≤ f t) →
          ∀ (x y : ℕ → ℝ) (m n : ℕ), DTW.lbKim f x y m n ≤ DTW.dtw (fun a b ↦ f |a - b|) x y m n :=
  _root_.DTW.lbKim_le_dtw

public theorem problem_dtwFast_eq_table.{u_1} :
    ∀ {β : Type u_1} [AddCommMonoid β] [LinearOrder β] (C : ℕ → ℕ → β) (m n : ℕ),
      DTW.dtwFast C m n = DTW.table C m n :=
  _root_.DTW.dtwFast_eq_table
