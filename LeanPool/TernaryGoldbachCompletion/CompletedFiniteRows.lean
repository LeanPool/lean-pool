/-
Copyright (c) 2026 Elliot Glazer and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elliot Glazer and contributors
-/
-- Modified for Lean Pool.

module

public import LeanPool.TernaryGoldbachCompletion.BinaryStatement
public import LeanPool.TernaryGoldbachCompletion.ProfileAssembly
public import LeanPool.TernaryGoldbachCompletion.ProductPrefix564386325504
public import LeanPool.TernaryGoldbachCompletion.ProfileGroup0
public import LeanPool.TernaryGoldbachCompletion.ProfileGroup1
public import LeanPool.TernaryGoldbachCompletion.ProfileGroup2
public import LeanPool.TernaryGoldbachCompletion.ProfileGroup3

/-! # CompletedFiniteRows

Part of the certified ternary Goldbach development. -/

@[expose] public section

open TernaryGoldbach
namespace GoldbachFinite
theorem completed_of_release (rh : RiemannHypothesis)
    (grh : ∀ (d : ℕ) [NeZero d] (χ : DirichletCharacter ℂ d), χ.IsPrimitive →
      ∀ s : ℂ, 0 < s.re → s.re < 1 → χ.LFunction s = 0 → s.re = 1 / 2) : Statement := by
  have bg : BinaryGoldbachUpTo 564383557524 := fun n he h4 h =>
    SmallGoldbach.ProductPrefix564386325504.binaryGoldbachUpTo n he h4 (h.trans (by decide))
  exact ternary_of_profiles rh grh bg
    ProfileGroup0.rows
    ProfileGroup1.rows
    ProfileGroup2.rows
    ProfileGroup3.rows
end GoldbachFinite
