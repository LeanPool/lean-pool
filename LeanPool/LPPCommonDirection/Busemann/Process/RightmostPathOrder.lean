/-
Copyright (c) 2026 Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen
-/
-- Modified by Lean Pool for integration with its pinned Lean and Mathlib toolchain.
module

public import LeanPool.LPPCommonDirection.Busemann.Frozen.Definitions.RightmostCocyclePath
import LeanPool.LPPCommonDirection.Busemann.Process.RightmostPaths
import Lean.Elab.Tactic.Omega

/-!
# Level and horizontal order of rightmost paths

A rightmost cocycle path advances one antidiagonal at each step. Paths ordered horizontally on
one level remain ordered at every later level, giving the deterministic comparisons used in
coalescence estimates.
-/

@[expose] public section

open LPPDifferentiability

namespace LPP.Busemann

private theorem rightmostCocyclePath_step
    (C : Lattice → Lattice → ℝ) (x : Lattice) (n : ℕ) :
    rightmostCocyclePath C x (n + 1) = rightmostCocyclePath C x n + (1, 0) ∨
      rightmostCocyclePath C x (n + 1) = rightmostCocyclePath C x n + (0, 1) := by
  simpa only [rightmostCocyclePath, Function.iterate_succ_apply'] using
    rightmostCocycleSuccessor_step C (rightmostCocyclePath C x n)

/-- The rightmost path is on its starting level plus its local time.
This is the level identity used in the order comparison and approximation
steps of the coalescence-tail argument. -/
theorem rightmostCocyclePath_level
    (C : Lattice → Lattice → ℝ) (x : Lattice) (n : ℕ) :
    (rightmostCocyclePath C x n).1 + (rightmostCocyclePath C x n).2 =
      x.1 + x.2 + (n : ℤ) := by
  induction n with
  | zero =>
      simp only [rightmostCocyclePath, Function.iterate_zero_apply, Nat.cast_zero, add_zero]
  | succ n ih =>
      rcases rightmostCocyclePath_step C x n with h | h <;>
        simp only [h, Prod.fst_add, Prod.snd_add, Nat.cast_succ] <;> omega

/-- Rightmost paths starting in horizontal order on one level stay in that
order at every common future level. This is the ordering used in the order comparison
and approximation steps of the coalescence-tail argument. -/
theorem rightmostCocyclePath_fst_mono_same_level
    (C : Lattice → Lattice → ℝ) (x y : Lattice)
    (hlevel : x.1 + x.2 = y.1 + y.2) (hfirst : x.1 ≤ y.1) (n : ℕ) :
    (rightmostCocyclePath C x n).1 ≤ (rightmostCocyclePath C y n).1 := by
  induction n with
  | zero =>
      simpa only [rightmostCocyclePath, Function.iterate_zero_apply] using hfirst
  | succ n ih =>
      have hlevelX := rightmostCocyclePath_level C x n
      have hlevelY := rightmostCocyclePath_level C y n
      have hlevel_n :
          (rightmostCocyclePath C x n).1 + (rightmostCocyclePath C x n).2 =
            (rightmostCocyclePath C y n).1 + (rightmostCocyclePath C y n).2 := by
        omega
      by_cases hEqual : (rightmostCocyclePath C x n).1 =
          (rightmostCocyclePath C y n).1
      · have hSecond : (rightmostCocyclePath C x n).2 =
            (rightmostCocyclePath C y n).2 := by
          omega
        have hVertex : rightmostCocyclePath C x n = rightmostCocyclePath C y n :=
          Prod.ext hEqual hSecond
        have hNext : rightmostCocyclePath C x (n + 1) =
            rightmostCocyclePath C y (n + 1) := by
          simpa only [rightmostCocyclePath, Function.iterate_succ_apply'] using
            congrArg (rightmostCocycleSuccessor C) hVertex
        exact le_of_eq (congrArg Prod.fst hNext)
      · have hStrict : (rightmostCocyclePath C x n).1 <
            (rightmostCocyclePath C y n).1 := by
          omega
        have hStepX := rightmostCocyclePath_step C x n
        have hStepY := rightmostCocyclePath_step C y n
        have hXUpper :
            (rightmostCocyclePath C x (n + 1)).1 ≤
              (rightmostCocyclePath C x n).1 + 1 := by
          rcases hStepX with h | h <;>
            simp only [h, Prod.fst_add] <;> omega
        have hYLower :
            (rightmostCocyclePath C y n).1 ≤
              (rightmostCocyclePath C y (n + 1)).1 := by
          rcases hStepY with h | h <;>
            simp only [h, Prod.fst_add] <;> omega
        have hGap : (rightmostCocyclePath C x n).1 + 1 ≤
            (rightmostCocyclePath C y n).1 := by
          omega
        calc
          (rightmostCocyclePath C x (n + 1)).1 ≤
              (rightmostCocyclePath C x n).1 + 1 := hXUpper
          _ ≤ (rightmostCocyclePath C y n).1 := hGap
          _ ≤ (rightmostCocyclePath C y (n + 1)).1 := hYLower

end LPP.Busemann
