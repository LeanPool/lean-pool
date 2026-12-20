/-
Copyright (c) 2026 Ting-Chun Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ting-Chun Huang
-/
module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! Finite kernels used in the additive degree lower bound. -/

@[expose] public section

noncomputable section
namespace Twist.Lower

variable {n : ℕ} {P ι : Type*} [AddCommGroup P]

/-- Circular distance to zero, measured in turns. -/
def rho (x : ZMod n) : ℝ := (min x.val (n - x.val) : ℕ) / (n : ℝ)

/-- Triangular kernel of radius t. -/
def tent (t : ℝ) (x : ZMod n) : ℝ := max (1 - rho x / t) 0

/-- Product of the selected coordinate kernels. -/
def weight (φ : ι → P →+ ZMod n) (t : ℝ) (s : Finset ι) (p : P) : ℝ :=
  ∏ i ∈ s, tent t (φ i p)

end Twist.Lower
