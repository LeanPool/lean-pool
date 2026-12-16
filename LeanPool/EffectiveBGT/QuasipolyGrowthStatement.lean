/-
Copyright (c) 2026 Anish Gupta. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anish Gupta
-/
-- Modified by Lean Pool contributors for integration and proof maintenance.
module

public import LeanPool.EffectiveBGT.QuasipolyExponents
public import Mathlib.GroupTheory.Nilpotent
public import Mathlib.GroupTheory.Index
public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Direct relative one-scale growth consequences. All logarithms
are natural. The second exponent uses the small ball of the chart
before extraction of a normal-form progression. -/

@[expose] public section
namespace BGT
open scoped Pointwise

/-- The one-scale growth statement with a radius threshold controlled by `D`. -/
def QuasipolyGrowth (D : ℕ) : Prop :=
  ∀ (G : Type) [Group G] [DecidableEq G] (S : Finset G),
    (1 : G) ∈ S → (∀ x ∈ S, x⁻¹ ∈ S) → Subgroup.closure (S : Set G) = ⊤ →
    ∀ R : ℕ, 16 ≤ R →
    ((S ^ R).card : ℝ) ≤ (R : ℝ) ^ ((Real.log R) ^ ((1 : ℝ) / D) / 68719476736) * S.card →
    ∃ H : Subgroup G, H.FiniteIndex ∧ Group.IsNilpotent H

/-- The quasipolynomial growth theorem at radius exponent 23,120,000. -/
def Corollary14Quasipoly : Prop := QuasipolyGrowth quasipolyLossExponent
/-- The chart variant of the quasipolynomial growth theorem at radius exponent 11,560,000. -/
def Corollary14Chart : Prop := QuasipolyGrowth quasipolyStructureExponent

end BGT
