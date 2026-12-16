/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Final.Flatinc
public import LeanPool.FPPFluctuations.Slab.Defs
public import LeanPool.FPPFluctuations.Array.Defs
import LeanPool.FPPFluctuations.BoundJ.Main
import LeanPool.FPPFluctuations.Usable.Final

/-!
# (flatinc) (growth.tex l.792–795), unconditional (FINAL-1b)

Assembly of `BoundJ.integral_sq_flatRV_sub_le_of_condS_of_usable_of_neg_of_growth` with Lemma
`usable`.
-/

public section

open IsotropicVariance IsotropicVariance.Paper MeasureTheory Filter Topology Set
open FPPFluctuations.Strip FPPFluctuations.Record FPPFluctuations.Shift FPPFluctuations.Array
  FPPFluctuations.Slab
open scoped ENNReal Topology

namespace FPPFluctuations.Final

universe u

attribute [local instance] NoiseModel.measurableSpace NoiseModel.isProbabilityMeasure

/-- **(flatinc)** (FINAL-1b, SEC4.md §5): the BOUNDJ-R twin (Proposition `boundJ` fed into
`Final.integral_sq_flatRV_sub_le_of_boundJ`) applied to Lemma `usable`. -/
theorem integral_sq_flatRV_sub_le_of_condS (m M : ℝ) (X : Setting.{u} 1)
    (hnorm : X.IsNormalized) (A : SquareArray X.toNoiseModel) (hm : 0 < m)
    (hX : ∀ ω x, m ≤ X.ρ ω x ∧ X.ρ ω x ≤ M) (hS : CondS X M) :
    ∃ C : ℝ, ∀ n : ℝ, 1 ≤ n → ∀ a b : ℝ,
      ∫ ω, (flatRV X M n a ω - flatRV X M n b ω) ^ 2 ∂X.P ≤ C * (1 + |a - b|) :=
  BoundJ.integral_sq_flatRV_sub_le_of_condS_of_usable_of_neg_of_growth
  Usable.usable_of_neg_of_growth
    m M X hnorm A hm hX hS

end FPPFluctuations.Final
