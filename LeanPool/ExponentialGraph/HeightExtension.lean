/-
Copyright (c) 2026 Quanyu Tang, Lei Wu, and Shenhao Xu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quanyu Tang, Lei Wu, and Shenhao Xu
-/

/- Modified by Lean Pool for its pinned Lean and Mathlib versions. -/

module

public import LeanPool.ExponentialGraph.Height
public import LeanPool.ExponentialGraph.HeightArch
public import LeanPool.ExponentialGraph.HeightFinite
import Mathlib.Tactic.ReduceModChar
import Mathlib.Tactic.Polynomial.Basic
import Mathlib.Tactic.NormNum.RealSqrt
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.NormNum.Parity
import Mathlib.Tactic.NormNum.Ordinal
import Mathlib.Tactic.NormNum.NatSqrt
import Mathlib.Tactic.NormNum.NatLog
import Mathlib.Tactic.NormNum.NatFib
import Mathlib.Tactic.NormNum.ModEq
import Mathlib.Tactic.NormNum.LegendreSymbol
import Mathlib.Tactic.NormNum.IsSquare
import Mathlib.Tactic.NormNum.IsCoprime
import Mathlib.Tactic.NormNum.Irrational
import Mathlib.Tactic.Inclusion.Extension.IntervalInt.Hypotheses
import Mathlib.Tactic.Inclusion.Extension.IntervalInt.Basic
import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Hypotheses
import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Exp
import Mathlib.Tactic.Inclusion.Extension.Interval.BinarySplit
import Mathlib.Tactic.Inclusion.Extension.Core.Core
import Mathlib.Tactic.Echelon.Zsqrtd
import Mathlib.Tactic.ENatToNat
import Mathlib.Tactic.Basify
import Mathlib.Tactic.TypeStar

/-! # Field independence of the normalized logarithmic height -/

public section
namespace ExponentialGraph
open NumberField IntermediateField

private theorem logHeight_eq_parts {F : Type*} [Field F] [NumberField F] (y : F) :
    Height.logHeight₁ y =
      (∑ v : InfinitePlace F, (v.mult : ℝ) * Real.posLog (v y)) + Real.log (finiteHeight y) := by
  rw [NumberField.logHeight₁_eq, finiteHeight,
    Real.log_finprod (fun _ ↦ lt_of_lt_of_le zero_lt_one (le_max_right _ _))]
  congr 1
  apply finsum_congr
  intro v
  rw [Real.posLog_eq_log_max_one (apply_nonneg v _), max_comm]

/-- The unnormalized logarithmic height scales by the relative field degree. -/
theorem logHeight_algebraMap {K L : Type*} [Field K] [Field L]
    [NumberField K] [NumberField L] [Algebra K L] (x : K) :
    Height.logHeight₁ (algebraMap K L x) = (Module.finrank K L : ℝ) * Height.logHeight₁ x := by
  classical
  rw [logHeight_eq_parts (algebraMap K L x), logHeight_eq_parts x, archSum_algebraMap,
    finiteHeight_algebraMap, Real.log_pow, mul_add]

/-- Using the joint tuple field instead of the simple field gives exactly the
same normalized logarithmic height of a coordinate. -/
theorem logHeight_coordinate_eq {n : ℕ} (γ : AlgebraicTuple n) (j : Vars n) :
    Height.logHeight₁ (coordinate γ j) =
      (tupleDegree γ : ℝ) * NumberField.absLogHeight₁ (γ j : ℂ) := by
  let z := γ j
  let K := ℚ⟮(z : ℂ)⟯
  let L := tupleField γ
  let : FiniteDimensional ℚ K := adjoin.finiteDimensional z.property
  let : NumberField K := {}
  have hle : K ≤ L := adjoin_simple_le_iff.mpr (coordinate γ j).property
  let : Algebra K L := (inclusion hle).toRingHom.toAlgebra
  have : IsScalarTower ℚ K L := IsScalarTower.of_algebraMap_eq' (inclusion hle).comp_algebraMap.symm
  have h := logHeight_algebraMap (L := L) (AdjoinSimple.gen ℚ (z : ℂ))
  change Height.logHeight₁ (coordinate γ j) = _ at h
  have hd : (tupleDegree γ : ℝ) = (Module.finrank ℚ K : ℝ) * (Module.finrank K L : ℝ) := by
    exact_mod_cast (Module.finrank_mul_finrank ℚ K L).symm
  have hkn : 0 < Module.finrank ℚ K := Module.finrank_pos
  have hk : (Module.finrank ℚ K : ℝ) ≠ 0 := by exact_mod_cast hkn.ne'
  have hz := absLogHeight_eq_simple z
  change NumberField.absLogHeight₁ (γ j : ℂ) =
    Height.logHeight₁ (AdjoinSimple.gen ℚ (z : ℂ)) / (Module.finrank ℚ K : ℝ) at hz
  rw [h, hd, hz]
  field_simp
  exact mul_comm _ _

end ExponentialGraph
