/-
Copyright (c) 2026 Quanyu Tang, Lei Wu, and Shenhao Xu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quanyu Tang, Lei Wu, and Shenhao Xu
-/

/- Modified by Lean Pool for its pinned Lean and Mathlib versions. -/

module

public import Mathlib.Data.Pi.Interval
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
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
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Tactic.Measurability.Init
import Mathlib.Tactic.TypeStar

/-! # Counting bounded integral coefficient tuples -/

public section
namespace ExponentialGraph

/-- An integer coefficient box of uniform radius `T`. -/
@[expose] noncomputable def coefficientBox (ι : Type*) [Fintype ι] [DecidableEq ι] (T : ℝ) :
    Finset (ι → ℤ) := Finset.Icc (fun _ ↦ -(⌊T⌋ : ℤ)) (fun _ ↦ ⌊T⌋)

/-- Each integer vector bounded coordinatewise by `T` is in the finite box. -/
theorem mem_coefficientBox {ι : Type*} [Fintype ι] [DecidableEq ι] {T : ℝ}
    {v : ι → ℤ} (hv : ∀ i, |(v i : ℝ)| ≤ T) : v ∈ coefficientBox ι T := by
  rw [coefficientBox, Finset.mem_Icc]
  constructor
  · intro i
    change -⌊T⌋ ≤ v i
    rw [neg_le]
    exact Int.le_floor.mpr (by simpa only [Int.cast_neg] using (neg_le.mp (abs_le.mp (hv i)).1))
  · intro i
    exact Int.le_floor.mpr ((abs_le.mp (hv i)).2)

/-- A coefficient box of radius at least one has at most `(3T)^N` elements. -/
theorem card_coefficientBox_le {ι : Type*} [Fintype ι] [DecidableEq ι] {T : ℝ}
    (hT : 1 ≤ T) : ((coefficientBox ι T).card : ℝ) ≤ (3 * T) ^ Fintype.card ι := by
  classical
  have hp : (0 : ℤ) ≤ ⌊T⌋ := Int.le_floor.mpr (by simp; linarith)
  have hc : (Finset.Icc (-⌊T⌋ : ℤ) ⌊T⌋).card = 2 * ⌊T⌋.toNat + 1 := by
    have h := Int.card_Icc_of_le (-⌊T⌋) ⌊T⌋ (by omega)
    omega
  rw [coefficientBox, Pi.card_Icc]
  simp only [hc, Finset.prod_const, Finset.card_univ, Nat.cast_pow, Nat.cast_add, Nat.cast_mul,
    Nat.cast_one, Nat.cast_ofNat]
  have hl : ((⌊T⌋.toNat : ℕ) : ℝ) ≤ T := by
    have hcast : (⌊T⌋.toNat : ℤ) = ⌊T⌋ := Int.toNat_of_nonneg hp
    calc
      ((⌊T⌋.toNat : ℕ) : ℝ) = (⌊T⌋ : ℤ) := by exact_mod_cast hcast
      _ ≤ T := Int.floor_le T
  gcongr
  linarith only [hT, hl]

end ExponentialGraph
