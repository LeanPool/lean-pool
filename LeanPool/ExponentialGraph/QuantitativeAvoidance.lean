/-
Copyright (c) 2026 Quanyu Tang, Lei Wu, and Shenhao Xu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quanyu Tang, Lei Wu, and Shenhao Xu
-/

/- Modified by Lean Pool for its pinned Lean and Mathlib versions. -/

module

public import LeanPool.ExponentialGraph.FiberAvoidance
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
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
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Tactic.Measurability.Init
import Mathlib.Tactic.TypeStar

/-! # Quantitative arithmetic avoidance from an image-count estimate -/

public section
namespace ExponentialGraph
open Finset

/-- A bound of the form `A * (H+1)^r` on the number of images in every
integral box, together with a projection on `j` coordinates for the excluded
subspace, yields an integral relation with coefficient radius at most
`A^(1/(N-r-j))`. This isolates the exact image-count input required by the
avoidance argument; it does not assert an image count for an evaluation map. -/
theorem exists_small_difference {ι A : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq A]
    (f : (ι → ℤ) → A) (V : Submodule ℚ (ι → ℚ)) (s : Finset ι) (r t B : ℕ)
    (ht : 0 < t) (hB : 1 ≤ B) (hN : Fintype.card ι = r + s.card + t)
    (hinj : ∀ v ∈ V, (∀ i ∈ s, v i = 0) → v = 0)
    (himage : ∀ H : ℕ, ((Finset.Icc (0 : ι → ℤ) (fun _ ↦ (H : ℤ))).image f).card ≤
      B * (H + 1) ^ r) :
    ∃ x y : ι → ℤ, (∀ i, |(x i : ℝ) - (y i : ℝ)| ≤ (B : ℝ) ^ (1 / (t : ℝ))) ∧
      f x = f y ∧ (fun i ↦ (x i : ℚ) - (y i : ℚ)) ∉ V := by
  classical
  let X := (B : ℝ) ^ (1 / (t : ℝ))
  let H := ⌊X⌋₊
  have hX : 0 ≤ X := by positivity
  have hH : (H : ℝ) ≤ X := Nat.floor_le hX
  have hlt : X < (H : ℝ) + 1 := Nat.lt_floor_add_one _
  have hpow : X ^ t = (B : ℝ) := by
    dsimp [X]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg B), one_div,
      inv_mul_cancel₀ (by exact_mod_cast ht.ne'), Real.rpow_one]
  have hBc : B < (H + 1) ^ t := by
    have hrl : X ^ t < ((H : ℝ) + 1) ^ t := pow_lt_pow_left₀ hlt hX ht.ne'
    rw [hpow] at hrl
    exact_mod_cast hrl
  have hc : ((Finset.Icc (0 : ι → ℤ) (fun _ ↦ (H : ℤ))).image f).card *
      (H + 1) ^ s.card < (H + 1) ^ Fintype.card ι := by
    calc
      _ ≤ B * (H + 1) ^ r * (H + 1) ^ s.card := Nat.mul_le_mul_right _ (himage H)
      _ = (H + 1) ^ (r + s.card) * B := by rw [pow_add]; ac_rfl
      _ < (H + 1) ^ (r + s.card) * (H + 1) ^ t :=
        Nat.mul_lt_mul_of_pos_left hBc (by positivity)
      _ = _ := by rw [← pow_add, hN]
  obtain ⟨x, y, hxy, hf, hv⟩ := exists_difference_outside_of_card f H s V hinj hc
  refine ⟨x, y, fun i ↦ ?_, hf, hv⟩
  have hi : |(x i : ℝ) - (y i : ℝ)| ≤ (H : ℝ) := by exact_mod_cast hxy i
  exact hi.trans hH

end ExponentialGraph
