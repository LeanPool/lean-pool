/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.PrimeTwist.RawBounds
public import LeanPool.OrdinaryChowla.PrimeTwist.TestHeight
public import LeanPool.OrdinaryChowla.CentralLift.Terminal

/-!
# Fitting the strip estimates to the density left by the lifts

The surviving density beats a fixed negative power of the prime
count. The height needed for the strip tests is bounded by a fixed
constant times the square root of the ambient scale.
-/

@[expose] public noncomputable section

open Complex MeasureTheory Filter Topology
open scoped ArithmeticFunction.vonMangoldt

namespace Chowla.PrimeTwist.Spectrum
open Finset
open scoped ComplexConjugate

open Chowla.Lift Chowla.Paths Chowla

variable {r N A : ℕ} {d K Y ρ : ℝ}

/-- Maximal small-loss exponent used for the chart error. -/
def smallLoss (r : ℕ) : ℝ := 1 / (4 * ((r : ℝ) + 1))

theorem smallLoss_pos (r : ℕ) : 0 < smallLoss r := by unfold smallLoss; positivity

theorem smallLoss_le (r : ℕ) : smallLoss r ≤ 1 := by
  rw [smallLoss, div_le_iff₀ (by positivity)]
  linarith [Nat.cast_nonneg (α := ℝ) r]

theorem smallLoss_mul (r : ℕ) : smallLoss r * (r : ℝ) ≤ 1 / 4 := by
  rw [smallLoss, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  linarith

/-- Enlarged error at unit input size. -/
def sampleLoss (N A : ℕ) := enlargedError N A 1

theorem sampleLoss_one (N A : ℕ) : 1 ≤ sampleLoss N A := enlargedError_ge _ _ zero_le_one

theorem enlargedError_eq (N A : ℕ) (hK : 0 ≤ K) :
    enlargedError N A K = sampleLoss N A * K := by
  rw [sampleLoss, enlargedError, enlargedError, max_mul_of_nonneg _ _ hK]
  congr 1 <;> ring

/-- Constant controlling the number and cost of tests in the geometric estimate. -/
def testConst (r N A : ℕ) :=
  (32 * ((r : ℝ) + 1) * sampleLoss N A + 1) ^ r *
    (48 * ((A : ℝ) + 1) * detectionMain + 2)

theorem testHeight_power (hY : 1 ≤ Y) (hK : 1 ≤ K) (hk : K ≤ Y ^ smallLoss r)
    (hρ : Y ^ (-(1 : ℝ) / 4) ≤ ρ) (N A : ℕ) :
    testHeight r A (enlargedError N A K) ρ ≤ testConst r N A * Y ^ ((1 : ℝ) / 2) := by
  have hy := zero_lt_one.trans_le hY
  have hρ' : 0 < ρ := lt_of_lt_of_le (by positivity) hρ
  have hs := sampleLoss_one N A
  have hs₀ := zero_lt_one.trans_le hs
  have hk₀ := zero_le_one.trans hK
  have hh := detectionMain_pos
  let M := 32 * ((r : ℝ) + 1) * sampleLoss N A + 1
  let L := 48 * ((A : ℝ) + 1) * detectionMain + 2
  have hm : 32 * ((r : ℝ) + 1) * enlargedError N A K + 1 ≤ M * Y ^ smallLoss r := by
    rw [enlargedError_eq _ _ hk₀]
    unfold M
    rw [add_mul, one_mul, mul_assoc (32 * _)]
    exact add_le_add (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hk hs₀.le) (by positivity)) (hK.trans hk)
  have hl : 48 * ((A : ℝ) + 1) * detectionMain / ρ + 2 ≤ L * Y ^ ((1 : ℝ) / 4) := by
    have hρ₁ : 1 / ρ ≤ Y ^ ((1 : ℝ) / 4) := by
      have h := one_div_le_one_div_of_le (by positivity) hρ
      rw [neg_div, Real.rpow_neg hy.le, one_div (Y ^ ((1 : ℝ) / 4))⁻¹, inv_inv] at h
      exact h
    unfold L
    rw [add_mul, div_eq_mul_one_div]
    exact add_le_add (mul_le_mul_of_nonneg_left hρ₁ (by positivity))
      (le_mul_of_one_le_right (by norm_num) (Real.one_le_rpow hY (by norm_num)))
  have he := hK.trans (enlargedError_ge N A hk₀)
  have hm₀ : 0 ≤ M := by unfold M; positivity
  have hl₀ : 0 ≤ L := by unfold L; positivity
  have he₀ := zero_le_one.trans he
  refine (testHeight_le r A hρ' he).trans ?_
  calc
    _ ≤ (M * Y ^ smallLoss r) ^ r * (L * Y ^ ((1 : ℝ) / 4)) :=
      mul_le_mul (pow_le_pow_left₀ (by positivity) hm _) hl (by positivity) (by positivity)
    _ = testConst r N A * Y ^ (smallLoss r * r + (1 : ℝ) / 4) := by
      rw [mul_pow, Real.rpow_add hy, Real.rpow_mul_natCast hy.le]
      change _ = M ^ r * L * _
      ring
    _ ≤ _ := by
      have hc : 0 ≤ testConst r N A := mul_nonneg (pow_nonneg hm₀ _) hl₀
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hY (by linarith [smallLoss_mul r])) hc

theorem eventually_geometry_budget (r N A : ℕ) :
    ∀ᶠ Y : ℝ in atTop, ∀ K ρ : ℝ, 1 ≤ K → K ≤ Y ^ smallLoss r → Y ^ (-(1 : ℝ) / 4) ≤ ρ →
      testHeight r A (enlargedError N A K) ρ ≤ Y := by
  have he := Paths.absorb (show (1 : ℝ) / 2 < 1 by norm_num) (testConst r N A)
  filter_upwards [eventually_ge_atTop 1, he] with Y hY he
  intro K ρ hK hk hρ
  exact (testHeight_power hY hK hk hρ N A).trans (by simpa using he)

theorem eventually_side_budget (A : ℕ) :
    ∀ᶠ N : ℝ in atTop, ∀ d : ℝ, 0 < d → d ≤ 1 → N ^ (-densityGap) ≤ 8 * d →
      48 * ((A : ℝ) + 1) * detectionError * N ^ (-(2 : ℝ) / 3) ≤ CentralLift.sideSize d ^ 2 ∧
      N ^ (-(1 : ℝ) / 4) ≤ CentralLift.sideSize d ^ 2 := by
  have h := ((bound_side 1 1 arithmeticConst_pos).div (by norm_num : (0 : ℝ) < 2)).pow 2
  have he := h.absorb (show densityGap * ((7 * 2 : ℕ) : ℝ) < 1 / 4 by unfold densityGap; norm_num)
  have hg := Paths.absorb (show -(2 : ℝ) / 3 < -(1 : ℝ) / 4 by norm_num)
    (48 * ((A : ℝ) + 1) * detectionError)
  filter_upwards [he, hg] with N he hg
  intro d hd hd' hN
  have hh : N ^ (-(1 : ℝ) / 4) ≤ CentralLift.sideSize d ^ 2 := by
    simpa only [neg_div, CentralLift.sideSize] using he d d ⟨hd, hd', by simp⟩ hN
  exact ⟨hg.trans hh, hh⟩

end Chowla.PrimeTwist.Spectrum
