/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh contributors
-/
module
public import LeanPool.C182DirectionalRank.C182Rank.TransverseSinc
public import Mathlib.Analysis.Fourier.Convolution
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Eq14 Sinc Fixed Padding Fourier -/

public section
noncomputable section
open Set Filter MeasureTheory ContinuousLinearMap
open scoped Convolution FourierTransform Pointwise

namespace C181Broader

/-- (m+1)-fold convolution of the exact normalized cycle-frequency box,
which is the Fourier producer of the real physical sinc power. -/
@[expose] def eq14SincCycleCoeff (a : ℝ) : ℕ → ℝ → ℂ
  | 0 => C182Rank.sincBox a
  | n + 1 => eq14SincCycleCoeff a n ⋆[ContinuousLinearMap.mul ℂ ℂ] C182Rank.sincBox a

private theorem eq14_sinc_cycle_box_support (a : ℝ) :
    Function.support (C182Rank.sincBox a) ⊆ Icc (-a) a := by
  intro x hx
  by_contra hx'
  exact hx (C182Rank.sincBox_zeros a x hx')

/-- Actual repeated convolution has the honest cycle-frequency bandwidth
(m+1)a and its inverse transform is the literal physical sinc power. -/
theorem eq14_sinc_cycle_coefficient_readback {a : ℝ} (ha : 0 < a) (m : ℕ) :
    Integrable (eq14SincCycleCoeff a m) ∧
    Function.support (eq14SincCycleCoeff a m) ⊆ Icc (-((m + 1 : ℕ) : ℝ) * a) (((m + 1 : ℕ) : ℝ) *
      a) ∧
    ∀ x : ℝ, (𝓕⁻ (eq14SincCycleCoeff a m) : ℝ → ℂ) x =
      ((C182Rank.sincWindow a x : ℝ) : ℂ)^(m + 1) := by
  induction m with
  | zero =>
    refine ⟨C182Rank.sincBox_L1 a, ?_, ?_⟩
    · simpa only [Nat.zero_add, Nat.cast_one, one_mul, neg_mul, eq14SincCycleCoeff] using
      eq14_sinc_cycle_box_support a
    · intro x
      simpa only [Nat.zero_add, pow_one, eq14SincCycleCoeff] using C182Rank.sincBox_inverse ha x
  | succ m ih =>
    let B := ContinuousLinearMap.mul ℂ ℂ
    let f := eq14SincCycleCoeff a m
    let g := C182Rank.sincBox a
    obtain ⟨hI, hS, hRead⟩ := ih
    refine ⟨hI.integrable_convolution B (C182Rank.sincBox_L1 a), ?_, ?_⟩
    · have hAdd : Function.support (f ⋆[B] g) ⊆
          Icc (-((m + 1 : ℕ) : ℝ) * a) (((m + 1 : ℕ) : ℝ) * a) + Icc (-a) a :=
        (support_convolution_subset B).trans (Set.add_subset_add hS (eq14_sinc_cycle_box_support
          a))
      intro x hx
      rcases hAdd hx with ⟨y, hy, z, hz, rfl⟩
      have hyl : -((m : ℝ) + 1) * a ≤ y := by simpa only [Nat.cast_add, Nat.cast_one] using hy.1
      have hyu : y ≤ ((m : ℝ) + 1) * a := by simpa only [Nat.cast_add, Nat.cast_one] using hy.2
      constructor <;> push_cast <;> nlinarith only [hyl, hyu, hz.1, hz.2]
    · intro x
      change (𝓕⁻ (f ⋆[B] g) : ℝ → ℂ) x =
        ((C182Rank.sincWindow a x : ℝ) : ℂ)^(m + 1 + 1)
      calc
        _ = (𝓕⁻ f : ℝ → ℂ) x * (𝓕⁻ g : ℝ → ℂ) x := by
          simp only [Real.fourierInv_eq_fourier_neg]
          exact Real.fourier_mul_convolution_eq hI (C182Rank.sincBox_L1 a) (-x)
        _ = _ := by
          rw [show (𝓕⁻ f : ℝ → ℂ) x = _ from hRead x,
            show (𝓕⁻ g : ℝ → ℂ) x = _ from C182Rank.sincBox_inverse ha x]
          exact (pow_succ ((C182Rank.sincWindow a x : ℝ) : ℂ) (m + 1)).symm

/-- Set the box half-width to b/(2n+2) before taking the even power. Its
actual Fourier support then lies in the fixed cycle padding [-b,b], not a
band growing with the power. -/
theorem eq14_fixed_padding_sinc_even_power {b : ℝ} (hb : 0 < b) (n : ℕ) :
    ∃ f : ℝ → ℂ, Integrable f ∧ Function.support f ⊆ Icc (-b) b ∧
      ∀ x : ℝ, (𝓕⁻ f : ℝ → ℂ) x =
        (Real.sinc (2 * Real.pi * (b / ((2 * n + 2 : ℕ) : ℝ)) * x) : ℂ)^(2 * n + 2) := by
  have hN₀ : (0 : ℝ) < ((2 * n + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < 2 * n + 2)
  let a := b / ((2 * n + 2 : ℕ) : ℝ)
  obtain ⟨hI, hS, hRead⟩ := eq14_sinc_cycle_coefficient_readback (div_pos hb hN₀) (2 * n + 1)
  have hMul : ((2 * n + 2 : ℕ) : ℝ) * a = b := by
    dsimp [a]
    field_simp [hN₀.ne']
  refine ⟨eq14SincCycleCoeff a (2 * n + 1), hI, ?_ , ?_⟩
  · have hW : (((2 * n + 1 + 1 : ℕ) : ℝ) * a) = b := by simpa only [Nat.add_assoc] using hMul
    rw [← hW, ← neg_mul]
    exact hS
  · intro x
    simpa only [C182Rank.sincWindow, Nat.add_assoc] using hRead x

end C181Broader
