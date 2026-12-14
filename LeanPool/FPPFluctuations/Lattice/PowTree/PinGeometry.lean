/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Algebra.Order.Round

/-! Window geometry and the two-sided envelope obtained from continuation to one vertex. -/

public section

namespace FPPLattice

open MeasureTheory
open scoped ENNReal

theorem powTree_pin_penalty_ge {n t w lam : ℝ} (k a y : ℤ)
    (hlam : 0 ≤ lam) (hk : |(k : ℝ)| ≤ w / 8) (ha : |(a : ℝ) - n * t| ≤ w / 8)
    (hy : w / 3 ≤ |(y : ℝ) - k - n * t|) :
    lam * |(y : ℝ) - k - n * t| / 4 ≤ lam * |(y : ℝ) - a| := by
  have he : |(a : ℝ) - (k + n * t)| ≤ w / 4 := by
    calc
      _ = |((a : ℝ) - n * t) - k| := by ring_nf
      _ ≤ |(a : ℝ) - n * t| + |(k : ℝ)| := abs_sub _ _
      _ ≤ _ := by linarith only [hk, ha]
  have h := abs_add_le ((y : ℝ) - a) ((a : ℝ) - (k + n * t))
  have hid : (y : ℝ) - a + ((a : ℝ) - (k + n * t)) = (y : ℝ) - k - n * t := by ring
  rw [hid] at h
  have hh : |(y : ℝ) - k - n * t| / 4 ≤ |(y : ℝ) - a| := by
    linarith only [h, he, hy]
  calc
    _ = lam * (|(y : ℝ) - k - n * t| / 4) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hh hlam

theorem powTree_pin_center_mem {n t w : ℝ} (k a : ℤ)
    (hw : 0 ≤ w) (hk : |(k : ℝ)| ≤ w / 8) (ha : |(a : ℝ) - n * t| ≤ w / 8) :
    |(a : ℝ) - k - n * t| ≤ w / 3 := by
  have h := abs_sub ((a : ℝ) - n * t) (k : ℝ)
  rw [sub_right_comm] at h
  linarith only [h, hw, hk, ha]

theorem powTree_continuation_window {n t w : ℝ} (hw : 3 ≤ w) (k y : ℤ)
    (hy : |(y : ℝ) - k - n * t| ≤ w / 3) :
    |(-(y : ℝ)) - (-(round (k + 2 * n * t) : ℤ) : ℝ) - n * t| ≤ w / 2 := by
  let c := (k : ℝ) + 2 * n * t
  have he : -(y : ℝ) - (-(round c : ℤ) : ℝ) - n * t =
      -((y : ℝ) - k - n * t) - (c - (round c : ℤ)) := by
    dsimp [c]
    ring
  change |- (y : ℝ) - (-(round c : ℤ) : ℝ) - n * t| ≤ _
  rw [he]
  refine (abs_sub _ _).trans ?_
  rw [abs_neg]
  linarith only [hy, abs_sub_round c, hw]

/-- If all allowed endpoints can continue to a common vertex, the mean of the
centered total cost gives a bound for the simultaneous negative fluctuations. -/
theorem powTree_two_sided_of_continuation {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {ι : Type*} (I : Set ι) (hI : I.Nonempty) (X : ι → Ω → ℝ)
    (V U Z : Ω → ℝ) (hV : Integrable V P) (hU : Integrable U P) (hZ : Integrable Z P)
    (hmean : 0 ≤ ∫ ω, Z ω ∂P)
    (hV₀ : ∀ᵐ ω ∂P, 0 ≤ V ω)
    (hupper : ∀ᵐ ω ∂P, ∀ i ∈ I, X i ω ≤ V ω)
    (hcontinue : ∀ᵐ ω ∂P, ∀ i ∈ I, Z ω ≤ X i ω + U ω) :
    ∃ B : Ω → ℝ, Integrable B P ∧ (∀ᵐ ω ∂P, 0 ≤ B ω) ∧
      (∫ ω, B ω ∂P) ≤ 2 * (∫ ω, V ω ∂P) + (∫ ω, U ω ∂P) ∧
      ∀ᵐ ω ∂P, ∀ i ∈ I, |X i ω| ≤ B ω := by
  obtain ⟨i₀, hi₀⟩ := hI
  let B := fun ω => 2 * V ω + U ω - Z ω
  have hV₂ : Integrable (fun ω => 2 * V ω) P := hV.const_mul 2
  have hBV : ∀ᵐ ω ∂P, V ω ≤ B ω := by
    filter_upwards [hupper, hcontinue] with ω h₁ h₂
    dsimp [B]
    linarith only [h₁ i₀ hi₀, h₂ i₀ hi₀]
  refine ⟨B, (hV₂.add hU).sub hZ, ?_, ?_, ?_⟩
  · filter_upwards [hV₀, hBV] with ω h₁ h₂
    exact h₁.trans h₂
  · dsimp [B]
    rw [integral_sub (f := fun ω => 2 * V ω + U ω) (hV₂.add hU) hZ,
      integral_add hV₂ hU, integral_const_mul]
    linarith only [hmean]
  · filter_upwards [hV₀, hBV, hupper, hcontinue] with ω h₀ h₁ h₂ h₃
    intro i hi
    refine abs_le.mpr ⟨?_, (h₂ i hi).trans h₁⟩
    dsimp [B]
    linarith only [h₀, h₃ i hi]

end FPPLattice
