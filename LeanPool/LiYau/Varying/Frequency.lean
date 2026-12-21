/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Varying.Resolve

/-! # Uniform control of the Fourier transform of the smoothed family -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric Real
open scoped Distributions ContDiff
namespace LiYau.Varying
noncomputable section
open Subelliptic
variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {K : TopologicalSpace.Compacts E}
local notation "D" => 𝓓_{K}(E, ℝ)
open Subelliptic.Localizer (Near Uniform)
local notation "B" => E × E
local notation "A" => ℝ → (E × E) → ℝ
variable {n : ℕ} {r : ℝ} {z : E × E}
variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
  [MeasurableSpace H] [BorelSpace H] (e : H ≃L[ℝ] E)
local notation "λ₀" => Measure.map e (volume : Measure H)
local notation "F" => ℝ → 𝓓_{K}(E, ℝ)
open FourierTransform
open Subelliptic.Localizer (pull repeatD directions uniform_fourier repeat_frequency
  Weak near_origin enough_gains choose_scale convolve_norm trade)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem repeat_mem (v : E) {u : F} {W : Set (F)} (h : u ∈ W) (n : ℕ) :
    repeatD v u n ∈ tower W n := by
  induction n with
  | zero => exact h
  | succ n ih => exact Derived.field ih (fixed (Localizer.fixed v))

omit [FiniteDimensional ℝ E] in
theorem upper {W : Set (F)} {s : ℝ} {u : F} (m : u ∈ W) (h : Order λ₀ s (tower W n)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r ≥ 1, ∀ ξ : H, ξ ≠ 0 →
      ‖ξ‖^n * ‖𝓕 (pull e (u r)) ξ‖ ≤ C * r^s := by
  obtain ⟨S,j⟩ := directions H
  choose C p t using fun v : H => uniform_fourier e (h _ (repeat_mem (e v) m n))
  refine ⟨∑ v ∈ S, C v,Finset.sum_nonneg (fun v _ => p v),fun r l ξ d => ?_⟩
  obtain ⟨v,k,a⟩ := j ξ d
  calc
    _ ≤ (2 * π * |inner ℝ ξ v|)^n * ‖𝓕 (pull e (u r)) ξ‖ := by gcongr
    _ ≤ C v * r^s := by rw [← repeat_frequency]; exact t v r l ξ
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (Finset.single_le_sum (fun w _ => p w) k) (Real.rpow_nonneg (by linarith) _)
end
end LiYau.Varying
