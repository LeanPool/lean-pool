/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import Mathlib.Analysis.Real.Pi.Bounds
public import LeanPool.LiYau.Subelliptic.Lone

/-! # Uniform bounds in the frequency variable by a finite covering of its unit sphere -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric Real
open scoped Distributions ContDiff
namespace LiYau.Subelliptic
noncomputable section
variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {K : TopologicalSpace.Compacts E}
local notation "D" => 𝓓_{K}(E, ℝ)
local notation "B" => E × E
local notation "A" => ℝ → (E × E) → ℝ
variable {a b : ℝ → (E × E) → ℝ} {n : ℕ} {r : ℝ} {z : E × E}
namespace Localizer
variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
  [MeasurableSpace H] [BorelSpace H] (e : H ≃L[ℝ] E)
local notation "λ₀" => Measure.map e (volume : Measure H)
local notation "F" => ℝ → 𝓓_{K}(E, ℝ)
open FourierTransform

theorem directions (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [FiniteDimensional ℝ H] :
    ∃ S : Finset H, ∀ ξ : H, ξ ≠ 0 → ∃ v ∈ S, ‖ξ‖ ≤ 2 * π * |inner ℝ ξ v| := by
  let U := fun v : H => {x : H | 1 < 2 * π * |inner ℝ x v|}
  have t : sphere (0 : H) 1 ⊆ ⋃ v, U v := by
    intro x h
    rw [mem_sphere,dist_zero_right] at h
    refine mem_iUnion.mpr ⟨x,?_⟩
    change 1 < 2 * π * |inner ℝ x x|
    rw [real_inner_self_eq_norm_sq,h]
    norm_num
    linarith [Real.pi_gt_three]
  obtain ⟨S,j⟩ := (isCompact_sphere _ _).elim_finite_subcover U
    (fun v => isOpen_lt continuous_const (by fun_prop)) t
  refine ⟨S,fun ξ n => ?_⟩
  have p := norm_pos_iff.mpr n
  have k : ‖ξ‖⁻¹ • ξ ∈ sphere (0 : H) 1 := by
    rw [mem_sphere,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity),
      inv_mul_cancel₀ p.ne']
  obtain ⟨v,h⟩ := mem_iUnion.mp (j k)
  obtain ⟨m,l⟩ := mem_iUnion.mp h
  refine ⟨v,m,?_⟩
  change 1 < 2 * π * |inner ℝ (‖ξ‖⁻¹ • ξ) v| at l
  rw [real_inner_smul_left,abs_mul,abs_of_pos (by positivity : 0 < ‖ξ‖⁻¹),
    mul_left_comm,← div_eq_inv_mul,lt_div_iff₀ p,one_mul] at l
  exact l.le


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

end Localizer
end
end LiYau.Subelliptic
