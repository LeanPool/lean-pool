/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Subelliptic.Convolve

/-! # Trading repeated fractional gains for arbitrary integer powers -/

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

theorem trade {N d n : ℕ} {ε L C c x u v : ℝ} (l : 1 ≤ L)
    (t : r = L * (1 + x)) (h : 1 ≤ x) (p : 0 < c) (q : 0 ≤ u) (b : c ≤ v)
    (m : ((N + d : ℕ) : ℝ) ≤ n * ε)
    (a : x ^ n * (u * ((r ^ d)⁻¹ * v)) ≤ C * r ^ ((n : ℝ) * (1 - ε))) :
    (1 + x) ^ N * u ≤ (2 * L) ^ n * C / c := by
  have y : 0 < x := by linarith
  have f : 1+x ≤ r := by rw [t]; nlinarith
  have j : 1 ≤ r := by linarith
  have k : 0 < r := by linarith
  have o : r ≤ (2*L)*x := by rw [t]; nlinarith
  have e : r^(N+d) * r^((n:ℝ)*(1-ε)) ≤ r^n := by
    rw [← Real.rpow_natCast,← Real.rpow_add k,← Real.rpow_natCast]
    apply Real.rpow_le_rpow_of_exponent_le j
    nlinarith
  rw [le_div_iff₀ p]
  apply le_of_mul_le_mul_right _ (Real.rpow_pos_of_pos k ((n:ℝ)*(1-ε)))
  calc
    _ ≤ r^(N+d) * r^((n:ℝ)*(1-ε)) * (u * ((r^d)⁻¹ * v)) := by
      rw [pow_add]
      calc
        _ ≤ r^N * u * v * r^((n:ℝ)*(1-ε)) := by gcongr
        _ = _ := by field_simp
    _ ≤ ((2*L)*x)^n * (u * ((r^d)⁻¹ * v)) := by
      have : 0 < v := by linarith
      exact mul_le_mul_of_nonneg_right (e.trans (pow_le_pow_left₀ k.le o n)) (by positivity)
    _ = (2*L)^n * (x^n * (u * ((r^d)⁻¹ * v))) := by rw [mul_pow,mul_assoc]
    _ ≤ (2*L)^n * (C * r^((n:ℝ)*(1-ε))) := by gcongr
    _ = _ := by ring


theorem enough_gains {ε : ℝ} (p : 0 < ε) (N d : ℕ) :
    ∃ n : ℕ, ((N+d : ℕ) : ℝ) ≤ n * ε := by
  obtain ⟨n,h⟩ := exists_nat_gt (((N+d : ℕ) : ℝ) / ε)
  exact ⟨n,(div_lt_iff₀ p).mp h |>.le⟩

theorem choose_scale {δ L x : ℝ} (p : 0 < δ) (l : 1 ≤ L) (h : 0 ≤ x) :
    let r := max L δ⁻¹ * (1+x)
    1 ≤ r ∧ 1 ≤ δ * r ∧ L * (1+x) ≤ r := by
  let r := max L δ⁻¹ * (1+x)
  have a : max L δ⁻¹ ≤ r :=
    le_mul_of_one_le_right (by positivity) (by linarith)
  refine ⟨l.trans ((le_max_left _ _).trans a),?_,?_⟩
  · rw [mul_comm]; exact (inv_le_iff_one_le_mul₀ p).mp ((le_max_right _ _).trans a)
  · exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)

end Localizer
end
end LiYau.Subelliptic
