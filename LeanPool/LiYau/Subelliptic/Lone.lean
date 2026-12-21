/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Subelliptic.Frequency

/-! # Fourier bounds from L² control on a fixed compact support -/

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

variable {ν : Measure E} [ν.IsAddHaarMeasure]

omit [FiniteDimensional ℝ E] in
theorem lone (f : D) {R C : ℝ} (p : 0 < R) (h : size ν f ≤ C * R) :
    (∫ x, |f x| ∂ν) ≤ (ν.real K + C^2) * R := by
  have m : IsFiniteMeasure (ν.restrict K) :=
    isFiniteMeasure_restrict.mpr K.isCompact.measure_lt_top.ne
  have a : IntegrableOn (fun x => |f x|) K ν :=
    f.continuous.abs.continuousOn.integrableOn_compact K.isCompact
  have b : IntegrableOn (fun x => f x * f x) K ν :=
    (f.continuous.mul f.continuous).continuousOn.integrableOn_compact K.isCompact
  have i : (∫ x in K, |f x| * R ∂ν) ≤ ∫ x in K, R^2 + f x * f x ∂ν := by
    refine integral_mono (a.mul_const R) ((integrable_const _).add b) ?_
    intro x
    dsimp
    nlinarith [sq_nonneg (|f x| - R),sq_abs (f x),sq_nonneg R,sq_nonneg (f x)]
  rw [integral_mul_const,integral_add (integrable_const _) b,setIntegral_const,smul_eq_mul,
    setIntegral_eq_integral_of_forall_compl_eq_zero (fun x j => by simp [f.zero_on_compl j]),
    setIntegral_eq_integral_of_forall_compl_eq_zero (fun x j => by simp [f.zero_on_compl j]),
    ← dot_eq,← size_sq] at i
  apply le_of_mul_le_mul_right _ p
  have d := pow_le_pow_left₀ (size_pos f) h 2
  nlinarith only [d,i]

omit [FiniteDimensional ℝ E] in
theorem uniform_fourier {u : F} {s : ℝ} (h : Growth λ₀ s u) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r ≥ 1, ∀ ξ : H, ‖𝓕 (pull e (u r)) ξ‖ ≤ C * r^s := by
  have := e.isAddHaarMeasure_map (volume : Measure H)
  obtain ⟨C,p,t⟩ := h
  refine ⟨(λ₀).real K + C^2,by positivity,fun r l ξ => ?_⟩
  have b : size λ₀ (u r) ≤ C * r^s := (le_abs_self _).trans (t r l)
  have d := lone (u r) (Real.rpow_pos_of_pos (by linarith : 0 < r) s) b
  rw [integral_map e.continuous.measurable.aemeasurable
    (u r).continuous.abs.aestronglyMeasurable] at d
  refine (Real.norm_fourier_le_integral_norm _ _).trans ?_
  simpa only [pull,Complex.norm_real,Real.norm_eq_abs] using d

end Localizer
end
end LiYau.Subelliptic
