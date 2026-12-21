/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Subelliptic.Lift

/-! # Order zero of the regularized solution space -/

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
  {ν : Measure E} {w : E → ℝ} (i : IntegrableOn w K ν)
local notation "F" => ℝ → 𝓓_{K}(E, ℝ)


/-- The set of form-domain elements admitting a lift from an admissible function on the
compact set. -/
def space (i : IntegrableOn w K ν) : Set (F) :=
  {u | ∃ a, ∃ h : Admissible K a, u = lift i h}

theorem scalable : Scalable (space i) := by
  rintro _ ⟨a,h,rfl⟩
  exact lift_lower i h

theorem stable : Stable (space i) := by
  rintro _ ⟨a,h,rfl⟩ V
  exact ⟨_,_,lift_scale i V h⟩

variable [ν.IsAddHaarMeasure]

omit [FiniteDimensional ℝ E] in
theorem size_bound {f : D} {C : ℝ} (p : ∀ x, |f x| ≤ C) :
    size ν f ≤ √(ν.real K * C ^ 2) := by
  apply Real.sqrt_le_sqrt
  rw [dot_eq,← setIntegral_eq_integral_of_forall_compl_eq_zero (s := (K : Set E))
    (fun x j => by simp [f.zero_on_compl j])]
  have : IsFiniteMeasure (ν.restrict K) :=
    isFiniteMeasure_restrict.mpr K.isCompact.measure_lt_top.ne
  calc
    _ ≤ ∫ _ in K, C ^ 2 ∂ν := by
      apply integral_mono ((f.continuous.mul f.continuous).continuousOn.integrableOn_compact
        K.isCompact) (integrable_const _)
      intro x
      simpa [sq] using (sq_le_sq.mpr ((p x).trans (le_abs_self C)))
    _ = _ := by rw [setIntegral_const,smul_eq_mul]

theorem order : Order ν 0 (space i) := by
  rintro _ ⟨a,h,rfl⟩
  obtain ⟨C,p,b⟩ := h.bound
  refine ⟨√(ν.real K * ((∫ y in K, |w y| ∂ν) * C)^2),Real.sqrt_nonneg _,fun r l => ?_⟩
  rw [abs_of_nonneg (show 0 ≤ size ν (lift i h r) from Real.sqrt_nonneg _),Real.rpow_zero,mul_one]
  apply size_bound
  intro x
  rw [lift_apply,average,← Real.norm_eq_abs,← integral_mul_const]
  refine (norm_integral_le_integral_norm _).trans (integral_mono ?_ (i.abs.mul_const C) ?_)
  · exact (weighted_integrable i ((h.smooth r).continuous.comp
      (continuous_const.prodMk continuous_id))).norm
  intro y
  simp only [Real.norm_eq_abs,abs_mul]
  exact mul_le_mul_of_nonneg_left (b r l _) (abs_nonneg _)

end Localizer
end
end LiYau.Subelliptic
