/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Varying.Kernel

/-! # A stable family of smoothed solutions with uniform L² norm -/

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
variable {a b : ℝ → (E × E) → ℝ} {n : ℕ} {r : ℝ} {z : E × E}
variable {H : ℝ → ℝ → (E × E) → ℝ}
variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {ν : Measure E} {w : ℝ → E → ℝ} (i : ∀ r, IntegrableOn (w r) K ν)
local notation "F" => ℝ → 𝓓_{K}(E, ℝ)

/-- Average the diagonal of a controlled kernel against the corresponding weight. -/
def lift (h : Controlled K H) : F := fun r => Localizer.lift (i r) (h.each r) r

/-- The families represented as lifts of controlled kernels. -/
def space (i : ∀ r, IntegrableOn (w r) K ν) : Set (F) :=
  {u | ∃ H, ∃ h : Controlled K H, u = lift i h}

theorem stable : Stable (space i) := by
  rintro _ ⟨H,h,rfl⟩ V
  refine ⟨_,h.scale V,?_⟩
  ext r x
  change r⁻¹ * diff (V.val r) (Localizer.lift (i r) (h.each r) r) x =
    Localizer.average K ν (w r) (Localizer.scaled (V.val r) (H r) r) x
  rw [Localizer.lift_diff]
  unfold Localizer.average Localizer.scaled
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with y
  ring

theorem scalable : Scalable (space i) := by
  rintro _ ⟨H,h,rfl⟩
  let m : A := fun r _ => r⁻¹
  have g : ∀ r : ℝ, 1 ≤ r → |r⁻¹| ≤ 1 := fun r l => by
    rw [abs_of_pos (inv_pos.mpr (by linarith))]
    exact inv_le_one_of_one_le₀ l
  have d : Controlled K (fun r => m * H r) :=
    ⟨fun r => (h.each r).mul (fun _ => Localizer.Jet.scalar g),
      fun n => (Jet.scalar g).mul (h.jet n)⟩
  refine ⟨_,d,?_⟩
  ext r x
  change r⁻¹ * Localizer.average K ν (w r) (H r r) x =
    Localizer.average K ν (w r) ((m * H r) r) x
  unfold Localizer.average
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with y
  simp [m,mul_left_comm]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem Controlled.bound (h : Controlled K H) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r ≥ 1, ∀ z, |H r r z| ≤ C := by
  obtain ⟨C,p,b⟩ := (h.jet 0).uniform.2
  refine ⟨C,p,fun r j z => ?_⟩
  by_cases t : H r r z = 0
  · simpa [t] using p
  exact b r j z ((h.each r).2 r t)

variable [ν.IsAddHaarMeasure]

theorem order (m : ∀ r, (∫ y in K, |w r y| ∂ν) ≤ 1) : Order ν 0 (space i) := by
  rintro _ ⟨H,h,rfl⟩
  obtain ⟨C,p,b⟩ := h.bound
  refine ⟨√(ν.real K * C^2),Real.sqrt_nonneg _,fun r l => ?_⟩
  rw [abs_of_nonneg (show 0 ≤ size ν (lift i h r) from Real.sqrt_nonneg _),Real.rpow_zero,mul_one]
  apply Localizer.size_bound
  intro x
  apply le_trans _ (mul_le_of_le_one_left p (m r))
  change |Localizer.average K ν (w r) (H r r) x| ≤ _
  rw [Localizer.average,← Real.norm_eq_abs,← integral_mul_const]
  refine (norm_integral_le_integral_norm _).trans (integral_mono ?_ ((i r).abs.mul_const C) ?_)
  · exact (Localizer.weighted_integrable (i r) (((h.each r).smooth r).continuous.comp
      (continuous_const.prodMk continuous_id))).norm
  intro y
  simp only [Real.norm_eq_abs,abs_mul]
  exact mul_le_mul_of_nonneg_left (b r l _) (abs_nonneg _)

end
end LiYau.Varying
