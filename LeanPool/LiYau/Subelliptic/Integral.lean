/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Subelliptic.Support

/-! # Smooth parameter integrals with a locally integrable weight -/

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

universe u v
variable {F : Type v} [NormedAddCommGroup F] [NormedSpace ℝ F] {g : (E × E) → F}

/-- The derivative of the two-variable function with respect to its first coordinate. -/
def partialX (g : (B) → F) (z : B) : E →L[ℝ] F :=
  (fderiv ℝ g z).comp (ContinuousLinearMap.inl ℝ E E)

theorem partial_smooth (c : ContDiff ℝ ∞ g) : ContDiff ℝ ∞ (partialX g) :=
  (c.fderiv_right (by simp)).clm_comp contDiff_const

theorem partial_spec (c : ContDiff ℝ ∞ g) (x y : E) :
    HasFDerivAt (fun z => g (z,y)) (partialX g (x,y)) x :=
  (c.differentiable (by simp) (x,y)).hasFDerivAt.comp x
    ((hasFDerivAt_id (𝕜 := ℝ) x).prodMk (hasFDerivAt_const (𝕜 := ℝ) y x))

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {ν : Measure E} {w : E → ℝ}
  (i : IntegrableOn w K ν)
include i

theorem weighted_integrable {h : E → F} (c : Continuous h) :
    IntegrableOn (fun y => w y • h y) K ν := by
  obtain ⟨C,m⟩ := K.isCompact.exists_bound_of_continuousOn c.continuousOn
  exact i.smul_bdd C c.aestronglyMeasurable ((ae_restrict_mem K.isCompact.measurableSet).mono m)


theorem weighted_deriv (c : ContDiff ℝ ∞ g) (x : E) :
    HasFDerivAt (fun z => ∫ y in K, w y • g (z,y) ∂ν)
      (∫ y in K, w y • partialX g (x,y) ∂ν) x := by
  obtain ⟨C,h⟩ := ((isCompact_closedBall x 1).prod K.isCompact).exists_bound_of_continuousOn
    (partial_smooth c).continuous.continuousOn
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F := fun z y => w y • g (z,y)) (F' := fun z y => w y • partialX g (z,y))
    (closedBall_mem_nhds x one_pos) (Eventually.of_forall fun z =>
      (weighted_integrable i (c.continuous.comp
        (continuous_const.prodMk continuous_id))).aestronglyMeasurable)
    (weighted_integrable i (c.continuous.comp (continuous_const.prodMk continuous_id)))
    (weighted_integrable i ((partial_smooth c).continuous.comp
      (continuous_const.prodMk continuous_id))).aestronglyMeasurable ?_ (i.norm.mul_const C) ?_
  · filter_upwards [ae_restrict_mem K.isCompact.measurableSet] with y j z t
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_left (h (z,y) ⟨t,j⟩) (norm_nonneg _)
  exact ae_of_all _ fun y z _ => (partial_spec c z y).const_smul _


omit i [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem weighted_nat {E : Type u} {G : Type (max u v)} [NormedAddCommGroup G] [NormedSpace ℝ G]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    {K : TopologicalSpace.Compacts E} {ν : Measure E} {w : E → ℝ} (j : IntegrableOn w K ν)
    (n : ℕ) {g : E × E → G} (c : ContDiff ℝ ∞ g) :
    ContDiff ℝ n (fun z => ∫ y in K, w y • g (z,y) ∂ν) := by
  induction n generalizing G with
  | zero =>
    rw [Nat.cast_zero,contDiff_zero]
    exact continuous_iff_continuousAt.mpr fun x => (weighted_deriv j c x).continuousAt
  | succ n ih =>
    rw [Nat.cast_succ,contDiff_succ_iff_fderiv]
    refine ⟨fun x => (weighted_deriv j c x).differentiableAt,by simp,?_⟩
    rw [funext fun x => (weighted_deriv j c x).fderiv]
    exact ih (partial_smooth c)

theorem weighted_smooth (c : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ (fun z => ∫ y in K, w y • g (z,y) ∂ν) := by
  apply contDiff_infty.mpr
  intro n
  cases n with
  | zero =>
    rw [Nat.cast_zero,contDiff_zero]
    exact continuous_iff_continuousAt.mpr fun x => (weighted_deriv i c x).continuousAt
  | succ n =>
    rw [Nat.cast_succ,contDiff_succ_iff_fderiv]
    refine ⟨fun x => (weighted_deriv i c x).differentiableAt,by simp,?_⟩
    rw [funext fun x => (weighted_deriv i c x).fderiv]
    exact weighted_nat i n (partial_smooth c)

end Localizer
end
end LiYau.Subelliptic
