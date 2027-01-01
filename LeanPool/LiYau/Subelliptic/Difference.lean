/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Subelliptic.Jet

/-! # Cancellation of the scale in simultaneous derivatives -/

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

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {g : E → F}

/-- The scaled difference of function values at the two coordinates. -/
def delta (g : E → F) (r : ℝ) (z : B) : F := r • (g z.1 - g z.2)
/-- The derivative of a function along the given smooth vector field. -/
def along (V : VF E) (g : E → F) (x : E) := fderiv ℝ g x (V.val x)

theorem along_smooth (V : VF E) (c : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ (along V g) := (c.fderiv_right (by simp)).clm_apply V.property

theorem delta_smooth (r : ℝ) (c : ContDiff ℝ ∞ g) : ContDiff ℝ ∞ (delta g r) :=
  ((c.comp contDiff_fst).sub (c.comp contDiff_snd)).const_smul _

theorem delta_diff (c : ContDiff ℝ ∞ g) (r : ℝ) (z v : B) :
    fderiv ℝ (delta g r) z v = r • (fderiv ℝ g z.1 v.1 - fderiv ℝ g z.2 v.2) := by
  have t := c.differentiable (by simp)
  have a := (t z.1).hasFDerivAt.comp z (hasFDerivAt_fst (𝕜 := ℝ))
  have b := (t z.2).hasFDerivAt.comp z (hasFDerivAt_snd (𝕜 := ℝ))
  exact congrArg (fun l : (B) →L[ℝ] F => l v) ((a.sub b).const_smul r).fderiv

theorem cancel (V : VF E) {g : E → ℝ} (c : ContDiff ℝ ∞ g) :
    diag V (delta g) = delta (along V g) := by
  funext r z
  exact delta_diff c r z (shift V z)

theorem Jet.delta {g : E → ℝ} (c : ContDiff ℝ ∞ g) : Jet K n (delta g) := by
  have t (g : E → ℝ) (c : ContDiff ℝ ∞ g) : Uniform K (Localizer.delta g) := by
    obtain ⟨L,h⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact K.isCompact
      ((c.of_le (show 1 ≤ ∞ by simp)).locallyLipschitz.locallyLipschitzOn)
    refine ⟨fun r => delta_smooth r c,L,by positivity,?_⟩
    intro r j z i
    have d := h.norm_sub_le i.1 i.2.1
    rw [Localizer.delta,smul_eq_mul,abs_mul,abs_of_pos (by linarith : 0 < r)]
    refine (mul_le_mul_of_nonneg_left d (by linarith : 0 ≤ r)).trans ?_
    rw [mul_left_comm]
    exact mul_le_of_le_one_right (by positivity) i.2.2
  induction n generalizing g with
  | zero => exact t _ c
  | succ n ih =>
    refine ⟨t _ c,fun V => ⟨by rw [cancel V c]; exact ih (along_smooth V c),?_⟩⟩
    have h : scaled V (Localizer.delta g) =
        (fun r _ => r⁻¹ * r) * (fun _ z => along V g z.1) := by
      funext r z
      simp only [scaled,derivK,delta_diff c,left,along,Pi.mul_apply,map_zero,sub_zero,smul_eq_mul,
        mul_assoc]
    rw [h]
    exact (Jet.scalar (fun r p => by simp [inv_mul_cancel₀ (by linarith : r ≠ 0)])).mul
      (Jet.smooth ((along_smooth V c).comp contDiff_fst))

end Localizer
end
end LiYau.Subelliptic
