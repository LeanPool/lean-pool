/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Varying.Interior

/-! # Scaling the interior estimate by local L¹ mass -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric Real FourierTransform
open scoped Distributions ContDiff
namespace LiYau.Varying
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem scale_norm (f : E → ℝ) (x : E) (n : ℕ) {c : ℝ} (p : 0 < c) :
    ‖iteratedFDeriv ℝ n (fun y => c * f y) x‖ = c * ‖iteratedFDeriv ℝ n f x‖ := by
  let L : ℝ ≃L[ℝ] ℝ :=
    (LinearEquiv.smulOfUnit (M:=ℝ) (Units.mk0 c p.ne')).toContinuousLinearEquiv
  have g : iteratedFDeriv ℝ n (fun y => c * f y) x = c • iteratedFDeriv ℝ n f x := by
    change iteratedFDeriv ℝ n (L ∘ f) x = _
    rw [L.iteratedFDeriv_comp_left]
    rfl
  rw [g,norm_smul,Real.norm_eq_abs,abs_of_pos p]

theorem remove_normalization {P : (E → ℝ) → Prop} (x : E) (n : ℕ)
    {C : ℝ} (m : (E → ℝ) → ℝ)
    (b : ∀ f, P f → m f ≤ 1 → ‖iteratedFDeriv ℝ n f x‖ ≤ C)
    (f : E → ℝ) (p : 0 ≤ m f)
    (h : ∀ a : ℝ, 0 < a → P (fun z => a * f z) ∧ m (fun z => a * f z) = a * m f) :
    ‖iteratedFDeriv ℝ n f x‖ ≤ C * m f := by
  have r : Tendsto (fun ε : ℝ => C * (m f + ε)) (𝓝[>] 0) (𝓝 (C * m f)) := by
    have t : Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
    simpa using (t.const_add (m f)).const_mul C
  apply ge_of_tendsto r
  filter_upwards [self_mem_nhdsWithin] with ε j
  have e : 0 < ε := j
  have a : 0 < (m f + ε)⁻¹ := by positivity
  obtain ⟨k,l⟩ := h _ a
  have d := b _ k (by rw [l,inv_mul_le_iff₀ (by positivity)];linarith)
  rw [scale_norm _ _ _ a,inv_mul_le_iff₀ (by positivity),mul_comm] at d
  exact d

end
end LiYau.Varying
