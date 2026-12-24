/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.Normed.Operator.BanachSteinhaus
public import LeanPool.LiYau.EvaluationClosed

/-! # Uniform boundedness turns scalar Lipschitz estimates into continuous Hilbert rows -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric BoundedContinuousFunction
namespace LiYau
noncomputable section
variable {X F : Type*} [MetricSpace X] [MeasurableSpace X] {μ : Measure X}
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
  [μ.IsOpenPosMeasure] {T : F →L[ℝ] Lp ℝ 2 μ} {u : F → X → ℝ}

omit [MeasurableSpace X] in
theorem eval_lipschitz (L : F →L[ℝ] (X →ᵇ ℝ))
    (h : ∀ v, ∃ C : ℝ, ∀ x y, |L v x - L v y| ≤ C * dist x y) :
    Continuous (fun x => (evalCLM ℝ x).comp L) := by
  let R := fun x => (evalCLM ℝ x).comp L
  let g : X × X → F →L[ℝ] ℝ := fun z => (dist z.1 z.2)⁻¹ • (R z.1 - R z.2)
  have b (v : F) : ∃ C, ∀ i, ‖g i v‖ ≤ C := by
    obtain ⟨C,j⟩ := h v
    refine ⟨max C 0,?_⟩
    rintro ⟨x,y⟩
    change ‖(dist x y)⁻¹ * (L v x - L v y)‖ ≤ _
    rw [norm_mul,Real.norm_eq_abs,abs_inv,abs_of_nonneg dist_nonneg,Real.norm_eq_abs]
    rcases eq_or_ne x y with rfl|a
    · simp
    rw [inv_mul_le_iff₀ (dist_pos.mpr a),mul_comm]
    exact (j x y).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) dist_nonneg)
  obtain ⟨C,j⟩ := banach_steinhaus b
  have k : LipschitzWith (Real.toNNReal C) R := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rcases eq_or_ne x y with rfl|a
    · simp
    have e : ‖(dist x y)⁻¹ • (R x - R y)‖ ≤ C := j (x,y)
    rw [norm_smul,Real.norm_eq_abs,abs_inv,abs_of_nonneg dist_nonneg,
      inv_mul_le_iff₀ (dist_pos.mpr a),mul_comm] at e
    rw [dist_eq_norm]
    exact e.trans (mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal C) dist_nonneg)
  exact k.continuous

theorem rows_of_lipschitz (T : F →L[ℝ] Lp ℝ 2 μ)
    (c : ∀ v, Continuous (u v)) (r : ∀ v, ⇑(T v) =ᵐ[μ] u v)
    (b : ∀ x, ∃ χ : X → ℝ, Continuous χ ∧ HasCompactSupport χ ∧
      χ =ᶠ[𝓝 x] 1 ∧ ∀ v, ∃ C : ℝ, ∀ y z, |χ y * u v y - χ z * u v z| ≤ C * dist y z) :
    ∃ R : X → F, Continuous R ∧ ∀ v x, inner ℝ v (R x) = u v x := by
  have j (x : X) : ∃ f : X → F →L[ℝ] ℝ, Continuous f ∧
      ∀ᶠ y in 𝓝 x, ∀ v, f y v = u v y := by
    obtain ⟨χ,a,k,e,l⟩ := b x
    obtain ⟨L,h⟩ := cutoff_operator T c r a k
    refine ⟨_,eval_lipschitz L (by simp_rw [h]; exact l),?_⟩
    filter_upwards [e] with y hy v
    change L v y = _
    rw [h,show χ y = 1 from hy,one_mul]
  choose f h e using j
  let W := fun x => f x x
  have p : Continuous W := by
    apply continuous_iff_continuousAt.mpr
    intro x
    apply (h x).continuousAt.congr
    filter_upwards [e x] with y hy
    ext v
    exact (hy v).trans ((e y).self_of_nhds v).symm
  refine ⟨fun x => (InnerProductSpace.toDual ℝ F).symm (W x),
    (InnerProductSpace.toDual ℝ F).symm.continuous.comp p,?_⟩
  intro v x
  rw [real_inner_comm,InnerProductSpace.toDual_symm_apply]
  exact (e x).self_of_nhds v

end
end LiYau
