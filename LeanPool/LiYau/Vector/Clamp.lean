/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Vector.Lower
public import LeanPool.LiYau.Smooth.Clamp
public import LeanPool.LiYau.Form.Dominated

/-! # Markov truncation on the smooth core by smooth scalar contraction -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric Real
open scoped Manifold ContDiff
namespace LiYau
noncomputable section
variable {E H X ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace X] [ChartedSpace H X] [IsManifold I ∞ X]
namespace VectorForm
variable {v : Field I X} [Fintype ι] {V : ι → Field I X}
  {f g : X → ℝ} {x : X}
variable [MeasurableSpace X] [BorelSpace X] {μ : Measure X}

omit [MeasurableSpace X] [BorelSpace X] in
theorem chain (v : Field I X) (c : CMDiff ∞ f) {b : ℝ → ℝ}
    (d : ContDiff ℝ ∞ b) (x : X) :
    horizontal v (b ∘ f) x = horizontal v f x * deriv b (f x) := by
  unfold horizontal
  rw [mvfderiv_comp_apply x ((d.contMDiff _).mdifferentiableAt (by simp))
    ((c x).mdifferentiableAt (by simp)),mvfderiv_eq_fderiv,
    ((d.differentiable (by simp) _).hasDerivAt.hasFDerivAt.fderiv)]
  rfl

variable [IsFiniteMeasureOnCompacts μ]

theorem smooth_contract (a : Space μ V) (m : a.val ∈ core μ V) (n : ℕ) :
    ∃ b : Space μ V, (∀ᵐ x ∂μ, (form μ V).j b x = Horizontal.smoothClamp n ((form μ V).j a x)) ∧
      (form μ V).energy b b ≤ (form μ V).energy a a := by
  obtain ⟨f,c,k,r⟩ := m
  have l : HasCompactSupport (Horizontal.smoothClamp n ∘ f) :=
    HasCompactSupport.of_support_subset_isCompact k.isCompact fun x hx =>
      by_contra fun i => hx (by simp [Function.comp_apply,image_eq_zero_of_notMem_tsupport i,
        Horizontal.smoothClamp_zero])
  obtain ⟨b,e⟩ := smooth_mem μ V ((Horizontal.smoothClamp_smooth n).contMDiff.comp c) l
  refine ⟨b,?_,?_⟩
  · have s : ⇑((form μ V).j a) =ᵐ[μ] f := r none
    have t : ⇑((form μ V).j b) =ᵐ[μ] Horizontal.smoothClamp n ∘ f := e none
    filter_upwards [s,t] with x hx hy
    rw [hx,hy,Function.comp_apply]
  rw [energy_self,energy_self]
  apply Finset.sum_le_sum
  intro i _
  apply pow_le_pow_left₀ (norm_nonneg _)
  apply Lp.norm_le_norm_of_ae_le
  have s : ⇑(read μ V (some i) a) =ᵐ[μ] horizontal (V i) f := r _
  have t : ⇑(read μ V (some i) b) =ᵐ[μ] horizontal (V i) (Horizontal.smoothClamp n ∘ f) := e _
  filter_upwards [s,t] with x hx hy
  rw [hx,hy,chain _ c (Horizontal.smoothClamp_smooth n),norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (Horizontal.smoothClamp_bound n _)

theorem core_contract (a : Space μ V) (m : a.val ∈ core μ V) :
    ∃ b : Space μ V, (∀ᵐ x ∂μ, (form μ V).j b x = min 1 (max 0 ((form μ V).j a x))) ∧
      (form μ V).energy b b ≤ (form μ V).energy a a := by
  choose u e h using smooth_contract a m
  obtain ⟨v,r,t⟩ := FormData.dominated_L2 (v:=fun n => (form μ V).j (u n))
    (f:=fun x => min 1 (max 0 ((form μ V).j a x))) (Lp.memLp ((form μ V).j a)).norm
    (by
      intro n
      filter_upwards [e n] with x hx
      rw [hx]
      exact Horizontal.smoothClamp_le n _)
    (by
      filter_upwards [ae_all_iff.mpr e] with x hx
      exact (Horizontal.smoothClamp_limit _).congr (fun n => (hx n).symm))
  obtain ⟨b,j,l⟩ := lower t h tendsto_const_nhds
  exact ⟨b,by rw [j]; exact r,l⟩

end VectorForm
end
end LiYau
