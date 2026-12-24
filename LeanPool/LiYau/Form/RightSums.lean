/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import Mathlib.Analysis.Calculus.MeanValue
public import LeanPool.LiYau.Form.Weak

/-! # Right endpoint sums for a differentiable normed-space path -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric
open scoped ContDiff NNReal
namespace LiYau.FormData
noncomputable section
variable {X F : Type*} [MetricSpace X] [MeasurableSpace X] {μ : Measure X}
  [NormedAddCommGroup F] [NormedSpace ℝ F] {D : FormData μ F}

theorem right_sums {g d : ℝ → F} {h : ℝ} (hh : 0 < h)
    (hd : ∀ t ∈ Icc 0 h, HasDerivAt g (d t) t) (hc : ContinuousOn d (Icc 0 h)) :
    Tendsto (fun n : ℕ => g h - g 0 - ∑ i ∈ Finset.range n,
      (h / n) • d (((i:ℝ)+1)*h/n)) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  let c := ε / (2*h)
  obtain ⟨δ,hδ,hu⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hc) c (by unfold c; positivity)
  filter_upwards [(tendsto_const_div_atTop_nhds_zero_nat h).eventually (gt_mem_nhds hδ),
    eventually_gt_atTop 0] with n hn hn'
  have hn0 : (0:ℝ) < n := by exact_mod_cast hn'
  let t := fun i : ℕ => (i:ℝ)*h/n
  have ht (i : ℕ) (hi : i ≤ n) : t i ∈ Icc 0 h := by
    refine ⟨by unfold t; positivity,(div_le_iff₀ hn0).mpr ?_⟩
    rw [mul_comm h]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hi) hh.le
  have step (i : ℕ) (hi : i ∈ Finset.range n) :
      ‖g (t (i+1)) - g (t i) - (h/n) • d (((i:ℝ)+1)*h/n)‖ ≤ c * (h/n) := by
    have hi' := Finset.mem_range.mp hi
    have he : t (i+1) - t i = h/n := by simp only [t,Nat.cast_add,Nat.cast_one]; ring
    have hm : t i ≤ t (i+1) := sub_nonneg.mp (he.symm ▸ (div_nonneg hh.le hn0.le))
    have hs : Icc (t i) (t (i+1)) ⊆ Icc 0 h :=
      Icc_subset_Icc (ht i hi'.le).1 (ht _ hi').2
    have hbound : ∀ r ∈ Icc (t i) (t (i+1)), ‖d r - d (t (i+1))‖ ≤ c := by
      intro r hr
      rw [← dist_eq_norm]
      apply le_of_lt (hu r (hs hr) _ (ht _ hi') ?_)
      rw [Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr hr.2)]
      linarith [hr.1]
    have H := (convex_Icc (t i) (t (i+1))).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun z => g z - z • d (t (i+1)))
      (fun r hr => ((hd r (hs hr)).sub ((hasDerivAt_id' r).smul_const
        (d (t (i+1))))).hasDerivWithinAt) (by simpa only [one_smul] using hbound)
      (left_mem_Icc.mpr hm) (right_mem_Icc.mpr hm)
    rw [he,Real.norm_eq_abs,abs_of_pos (div_pos hh hn0)] at H
    rw [show ((i:ℝ)+1)*h/n = t (i+1) by simp [t],← he,sub_smul]
    rw [← he] at H
    convert H using 2
    abel
  have ht0 : t 0 = 0 := by simp [t]
  have htn : t n = h := by unfold t; field_simp
  have e := Finset.sum_range_sub (fun i => g (t i)) n
  rw [ht0,htn] at e
  rw [dist_zero_right,← e,← Finset.sum_sub_distrib]
  refine lt_of_le_of_lt (norm_sum_le _ _) ((Finset.sum_le_sum step).trans_lt ?_)
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
  unfold c
  field_simp
  linarith

end
end LiYau.FormData
