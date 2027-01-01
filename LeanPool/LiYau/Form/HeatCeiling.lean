/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import Mathlib.Analysis.Convex.Integral
public import LeanPool.LiYau.Form.Markov

/-! # Upper bounds on heat flow and its time averages for L² data -/

@[expose] public section

open Set Filter Topology MeasureTheory
namespace LiYau.FormData.IsDirichlet
noncomputable section

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {u v : Lp ℝ 2 μ} {C t : ℝ}

theorem ceiling_closed (C : ℝ) :
    IsClosed {v : Lp ℝ 2 μ | ∀ᵐ x ∂μ, v x ≤ C} := by
  apply isClosed_of_closure_subset
  intro u hu
  obtain ⟨v,i,j⟩ := mem_closure_iff_seq_limit.mp hu
  obtain ⟨k,_,l⟩ := (tendstoInMeasure_of_tendsto_Lp j).exists_seq_tendsto_ae
  change ∀ᵐ x ∂μ, u x ≤ C
  have a : ∀ᵐ x ∂μ, ∀ n, v n x ≤ C := ae_all_iff.mpr i
  filter_upwards [a,l] with x hx hy
  exact le_of_tendsto' hy fun n => hx (k n)

theorem ceiling_convex (C : ℝ) :
    Convex ℝ {v : Lp ℝ 2 μ | ∀ᵐ x ∂μ, v x ≤ C} := by
  intro f i g j a b ha hb e
  change ∀ᵐ x ∂μ, (a • f + b • g : Lp ℝ 2 μ) x ≤ C
  filter_upwards [i,j,Lp.coeFn_smul a f,Lp.coeFn_smul b g,Lp.coeFn_add (a • f) (b • g)]
    with x hx hy he hf hg
  rw [hg,Pi.add_apply,he,hf,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul]
  exact (add_le_add (mul_le_mul_of_nonneg_left hx ha) (mul_le_mul_of_nonneg_left hy hb)).trans_eq
    (by rw [← add_mul,e,one_mul])

variable [MetricSpace X] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [CompleteSpace F] {D : FormData μ F} (h : D.IsDirichlet)

theorem heat_ceiling (ht : 0 ≤ t) (hc : 0 ≤ C) (i : ∀ᵐ x ∂μ, v x ≤ C) :
    ∀ᵐ x ∂μ, h.heat t v x ≤ C := by
  rcases hc.eq_or_lt with rfl | hc
  · have a := h.heat_nonneg ht (-v) (by
      filter_upwards [i,Lp.coeFn_neg v] with x hx hy
      rw [hy,Pi.neg_apply]
      exact neg_nonneg.mpr hx)
    change ∀ᵐ x ∂μ, 0 ≤ h.heatMap t (-v) x at a
    rw [map_neg] at a
    filter_upwards [a,Lp.coeFn_neg (h.heatMap t v)] with x hx hy
    rw [hy,Pi.neg_apply] at hx
    exact neg_nonneg.mp hx
  let w := C⁻¹ • Lp.posPart v
  have z : ∀ᵐ x ∂μ, 0 ≤ w x ∧ w x ≤ 1 ∧ v x ≤ C * w x := by
    filter_upwards [Lp.coeFn_smul C⁻¹ (Lp.posPart v),Lp.coeFn_posPart v,i] with x hx hy he
    unfold w
    rw [hx,Pi.smul_apply,smul_eq_mul,hy,mul_inv_cancel_left₀ hc.ne',inv_mul_le_iff₀ hc,mul_one]
    exact ⟨by positivity,max_le he hc.le,le_max_left _ _⟩
  have q := h.heat_nonneg ht (C • w - v) (by
    filter_upwards [z,Lp.coeFn_smul C w,Lp.coeFn_sub (C • w) v] with x hx hy he
    rw [he,Pi.sub_apply,hy,Pi.smul_apply,smul_eq_mul]
    exact sub_nonneg.mpr hx.2.2)
  change ∀ᵐ x ∂μ, 0 ≤ h.heatMap t (C • w - v) x at q
  rw [map_sub,map_smul] at q
  filter_upwards [q,h.heat_subMarkov ht w (z.mono fun _ hx => ⟨hx.1,hx.2.1⟩),
    Lp.coeFn_smul C (h.heatMap t w),Lp.coeFn_sub (C • h.heatMap t w) (h.heatMap t v)]
    with x hx hy he hi
  rw [hi,Pi.sub_apply,he,Pi.smul_apply,smul_eq_mul,sub_nonneg] at hx
  exact hx.trans (mul_le_of_le_one_right hc.le hy.2)

theorem heat_integral_ceiling (ht : 0 < t) (hc : 0 ≤ C) (i : ∀ᵐ x ∂μ, v x ≤ C) :
    ∀ᵐ x ∂μ, (∫ s in (0:ℝ)..t, h.heat s v) x ≤ t * C := by
  have b : ∀ᵐ s ∂volume.restrict (Ioc 0 t), ∀ᵐ x ∂μ, h.heat s v x ≤ C := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    exact h.heat_ceiling hs.1.le hc i
  have j := (ceiling_convex C).set_average_mem (ceiling_closed C)
    (μ := volume) (t := Ioc 0 t) (f := fun s => h.heat s v)
    (by rw [Real.volume_Ioc,sub_zero]; exact (ENNReal.ofReal_pos.mpr ht).ne')
    (by rw [Real.volume_Ioc]; finiteness) b
    (((h.heat_continuous v).continuousOn.integrableOn_compact isCompact_Icc).mono_set
      Ioc_subset_Icc_self)
  rw [setAverage_eq,Real.volume_real_Ioc,sub_zero,max_eq_left ht.le] at j
  rw [intervalIntegral.integral_of_le ht.le]
  filter_upwards [j,Lp.coeFn_smul t⁻¹ (∫ s in Ioc (0:ℝ) t, h.heat s v)] with x hx he
  rwa [he,Pi.smul_apply,smul_eq_mul,inv_mul_le_iff₀ ht] at hx

theorem heat_duhamel_lower (ht : 0 < t) (hc : 0 ≤ C) (l : D.HasOperator u v)
    (i : ∀ᵐ x ∂μ, v x ≤ C) : ∀ᵐ x ∂μ, u x - t * C ≤ h.heat t u x := by
  have e : (∫ s in (0:ℝ)..t, h.heat s v) = u - h.heat t u := by
    have j := h.heat_integral l ht.le
    have q (s : ℝ) : h.heat s (-v) = -h.heat s v := map_neg (h.heatMap s) v
    simp only [q,intervalIntegral.integral_neg] at j
    rw [← neg_sub,← j,neg_neg]
  have z := h.heat_integral_ceiling ht hc i
  rw [e] at z
  filter_upwards [z,Lp.coeFn_sub u (h.heat t u)] with x hx hy
  rw [hy,Pi.sub_apply] at hx
  linarith

end
end LiYau.FormData.IsDirichlet
