/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Form.ProductLimit

/-! # Graph convergence for bounded products with a vanishing factor -/

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped CompactlySupported
namespace LiYau.FormData.IsDirichlet
noncomputable section
variable {X F : Type*} [MetricSpace X] [MeasurableSpace X] {μ : Measure X}
  [NormedAddCommGroup F] [NormedSpace ℝ F] {D : FormData μ F}
  [CompleteSpace F] [LocallyCompactSpace X] [SecondCountableTopology X]
  [BorelSpace X] [μ.Regular] (h : D.IsDirichlet)
variable [SigmaFinite μ] (d : h.EnergyDominant)


variable {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
  {f g : ι → D.coreSpace} {M N : ℝ} {v : F}

include d in
theorem product_zero (b : ∀ i x, |(f i).val x| ≤ M) (c : ∀ i x, |(g i).val x| ≤ N)
    (e : ∀ᵐ x ∂μ, Tendsto (fun i => (f i).val x) l (𝓝 0))
    (p : Tendsto (fun i => h.coreLift (f i)) l (𝓝 0))
    (q : Tendsto (fun i => h.coreLift (g i)) l (𝓝 v)) :
    Tendsto (fun i => h.coreLift (h.coreProd (f i) (g i))) l (𝓝 0) := by
  let w := h.formSlope d v
  have t := ((h.formSlope_lipschitz d).continuous.tendsto _).comp q
  have A := ((t.sub (tendsto_const_nhds (x := w))).norm.pow 2).const_mul (4*M^2)
  have B := (weighted_zero b e w).const_mul 4
  have ce : Continuous (fun x => D.energy x x) := by fun_prop
  have C := ((ce.tendsto _).comp p).const_mul (2*N^2)
  have J := ((((D.j.continuous.tendsto _).comp p).norm.const_mul N).pow 2)
  have R := J.add ((A.add B).add C)
  simp only [Function.comp_apply,w,map_zero,norm_zero,sub_self,mul_zero,
    zero_pow (by decide : 2 ≠ 0),add_zero] at R
  apply Metric.tendsto_nhds.mpr
  intro ε he
  filter_upwards [R.eventually (gt_mem_nhds (show 0 < ε^2 by positivity))] with i hi
  rw [dist_zero_right]
  apply lt_of_pow_lt_pow_left₀ 2 he.le
  rw [h.graph]
  apply lt_of_le_of_lt _ hi
  apply add_le_add _ (h.product_slope_bound d _ _ _ (b i) (c i))
  refine pow_le_pow_left₀ (norm_nonneg _) (Lp.norm_le_mul_norm_of_ae_le_mul ?_) 2
  filter_upwards [h.coreLift_ae (h.coreProd (f i) (g i)),h.coreLift_ae (f i)]
    with x hx hy
  rw [hx,hy]
  change ‖(f i).val x * (g i).val x‖ ≤ N * ‖(f i).val x‖
  rw [norm_mul,mul_comm]
  exact mul_le_mul_of_nonneg_right (c i x) (norm_nonneg _)

end
end LiYau.FormData.IsDirichlet
