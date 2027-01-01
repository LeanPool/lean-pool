/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import Mathlib.Geometry.Manifold.ContMDiff.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.LocallyConvex.AbsConvexOpen
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.Topology.Algebra.Module.ModuleTopology
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Function.LpSpace.Indicator

/-! # Differentiating L²-valued curves with a common compact support -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric Real
open scoped Manifold ContDiff
namespace LiYau
noncomputable section
variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  {μ : Measure X} [IsFiniteMeasureOnCompacts μ]
  {J : Set ℝ} {K : Set X} {f g : ℝ → X → ℝ} {t : ℝ}

omit [MeasurableSpace X] [BorelSpace X] in
theorem slope_uniform (o : IsOpen J) (i : t ∈ J) (k : IsCompact K)
    (c : ∀ x ∈ K, ContinuousAt g.uncurry (t, x))
    (d : ∀ s ∈ J, ∀ x ∈ K, HasDerivAt (fun r => f r x) (g s x) s)
    {δ : ℝ} (p : 0 < δ) :
    ∀ᶠ s in 𝓝[≠] t, ∀ x ∈ K, ‖(s-t)⁻¹ * (f s x - f t x) - g t x‖ ≤ δ := by
  let O := {a : ℝ × X | ‖g a.1 a.2 - g t a.2‖ < δ}
  have h : {t} ×ˢ K ⊆ interior O := by
    rintro ⟨s,x⟩ ⟨hst : s = t,hx⟩
    subst s
    rw [mem_interior_iff_mem_nhds]
    have l : ContinuousAt (fun a : ℝ × X => g t a.2) (t,x) :=
      (c x hx).comp_of_eq (show ContinuousAt (fun q : ℝ × X => (t,q.2)) (t,x) from
        continuousAt_const.prodMk_nhds continuousAt_snd) rfl
    exact ((c x hx).sub l).norm.eventually (gt_mem_nhds (by simpa using p))
  obtain ⟨U,W,u,_,a,b,e⟩ := generalized_tube_lemma isCompact_singleton k isOpen_interior h
  obtain ⟨r,q,l⟩ := Metric.mem_nhds_iff.mp
    (inter_mem (o.mem_nhds i) (u.mem_nhds (singleton_subset_iff.mp a)))
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (ball_mem_nhds t q)] with s hs j
    x hx
  have y := (convex_ball t r).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f:=fun z => f z x - z * g t x) (f':=fun z => g z x - g t x)
    (fun z hz => by
      simpa using! ((d z (l hz).1 x hx).sub ((hasDerivAt_id' z).mul_const (g t x))).hasDerivWithinAt
        (s:=ball t r))
    (fun z hz => (show ‖g z x - g t x‖ < δ from interior_subset
      (e (show (z,x) ∈ U ×ˢ W from ⟨(l hz).2,b hx⟩))).le)
    (mem_ball_self q) j
  have n : s - t ≠ 0 := sub_ne_zero.mpr hs
  rw [show (s-t)⁻¹ * (f s x - f t x) - g t x =
    ((f s x-s*g t x) - (f t x-t*g t x))/(s-t) by field_simp; ring,
    norm_div,div_le_iff₀ (norm_pos_iff.mpr n)]
  exact y

theorem compact_L2_deriv (o : IsOpen J) (i : t ∈ J) (k : IsCompact K)
    (c : ∀ x ∈ K, ContinuousAt g.uncurry (t, x))
    (d : ∀ s ∈ J, ∀ x ∈ K, HasDerivAt (fun r => f r x) (g s x) s)
    (z : ∀ s ∈ J, ∀ x ∉ K, f s x = 0) (y : ∀ x ∉ K, g t x = 0)
    {v : ℝ → Lp ℝ 2 μ} {w : Lp ℝ 2 μ} (e : ∀ s ∈ J, ⇑(v s) =ᵐ[μ] f s)
    (a : ⇑w =ᵐ[μ] g t) : HasDerivAt v w t := by
  rw [hasDerivAt_iff_tendsto_slope,Metric.tendsto_nhds]
  intro ε p
  let b := indicatorConstLp 2 k.measurableSet k.measure_lt_top.ne (1:ℝ) (μ:=μ)
  have r : ⇑b =ᵐ[μ] K.indicator (fun _ => (1:ℝ)) := indicatorConstLp_coeFn
  obtain ⟨δ,q,l⟩ : ∃ δ : ℝ, 0 < δ ∧ δ * ‖b‖ < ε := by
    have y : Tendsto (fun z : ℝ => z * ‖b‖) (𝓝[>] 0) (𝓝 (0 * ‖b‖)) :=
      tendsto_nhdsWithin_of_tendsto_nhds (tendsto_id.mul_const _)
    exact ((show ∀ᶠ z : ℝ in 𝓝[>] 0, 0 < z from self_mem_nhdsWithin).and
      (y.eventually (gt_mem_nhds (by simpa using p)))).exists
  filter_upwards [mem_nhdsWithin_of_mem_nhds (o.mem_nhds i),slope_uniform o i k c d q] with s j h
  rw [dist_eq_norm,slope_def_module]
  apply lt_of_le_of_lt _ (show ‖δ • b‖ < ε by rwa [norm_smul,Real.norm_eq_abs,abs_of_pos q])
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [r,e s j,e t i,a,Lp.coeFn_smul δ b,Lp.coeFn_sub (v s) (v t),
    Lp.coeFn_smul (s-t)⁻¹ (v s-v t),Lp.coeFn_sub ((s-t)⁻¹ • (v s-v t)) w]
    with x hx he hf ha hb hu hv hw
  rw [hw,Pi.sub_apply,hv,Pi.smul_apply,hu,Pi.sub_apply,he,hf,ha,hb,Pi.smul_apply,hx]
  by_cases m : x ∈ K
  · simpa [m,smul_eq_mul,abs_of_pos q] using h x m
  · simp [m,z s j x m,z t i x m,y x m]

end
end LiYau
