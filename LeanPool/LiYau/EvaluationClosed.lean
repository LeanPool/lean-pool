/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import Mathlib.Analysis.InnerProductSpace.Defs
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.Topology.ContinuousMap.Bounded.Basic
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.RingTheory.PiTensorProduct
import Mathlib.Tactic.Monotonicity.Lemmas
import Mathlib.Topology.ContinuousMap.Bounded.Normed

/-! # Bounded point evaluations by the closed graph theorem -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric BoundedContinuousFunction
namespace LiYau
noncomputable section
variable {X F : Type*} [MetricSpace X] [MeasurableSpace X] {μ : Measure X}
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
  [μ.IsOpenPosMeasure] {T : F →L[ℝ] Lp ℝ 2 μ} {u : F → X → ℝ}

theorem cutoff_operator (T : F →L[ℝ] Lp ℝ 2 μ)
    (c : ∀ v, Continuous (u v)) (r : ∀ v, ⇑(T v) =ᵐ[μ] u v)
    {χ : X → ℝ} (p : Continuous χ) (k : HasCompactSupport χ) :
    ∃ L : F →L[ℝ] (X →ᵇ ℝ), ∀ v x, L v x = χ x * u v x := by
  have a (v : F) : ∃ f : X →ᵇ ℝ, ∀ x, f x = χ x * u v x := by
    obtain ⟨C,j⟩ :=
      (show HasCompactSupport (χ * u v) from k.mul_right).exists_bound_of_continuous (p.mul (c v))
    refine ⟨mkOfBound ⟨_,p.mul (c v)⟩ (C+C) ?_,fun _ => rfl⟩
    exact fun x y => (dist_le_norm_add_norm _ _).trans (add_le_add (j x) (j y))
  choose f e using a
  let L : F →ₗ[ℝ] (X →ᵇ ℝ) := {
    toFun := f
    map_add' := by
      intro v w
      apply BoundedContinuousFunction.ext
      apply congrFun
      apply Measure.eq_of_ae_eq (μ:=μ) _ (f _).continuous (f v + f w).continuous
      filter_upwards [r v,r w,r (v+w),Lp.coeFn_add (T v) (T w)] with x i j h z
      rw [map_add,z,Pi.add_apply,i,j] at h
      change f (v+w) x = f v x + f w x
      rw [e,e,e,← h,mul_add]
    map_smul' := by
      intro a v
      apply BoundedContinuousFunction.ext
      apply congrFun
      apply Measure.eq_of_ae_eq (μ:=μ) _ (f _).continuous (a • f v).continuous
      filter_upwards [r v,r (a • v),Lp.coeFn_smul a (T v)] with x i h z
      rw [map_smul,z,Pi.smul_apply,i] at h
      change f (a • v) x = a * f v x
      rw [e,e,← h,smul_eq_mul,mul_left_comm] }
  have m : Continuous L := by
    apply LinearMap.continuous_of_seq_closed_graph
    intro w v g hv hg
    obtain ⟨n,j,b⟩ := (tendstoInMeasure_of_tendsto_Lp
      ((T.continuous.tendsto _).comp hv)).exists_seq_tendsto_ae
    apply BoundedContinuousFunction.ext
    apply congrFun
    apply Measure.eq_of_ae_eq (μ:=μ) _ g.continuous (L v).continuous
    filter_upwards [b,r v,ae_all_iff.mpr (fun i => r (w (n i)))] with x hx h y
    have d := (((evalCLM ℝ x).continuous.tendsto g).comp hg).comp j.tendsto_atTop
    change Tendsto (fun i => f (w (n i)) x) atTop (𝓝 (g x)) at d
    change g x = f v x
    simp_rw [e,← y] at d
    rw [e,← h]
    exact tendsto_nhds_unique d (tendsto_const_nhds.mul hx)
  exact ⟨⟨L,m⟩,e⟩

end
end LiYau
