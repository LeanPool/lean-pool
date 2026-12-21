/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.ContinuousPositive
public import LeanPool.LiYau.Form.HeatCeiling

/-! # Nonzero heat evaluation from a continuous generator-domain barrier -/

@[expose] public section

open Set Filter Topology MeasureTheory
namespace LiYau.FormData.IsDirichlet
noncomputable section
variable {X F : Type*} [MetricSpace X] [MeasurableSpace X] {μ : Measure X}
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {D : FormData μ F} {h : D.IsDirichlet} {s t : ℝ}


theorem heat_eq_zero (ht : 0 < t) (v : Lp ℝ 2 μ) (e : h.heat t v = 0) : v = 0 := by
  have z (n : ℕ) : h.heat (t*(1/2)^n) v = 0 := by
    induction n with
    | zero => simpa
    | succ n ih =>
      rw [pow_succ,← mul_assoc,mul_one_div]
      have i : 0 ≤ t*(1/2)^n/2 := by positivity
      apply inner_self_eq_zero (𝕜 := ℝ) |>.mp
      rw [← h.heat_symm i,← h.heat_add i i,add_halves,ih,inner_zero_left]
  have L := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num)).const_mul t
  rw [mul_zero] at L
  have i := ((h.heat_continuous v).tendsto 0).comp L
  rw [h.heat_zero] at i
  exact tendsto_nhds_unique_of_eventuallyEq i tendsto_const_nhds (Eventually.of_forall z)

variable [μ.IsOpenPosMeasure] (P : EvaluationRows h)

theorem EvaluationRows.row_ne_of_barrier (ht : 0 < t) (x : X)
    {f : X → ℝ} (c : Continuous f) (p : 0 < f x) {u v : Lp ℝ 2 μ} {C : ℝ}
    (a : ⇑u =ᵐ[μ] f) (l : D.HasOperator u v) (q : 0 ≤ C) (b : ∀ᵐ y ∂μ, v y ≤ C) :
    P.row t x ≠ 0 := by
  intro e
  have z : ∀ᶠ s in 𝓝[>] (0:ℝ), s < t ∧ s*C < f x := by
    have j : Continuous (fun s : ℝ => s*C) := continuous_id.mul continuous_const
    exact ((gt_mem_nhds ht).and (j.continuousAt (gt_mem_nhds
      (show (0:ℝ)*C < f x by simpa)))).filter_mono nhdsWithin_le_nhds
  obtain ⟨s,hs,i,k⟩ := (Eventually.and (eventually_mem_nhdsWithin) z).exists
  have r : P.row s x = 0 := by
    apply heat_eq_zero (h := h) (sub_pos.mpr i)
    rw [← P.evolution hs (sub_pos.mpr i),add_sub_cancel,e]
  have y : ∀ᵐ y ∂μ, f y - s*C ≤ inner ℝ u (P.row s y) := by
    filter_upwards [a,h.heat_duhamel_lower hs q l b,P.rep s hs u] with y hy he hr
    rwa [← hy,← hr]
  have m : f x - s*C ≤ inner ℝ u (P.row s x) :=
    closure_minimal Subset.rfl (isClosed_le (c.sub continuous_const)
      (continuous_const.inner (P.continuous s hs))) (Measure.dense_of_ae y x)
  rw [r,inner_zero_right] at m
  exact k.not_ge (sub_nonpos.mp m)

end
end LiYau.FormData.IsDirichlet
