/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Form.Strong

/-! # Convergence of compactly supported time-dependent functionals against mollifications -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric
open scoped ContDiff
namespace LiYau.FormData
noncomputable section
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {f g : ℝ → F} {L : ℝ → F →L[ℝ] ℝ}

omit [CompleteSpace F] in
theorem time_pair_bound (c : Continuous L) (k : HasCompactSupport L)
    (j : AEStronglyMeasurable f volume)
    (b : Integrable (fun s => ‖f s‖ ^ 2) volume) :
    Integrable (fun s => L s (f s)) ∧
    ‖∫ s, L s (f s)‖ ≤ ‖(c.memLp_of_hasCompactSupport (μ:=volume) (p:=2) k).toLp L‖ *
      Real.sqrt (∫ s, ‖f s‖^2) := by
  have a := c.memLp_of_hasCompactSupport (μ:=volume) (p:=2) k
  have p := (memLp_two_iff_integrable_sq j.norm).mpr b
  have r := a.norm.integrable_mul p
  have m (s : ℝ) : ‖L s (f s)‖ ≤ ‖L s‖ * ‖f s‖ := (L s).le_opNorm _
  refine ⟨r.mono' ((continuous_fst.clm_apply continuous_snd).comp_aestronglyMeasurable
    (c.aestronglyMeasurable.prodMk j)) (Eventually.of_forall m),
    (norm_integral_le_of_norm_le r (Eventually.of_forall m)).trans ?_⟩
  let v := a.norm.toLp _
  let w := p.toLp _
  have E' : (∫ s, ‖L s‖ * ‖f s‖) = inner ℝ v w := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [a.norm.coeFn_toLp,p.coeFn_toLp] with s i l
    change ‖L s‖ * ‖f s‖ = w s * v s
    exact (mul_comm _ _).trans (congrArg₂ (· * ·) l.symm i.symm)
  have W : ‖w‖^2 = ∫ s, ‖f s‖^2 := by
    rw [← real_inner_self_eq_norm_sq,L2.inner_def]
    apply integral_congr_ae
    filter_upwards [p.coeFn_toLp] with s i
    change w s * w s = _
    rw [← sq,show w s = ‖f s‖ from i]
  simp only [Pi.mul_apply]
  rw [E',← W,Real.sqrt_sq (norm_nonneg _)]
  refine (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [a.norm.coeFn_toLp,a.coeFn_toLp] with s i h
  change ‖a.norm.toLp _ s‖ ≤ _
  rw [i,h,norm_norm]


theorem time_pair_limit (c : Continuous L) (k : HasCompactSupport L) (h : MemLp f 2 volume) :
    Tendsto (fun n => ∫ s, L s (smoothTime f (kernel n) s)) atTop (𝓝 (∫ s, L s (f s))) := by
  let C := ‖(c.memLp_of_hasCompactSupport (μ:=volume) (p:=2) k).toLp L‖
  have z : Tendsto (fun n => C * Real.sqrt (∫ s, ‖smoothTime f (kernel n) s - f s‖^2))
      atTop (𝓝 0) := by
    simpa using (smoothTime_L2 h).sqrt.const_mul C
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply squeeze_zero (fun _ => norm_nonneg _) _ z
  intro n
  have q : ContDiff ℝ ∞ (smoothTime f (kernel n)) :=
    smoothTime_smooth h (bump n).hasCompactSupport_normed (bump n).contDiff_normed
  have b := time_pair_bound (f:=fun s => smoothTime f (kernel n) s - f s) c k
    (q.continuous.aestronglyMeasurable.sub h.aestronglyMeasurable) (smoothTime_error h n).1
  have y := (time_pair_bound c k h.aestronglyMeasurable h.norm.integrable_sq).1
  have a : Integrable (fun s => L s (smoothTime f (kernel n) s)) := by
    have e := b.1.add y
    simpa only [Pi.add_def,map_sub,sub_add_cancel] using e
  rw [← integral_sub a y]
  simpa only [map_sub] using b.2

end
end LiYau.FormData
