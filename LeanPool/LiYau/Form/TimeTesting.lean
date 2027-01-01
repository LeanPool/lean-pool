/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Form.TimePairing

/-! # Integration by parts for varying tests of a smooth form evolution -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric
open scoped ContDiff
namespace LiYau.FormData
noncomputable section
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {f g : ℝ → F} {L : ℝ → F →L[ℝ] ℝ}
variable {X : Type*} [MetricSpace X] [MeasurableSpace X] {μ : Measure X}
  (D : FormData μ F) {O : Set X} {a b : ℝ}

/-- The continuous functional from a time-dependent test and its derivative. -/
def timeTest (g : ℝ → F) (s : ℝ) : F →L[ℝ] ℝ :=
  (innerSL ℝ).bilinearComp D.j D.j (deriv g s) - D.energy.flip (g s)

omit [MetricSpace X] [CompleteSpace F] in
theorem timeTest_apply (s : ℝ) (v : F) :
    D.timeTest g s v = D.mass (deriv g s) v - D.energy v (g s) := rfl

omit [MetricSpace X] [CompleteSpace F] in
theorem timeTest_cont (c : ContDiff ℝ ∞ g) : Continuous (D.timeTest g) :=
  (((innerSL ℝ).bilinearComp D.j D.j).continuous.comp
    (c.continuous_deriv (by simp))).sub (D.energy.flip.continuous.comp c.continuous)

omit [MetricSpace X] [CompleteSpace F] in
theorem timeTest_compact (k : HasCompactSupport g) : HasCompactSupport (D.timeTest g) := by
  apply HasCompactSupport.of_support_subset_isCompact k.isCompact
  intro t ht
  by_contra e
  have b : deriv g t = 0 := image_eq_zero_of_notMem_tsupport (fun h => e (tsupport_deriv_subset h))
  exact ht (by simp [timeTest,b,image_eq_zero_of_notMem_tsupport e])

omit [MetricSpace X] [CompleteSpace F] in
theorem timeTest_zero (h : ContDiff ℝ ∞ f) (c : ContDiff ℝ ∞ g)
    (k : HasCompactSupport g)
    (q : ∀ s ∈ tsupport g, D.mass (g s) (deriv f s) + D.energy (f s) (g s) = 0) :
    (∫ s, D.timeTest g s (f s)) = 0 := by
  let B := (innerSL ℝ).bilinearComp D.j D.j
  let v (s : ℝ) := B (g s) (f s)
  have w : ContDiff ℝ 1 v :=
    ((B.contDiff.comp c).clm_apply h).of_le (by simp)
  have m : HasCompactSupport v := HasCompactSupport.of_support_subset_isCompact k.isCompact
    (fun s hs => by_contra fun j => hs (by simp [v,image_eq_zero_of_notMem_tsupport j]))
  have p (s : ℝ) : D.mass (g s) (deriv f s) + D.energy (f s) (g s) = 0 := by
    by_cases i : s ∈ tsupport g
    · exact q s i
    change B (g s) _ + _ = 0
    simp [image_eq_zero_of_notMem_tsupport i]
  have e : (fun s => D.timeTest g s (f s)) = deriv v := by
    ext s
    have d := ContinuousLinearMap.hasDerivAt_of_bilinear (B:=B)
      (fun _ => (c.differentiable (by simp) s).hasDerivAt)
      (fun _ => (h.differentiable (by simp) s).hasDerivAt)
    rw [timeTest_apply,show deriv v s = _ from d.deriv]
    change _ = D.mass (g s) (deriv f s) + D.mass (deriv g s) (f s)
    linarith [p s]
  rw [e,← integral_add_compl (s:=Iic 0) measurableSet_Iic
    ((w.continuous_deriv le_rfl).integrable_of_hasCompactSupport m.deriv),
    compl_Iic,m.integral_Iic_deriv_eq w,m.integral_Ioi_deriv_eq w,add_neg_cancel]


theorem Equation.varying {D : FormData μ F} {r s : ℝ} (e : D.Equation (Icc a b) O f)
    (h : MemLp f 2 volume) (c : ContDiff ℝ ∞ g) (k : HasCompactSupport g)
    (l : a < r) (j : s < b) (i : tsupport g ⊆ Icc r s)
    (q : ∀ t, D.Test O (g t)) : (∫ t, D.timeTest g t (f t)) = 0 := by
  apply tendsto_nhds_unique_of_eventuallyEq
    (time_pair_limit (D.timeTest_cont c) (D.timeTest_compact k) h) tendsto_const_nhds
  filter_upwards [radius_limit.eventually (gt_mem_nhds (sub_pos.mpr l)),
    radius_limit.eventually (gt_mem_nhds (sub_pos.mpr j))] with n hn hm
  have p : HasCompactSupport (kernel n) := (bump n).hasCompactSupport_normed
  have m : ContDiff ℝ ∞ (kernel n) := (bump n).contDiff_normed
  apply D.timeTest_zero (smoothTime_smooth h p m) c k
  intro t ht
  apply e.slice h p m _ (q t)
  intro x hx
  rw [kernel,ContDiffBump.tsupport_normed_eq,mem_closedBall,Real.dist_eq,sub_zero,abs_le] at hx
  rw [interior_Icc]
  exact ⟨by linarith [(i ht).1],by linarith [(i ht).2]⟩

end
end LiYau.FormData
