/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Form.HeatEquation

/-! # Positive time regularization in the operator domain -/

@[expose] public section

open MeasureTheory DirichletForms Filter Topology
namespace LiYau.FormData.IsDirichlet
noncomputable section

variable {X F : Type*} [MetricSpace X] [MeasurableSpace X] {μ : Measure X}
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {D : FormData μ F} (h : D.IsDirichlet)

include h in
omit [CompleteSpace F] in
theorem operator_nonneg {f g : Lp ℝ 2 μ} (hg : D.HasOperator f g) : 0 ≤ inner ℝ f g := by
  obtain ⟨u,rfl,hu⟩ := hg
  rw [real_inner_comm, ← hu]
  exact h.nonneg _

theorem heat_energy_deriv {f g : Lp ℝ 2 μ} (hg : D.HasOperator f g) {s : ℝ} (hs : 0 < s) :
    HasDerivAt (fun u => inner ℝ (h.heat (u+u) f) g) (-(2 * ‖h.heat s g‖ ^ 2)) s := by
  have a := (h.heat_deriv hg (add_pos hs hs)).scomp (h :=
    fun u => u + u) s ((hasDerivAt_id' s).add (hasDerivAt_id' s))
  have b := a.inner ℝ (hasDerivAt_const s g)
  have k : inner ℝ (h.heat (s+s) g) g = ‖h.heat s g‖ ^ 2 := by
    rw [h.heat_add hs.le hs.le, h.heat_symm hs.le, real_inner_self_eq_norm_sq]
  simpa only [Function.comp_def, Pi.add_apply, one_add_one_eq_two, inner_zero_right, zero_add,
    real_inner_smul_left, inner_neg_left, k,
    real_inner_self_eq_norm_sq, mul_neg] using b

theorem heat_operator_bound {f g : Lp ℝ 2 μ} (hg : D.HasOperator f g) {t : ℝ} (ht : 0 ≤ t) :
    t * ‖h.heat t g‖ ≤ ‖f‖ := by
  let c := ‖h.heat t g‖ ^ 2
  let E (s : ℝ) := inner ℝ (h.heat (s+s) f) g
  have eq (s : ℝ) (hs : 0 ≤ s) : E s = inner ℝ (h.heat s f) (h.heat s g) := by
    unfold E
    rw [h.heat_add hs hs, h.heat_symm hs]
  let L (s : ℝ) := ‖h.heat s f‖ ^ 2 + (2*s) * E s + 2*s^2*c
  have d (s : ℝ) (hs : 0 < s) :
      HasDerivAt L (4*s*(c - ‖h.heat s g‖ ^ 2)) s := by
    have e : HasDerivAt E (-(2 * ‖h.heat s g‖ ^ 2)) s := h.heat_energy_deriv hg hs
    have a := ((h.heat_deriv hg hs).norm_sq.add
      (((hasDerivAt_id' s).const_mul 2).mul e)).add
        ((((hasDerivAt_id' s).pow 2).const_mul 2).mul_const c)
    convert a using 1
    rw [eq s hs.le, inner_neg_right]
    ring
  have hc : Continuous L := by
    have u := h.heat_continuous f
    have v : Continuous E := (u.comp (continuous_id.add continuous_id)).inner continuous_const
    unfold L
    fun_prop
  have m : AntitoneOn L (Set.Icc 0 t) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (f' := fun s => 4*s*(c - ‖h.heat s g‖ ^ 2))
      (convex_Icc 0 t) hc.continuousOn
    · intro s hs
      rw [interior_Icc] at hs
      exact (d s hs.1).hasDerivWithinAt
    intro s hs
    rw [interior_Icc] at hs
    have a := h.heat_contract (t-s) (h.heat s g)
    rw [← h.heat_add (sub_nonneg.mpr hs.2.le) hs.1.le, sub_add_cancel] at a
    exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (by norm_num) hs.1.le)
      (sub_nonpos.mpr (pow_le_pow_left₀ (norm_nonneg _) a 2))
  have b := m (Set.left_mem_Icc.mpr ht) (Set.right_mem_Icc.mpr ht) ht
  simp only [L, h.heat_zero, mul_zero, zero_mul, zero_pow, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, add_zero, c] at b
  have e : 0 ≤ E t := (eq t ht).symm ▸ h.operator_nonneg (h.heat_hasOperator hg ht)
  apply (sq_le_sq₀ (by positivity) (norm_nonneg _)).mp
  rw [mul_pow]
  nlinarith [mul_nonneg ht e, sq_nonneg ‖h.heat t f‖, sq_nonneg (t * ‖h.heat t g‖)]


theorem heat_operator_estimate {t : ℝ} (ht : 0 < t) (f : Lp ℝ 2 μ) :
    ∃ g, D.HasOperator (h.heat t f) g ∧ t * ‖g‖ ≤ ‖f‖ := by
  let u := fun r => D.j (h.smooth r f)
  let v := fun r => h.yosida r f
  have c : CauchySeq (fun r => h.heat t (v r)) := by
    refine Metric.cauchySeq_iff.mpr fun ε hε => ?_
    obtain ⟨N,hn⟩ := Metric.cauchySeq_iff.mp (h.tendsto_j_smooth f).cauchySeq
      (t * ε) (by positivity)
    refine ⟨max N 1, fun r hr s hs => ?_⟩
    have ar : 0 < r := lt_of_lt_of_le zero_lt_one (le_max_right _ _ |>.trans hr)
    have as' : 0 < s := lt_of_lt_of_le zero_lt_one (le_max_right _ _ |>.trans hs)
    have a : D.HasOperator (u r - u s) (v r - v s) := by
      refine ⟨h.smooth r f - h.smooth s f, map_sub _ _ _, fun w => ?_⟩
      rw [map_sub]
      change D.energy (h.smooth r f) w - D.energy (h.smooth s f) w = _
      rw [h.smooth_energy ar,
        h.smooth_energy as', inner_sub_left]
    have b := h.heat_operator_bound a ht.le
    rw [show h.heat t (v r - v s) = h.heat t (v r) - h.heat t (v s) from
      map_sub (h.heatMap t) _ _, ← dist_eq_norm, ← dist_eq_norm] at b
    exact lt_of_mul_lt_mul_left (b.trans_lt (hn r ((le_max_left _ _).trans hr)
      s ((le_max_left _ _).trans hs))) ht.le
  obtain ⟨g,hg⟩ := cauchySeq_tendsto_of_complete c
  have a : Tendsto (fun r => h.heat t (u r)) atTop (𝓝 (h.heat t f)) :=
    ((h.heatMap t).continuous.tendsto f).comp (h.tendsto_j_smooth f)
  refine ⟨g, h.operator_closed.mem_of_tendsto (a.prodMk_nhds hg) ?_, ?_⟩
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
    exact h.heat_hasOperator (h.smooth_hasOperator hr f) ht.le
  · apply le_of_tendsto_of_tendsto (hg.norm.const_mul t) (h.tendsto_j_smooth f).norm
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
    exact h.heat_operator_bound (h.smooth_hasOperator hr f) ht.le

theorem heat_equation {t : ℝ} (ht : 0 < t) (f : Lp ℝ 2 μ) :
    ∃ g, D.HasOperator (h.heat t f) g ∧
      HasDerivAt (fun s => h.heat s f) (-g) t ∧ t * ‖g‖ ≤ ‖f‖ := by
  obtain ⟨y,hy,_⟩ := h.heat_operator_estimate (half_pos ht) f
  have a := h.heat_hasOperator hy (half_pos ht).le
  rw [← h.heat_add (half_pos ht).le (half_pos ht).le, add_halves] at a
  refine ⟨_, a, ?_, ?_⟩
  · have d := (h.heat_deriv hy (show 0 < t - t/2 by linarith)).scomp t
      ((hasDerivAt_id' t).sub_const (t/2))
    rw [one_smul, show t - t/2 = t/2 by ring] at d
    apply d.congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds (show t/2 < t by linarith)] with s hs
    change h.heat s f = h.heat (s-t/2) (h.heat (t/2) f)
    rw [← h.heat_add (sub_nonneg.mpr hs.le) (half_pos ht).le, sub_add_cancel]
  obtain ⟨g,hg,b⟩ := h.heat_operator_estimate ht f
  rwa [h.operator_unique a hg]

end
end LiYau.FormData.IsDirichlet
