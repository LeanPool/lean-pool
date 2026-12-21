/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Form.Smoothing
public import LeanPool.LiYau.Form.TimeSubsequence

/-! # Uniqueness of global finite-energy weak evolutions -/

@[expose] public section

open Set
open scoped ContDiff
open MeasureTheory DirichletForms Filter Topology
namespace LiYau.FormData.IsDirichlet
noncomputable section

variable {X F : Type*} [MetricSpace X] [MeasurableSpace X] {μ : Measure X}
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {D : FormData μ F} (h : D.IsDirichlet)

include h in
omit [CompleteSpace F] in
theorem operator_of_slice (u v : F) (e : ∀ φ, D.Test univ φ →
    D.mass φ v + D.energy u φ = 0) : D.HasOperator (D.j u) (-D.j v) := by
  refine ⟨u,rfl,fun φ => ?_⟩
  have a : Continuous (fun w => inner ℝ (-D.j v) (D.j w)) :=
    continuous_const.inner D.j.continuous
  apply closure_minimal _ (isClosed_eq (D.energy u).continuous a) (h.core φ)
  rintro w ⟨g,_,hg,he⟩
  have k := e w ⟨tsupport g,hg,subset_univ _,by
    filter_upwards [he] with x hx h'
    rw [hx]
    exact image_eq_zero_of_notMem_tsupport h'⟩
  change inner ℝ (D.j w) (D.j v) + D.energy u w = 0 at k
  change D.energy u w = inner ℝ (-D.j v) (D.j w)
  rw [inner_neg_left,real_inner_comm]
  linarith

omit [MetricSpace X] [CompleteSpace F] in
theorem operator_sub {f g x y : Lp ℝ 2 μ} (hg : D.HasOperator f g)
    (hy : D.HasOperator x y) : D.HasOperator (f-x) (g-y) := by
  obtain ⟨u,rfl,hu⟩ := hg
  obtain ⟨v,rfl,hv⟩ := hy
  refine ⟨u-v,map_sub _ _ _,fun w => ?_⟩
  rw [map_sub D.energy]
  change D.energy u w - D.energy v w = _
  rw [hu,hv,inner_sub_left]

theorem strong_orbit {a b : ℝ} (hab : a ≤ b) {u : ℝ → Lp ℝ 2 μ}
    (c : ContinuousOn u (Icc a b))
    (d : ∀ t ∈ Ioo a b, ∃ g, D.HasOperator (u t) g ∧ HasDerivAt u (-g) t) :
    u b = h.heat (b-a) (u a) := by
  let w (s : ℝ) := u s - h.heat (s-a) (u a)
  have continuousHeat := (h.heat_continuous (u a)).comp
    (continuous_id.sub (continuous_const (y := a)))
  have hc : ContinuousOn (fun s => ‖w s‖ ^ 2) (Icc a b) :=
    (c.sub continuousHeat.continuousOn).norm.pow 2
  have m : AntitoneOn (fun s => ‖w s‖^2) (Icc a b) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (f' := deriv (fun s => ‖w s‖^2))
      (convex_Icc a b) hc
    all_goals
      intro t ht
      rw [interior_Icc] at ht
      obtain ⟨g,hg,dg⟩ := d t ht
      obtain ⟨y,hy,dy,_⟩ := h.heat_equation (sub_pos.mpr ht.1) (u a)
      have e := dy.scomp t ((hasDerivAt_id' t).sub_const a)
      rw [one_smul] at e
      have l : HasDerivAt w (-(g-y)) t := by rw [neg_sub, ← neg_sub_neg]; exact dg.sub e
      have k := l.norm_sq
    · exact k.differentiableAt.hasDerivAt.hasDerivWithinAt
    rw [k.deriv,inner_neg_right]
    exact mul_nonpos_of_nonneg_of_nonpos (by norm_num)
      (neg_nonpos.mpr (h.operator_nonneg (operator_sub hg hy)))
  have e := m (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab) hab
  simp only [w,sub_self,heat_zero,norm_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,
    zero_pow] at e
  exact sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith [norm_nonneg (u b - h.heat (b-a) (u a))]))

variable {a b c d : ℝ} {f : ℝ → F}

theorem smooth_orbit (hf : MemLp f 2 volume) (he : D.Equation (Icc c d) univ f)
    (ha : c < a) (hab : a ≤ b) (hb : b < d) :
    ∀ᶠ n in atTop, D.j (smoothTime f (kernel n) b) =
      h.heat (b-a) (D.j (smoothTime f (kernel n) a)) := by
  filter_upwards [radius_limit.eventually (gt_mem_nhds (sub_pos.mpr ha)),
    radius_limit.eventually (gt_mem_nhds (sub_pos.mpr hb))] with n i j
  have k (t : ℝ) (ht : t ∈ Ioo a b) (s : ℝ) (hs : t-s ∈ tsupport (kernel n)) :
      s ∈ interior (Icc c d) := by
    rw [kernel,ContDiffBump.tsupport_normed_eq,Metric.mem_closedBall,
      Real.dist_eq,sub_zero,abs_le] at hs
    rw [interior_Icc]
    exact ⟨by linarith [ht.1,hs.2],by linarith [ht.2,hs.1]⟩
  have hk : HasCompactSupport (kernel n) := (bump n).hasCompactSupport_normed
  have hη : ContDiff ℝ ∞ (kernel n) := (bump n).contDiff_normed
  have e := smoothTime_smooth hf hk hη
  apply h.strong_orbit hab (u := D.j ∘ smoothTime f (kernel n))
    (D.j.continuous.comp e.continuous).continuousOn
  intro t ht
  refine ⟨_,h.operator_of_slice _ _ (fun _ hφ => he.slice hf hk hη (k t ht) hφ),?_⟩
  rw [neg_neg]
  exact D.j.hasFDerivAt.comp_hasDerivAt t ((e.differentiable (by simp)) t).hasDerivAt


/-- Global in space. One version works for all pairs of interior times. -/
theorem equation_orbit (hf : MemLp f 2 volume) (he : D.Equation (Icc c d) univ f) :
    ∃ v : ℝ → Lp ℝ 2 μ, ContinuousOn v (Ioo c d) ∧
      (∀ᵐ t ∂volume, t ∈ Ioo c d → v t = D.j (f t)) ∧
      ∀ a b, c < a → a ≤ b → b < d → v b = h.heat (b-a) (v a) := by
  obtain ⟨p,hp,l⟩ := smooth_subsequence hf
  let A := fun t n => D.j (smoothTime f (kernel (p n)) t)
  have L : ∀ᵐ t ∂volume, Tendsto (A t) atTop (𝓝 (D.j (f t))) :=
    l.mono fun _ i => (D.j.continuous.tendsto _).comp i
  have E (a b : ℝ) (ha : c < a) (hab : a ≤ b) (hb : b < d) :
      A b =ᶠ[atTop] fun n => h.heat (b-a) (A a n) :=
    hp.tendsto_atTop.eventually (h.smooth_orbit hf he ha hab hb)
  have K (b : ℝ) : ∃ w, b ∈ Ioo c d → Tendsto (A b) atTop (𝓝 w) := by
    by_cases i : b ∈ Ioo c d
    · obtain ⟨a,ha,k⟩ := (Measure.dense_of_ae L).inter_open_nonempty (Ioo c b)
        isOpen_Ioo (nonempty_Ioo.mpr i.1)
      exact ⟨_,fun _ => (((h.heatMap (b-a)).continuous.tendsto _).comp k).congr'
        (E a b ha.1 ha.2.le i.2).symm⟩
    exact ⟨0,fun j => (i j).elim⟩
  choose v hv using K
  have B (a b : ℝ) (ha : c < a) (hab : a ≤ b) (hb : b < d) :
      v b = h.heat (b-a) (v a) :=
    tendsto_nhds_unique_of_eventuallyEq (hv b ⟨ha.trans_le hab,hb⟩)
      (((h.heatMap (b-a)).continuous.tendsto _).comp (hv a ⟨ha,hab.trans_lt hb⟩))
      (E a b ha hab hb)
  refine ⟨v,?_,L.mono fun t ht ht' => tendsto_nhds_unique (hv t ht') ht,B⟩
  intro b hb
  obtain ⟨a,ha,hab⟩ := exists_between hb.1
  apply ContinuousAt.continuousWithinAt
  have continuousHeat := (h.heat_continuous (v a)).comp
    (continuous_id.sub (continuous_const (y := a)))
  apply continuousHeat.continuousAt.congr
  filter_upwards [Ioo_mem_nhds hab hb.2] with t ht
  exact (B a t ha ht.1.le ht.2).symm

end
end LiYau.FormData.IsDirichlet
