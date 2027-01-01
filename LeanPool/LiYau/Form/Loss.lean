/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Form.Smoothing

/-! # The short-time heat loss recovers the original closed form -/

@[expose] public section

open Set
open MeasureTheory DirichletForms Filter Topology
namespace LiYau.FormData.IsDirichlet
noncomputable section

variable {X F : Type*} [MetricSpace X] [MeasurableSpace X] {μ : Measure X}
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {D : FormData μ F} (h : D.IsDirichlet)

/-- The difference between the squared norm and the pairing with the heat evolution. -/
def loss (t : ℝ) (f : Lp ℝ 2 μ) := ‖f‖^2 - inner ℝ (h.heat t f) f

theorem loss_nonneg (t : ℝ) (f : Lp ℝ 2 μ) : 0 ≤ h.loss t f := by
  apply sub_nonneg.mpr
  rw [sq]
  exact (le_abs_self _).trans ((norm_inner_le_norm (𝕜 := ℝ) (h.heat t f) f).trans
    (mul_le_mul_of_nonneg_right (h.heat_contract t f) (norm_nonneg _)))

theorem loss_double {t : ℝ} (ht : 0 ≤ t) (u : Lp ℝ 2 μ) :
    h.loss (t+t) u ≤ 2 * h.loss t u := by
  unfold loss
  rw [h.heat_add ht ht,h.heat_symm ht,real_inner_self_eq_norm_sq]
  have e := sq_nonneg ‖h.heat t u - u‖
  rw [norm_sub_sq_real] at e
  linarith

theorem heat_pairing_limit {f g : Lp ℝ 2 μ} (hg : D.HasOperator f g) (x : Lp ℝ 2 μ) :
    Tendsto (fun t => (inner ℝ f x - inner ℝ (h.heat t f) x) / t)
      (𝓝[>] 0) (𝓝 (inner ℝ g x)) := by
  have d := (((h.generator_iff f g).mpr hg).inner ℝ
    (hasDerivWithinAt_const (0 : ℝ) (Ici 0) x)).neg
  simp only [inner_zero_right,zero_add,inner_neg_left,neg_neg] at d
  have a := hasDerivWithinAt_iff_tendsto_slope.mp d
  have k : Ici (0 : ℝ) \ {0} = Ioi 0 := by ext; simp [lt_iff_le_and_ne, ne_comm]
  rw [k] at a
  apply a.congr'
  filter_upwards with t
  rw [slope_def_field, Pi.neg_apply, Pi.neg_apply,h.heat_zero,sub_zero]
  ring

theorem loss_operator_limit {f g : Lp ℝ 2 μ} (hg : D.HasOperator f g) :
    Tendsto (fun t => h.loss t f / t) (𝓝[>] 0) (𝓝 (inner ℝ g f)) := by
  simpa only [real_inner_self_eq_norm_sq, loss] using h.heat_pairing_limit hg f

theorem loss_operator_bound {f g : Lp ℝ 2 μ} (hg : D.HasOperator f g)
    {t : ℝ} (ht : 0 < t) : h.loss t f / t ≤ inner ℝ g f := by
  have l : Tendsto (fun n : ℕ => t / 2^n) atTop (𝓝[>] (0:ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_const_nhds.div_atTop
      (tendsto_pow_atTop_atTop_of_one_lt (by norm_num)), Eventually.of_forall fun n =>
        show 0 < t / 2^n by positivity⟩
  apply ge_of_tendsto' ((h.loss_operator_limit hg).comp l)
  intro n
  change h.loss t f / t ≤ h.loss (t/2^n) f / (t/2^n)
  induction n with
  | zero => simp
  | succ n ih =>
    apply ih.trans
    have e : t/2^n = t/2^(n+1) + t/2^(n+1) := by rw [pow_succ]; ring
    let a := t/2^(n+1)
    have ha : 0 < a := by unfold a; positivity
    rw [e]
    change h.loss (a+a) f / (a+a) ≤ h.loss a f / a
    rw [div_le_div_iff₀ (by positivity) ha]
    nlinarith [mul_le_mul_of_nonneg_right (h.loss_double ha.le f) ha.le]

theorem loss_bound (u : F) {t : ℝ} (ht : 0 < t) : h.loss t (D.j u) / t ≤ D.energy u u := by
  have c : Continuous (h.loss t) :=
    (continuous_norm.pow 2).sub ((h.heatMap t).continuous.inner continuous_id)
  have a := ((c.tendsto _).comp (h.tendsto_j_smooth (D.j u))).div_const t
  have b := h.transported.tendsto_approxEnergy h.transported_closed (h.rangeEquiv u)
  unfold SymmetricForm.energy at b
  rw [h.transported_energy] at b
  apply le_of_tendsto_of_tendsto a b
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
  have e := h.loss_operator_bound (h.smooth_hasOperator hr (D.j u)) ht
  rw [← h.smooth_energy hr] at e
  let : Fact (0 < r) := ⟨hr⟩
  have k := h.transported.energy_scaledResolvent_le r h.transported_closed (D.j u)
  unfold SymmetricForm.energy at k
  rw [← h.range_smooth, h.transported_energy] at k
  exact e.trans k


theorem loss_tangent {t : ℝ} (ht : 0 < t) (f x : Lp ℝ 2 μ) :
    2 * ((inner ℝ x f - inner ℝ (h.heat t x) f) / t) - h.loss t x / t ≤
      h.loss t f / t := by
  have b := h.loss_nonneg t (f-x)
  have e : h.heat t (f-x) = h.heat t f - h.heat t x := map_sub (h.heatMap t) _ _
  unfold loss at *
  rw [e, norm_sub_sq_real, inner_sub_left, inner_sub_right, inner_sub_right,
    h.heat_symm ht.le f x, real_inner_comm (h.heat t x) f, real_inner_comm x f] at b
  rw [← mul_div_assoc, ← sub_div, div_le_div_iff_of_pos_right ht]
  linarith

theorem loss_eventually_gt (f : Lp ℝ 2 μ) {r : ℝ} (hr : 0 < r)
    {c : ℝ} (hc : c < h.transported.approxEnergy r f) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), c < h.loss t f / t := by
  have hg := h.smooth_hasOperator hr f
  have a := ((h.heat_pairing_limit hg f).const_mul 2).sub (h.loss_operator_limit hg)
  let : Fact (0 < r) := ⟨hr⟩
  have k := h.transported.energy_scaledResolvent_le r h.transported_closed f
  unfold SymmetricForm.energy at k
  rw [← h.range_smooth, h.transported_energy, h.smooth_energy hr] at k
  have u : c < 2 * inner ℝ (h.yosida r f) f -
      inner ℝ (h.yosida r f) (D.j (h.smooth r f)) := by
    rw [h.yosida_inner_eq hr]
    linarith
  filter_upwards [self_mem_nhdsWithin, a.eventually (lt_mem_nhds u)] with t ht he
  exact he.trans_le (h.loss_tangent ht f _)

theorem loss_limit (u : F) :
    Tendsto (fun t => h.loss t (D.j u) / t) (𝓝[>] 0) (𝓝 (D.energy u u)) := by
  have b := h.transported.tendsto_approxEnergy h.transported_closed (h.rangeEquiv u)
  unfold SymmetricForm.energy at b
  rw [h.transported_energy] at b
  apply tendsto_order.mpr
  constructor
  · intro c hc
    obtain ⟨r, hr, he⟩ := ((eventually_gt_atTop (0 : ℝ)).and
      (b.eventually (lt_mem_nhds hc))).exists
    exact h.loss_eventually_gt _ hr he
  intro c hc
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact (h.loss_bound u ht).trans_lt hc

theorem loss_off_domain (f : Lp ℝ 2 μ) (hf : f ∉ Set.range D.j) :
    Tendsto (fun t => h.loss t f / t) (𝓝[>] 0) atTop := by
  have b := h.transported.tendsto_approxEnergy_atTop_of_not_mem h.transported_closed f hf
  apply tendsto_atTop.mpr
  intro c
  obtain ⟨r,hr,he⟩ := ((eventually_gt_atTop (0 : ℝ)).and
    (b.eventually (eventually_gt_atTop c))).exists
  exact (h.loss_eventually_gt f hr he).mono fun _ h' => h'.le

theorem loss_bounded_iff (f : Lp ℝ 2 μ) :
    (∃ C : ℝ, ∀ᶠ t in 𝓝[>] (0 : ℝ), h.loss t f / t ≤ C) ↔ f ∈ Set.range D.j := by
  constructor
  · rintro ⟨C,hC⟩
    by_contra hf
    obtain ⟨_,hle,hlt⟩ := (hC.and ((h.loss_off_domain f hf).eventually
      (eventually_gt_atTop C))).exists
    exact hlt.not_ge hle
  rintro ⟨u,rfl⟩
  refine ⟨D.energy u u, ?_⟩
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact h.loss_bound u ht


theorem heat_form_limit (u v : F) :
    Tendsto (fun t => inner ℝ (D.j u - h.heat t (D.j u)) (D.j v) / t)
      (𝓝[>] 0) (𝓝 (D.energy u v)) := by
  have a := (((h.loss_limit (u+v)).sub (h.loss_limit u)).sub (h.loss_limit v)).div_const 2
  have b : (D.energy (u+v) (u+v) - D.energy u u - D.energy v v) / 2 = D.energy u v := by
    rw [map_add D.energy]
    change (D.energy u (u+v) + D.energy v (u+v) - _ - _) / 2 = _
    rw [map_add,map_add,h.symm v u]
    ring
  rw [b] at a
  apply a.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  have e : h.heat t (D.j u + D.j v) = h.heat t (D.j u) + h.heat t (D.j v) :=
    map_add (h.heatMap t) _ _
  unfold loss
  rw [map_add,e,norm_add_sq_real,inner_add_left,inner_add_right,inner_add_right,
    inner_sub_left,h.heat_symm (le_of_lt ht) (D.j v) (D.j u),
    real_inner_comm (h.heat t (D.j u)) (D.j v)]
  ring

end
end LiYau.FormData.IsDirichlet
