/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Form.Markov
public import LeanPool.LiYau.Form.Loss

/-! # Positivity of the energy functional from heat losses -/

@[expose] public section

open Set
open MeasureTheory DirichletForms Filter Topology
namespace LiYau.FormData.IsDirichlet
noncomputable section

variable {X F : Type*} [MetricSpace X] [MeasurableSpace X] {μ : Measure X}
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {D : FormData μ F} (h : D.IsDirichlet)

theorem heat_upper {t : ℝ} (ht : 0 ≤ t) (u : F) {C : ℝ} (hc : 0 < C)
    (hu : ∀ᵐ x ∂μ, D.j u x ≤ C) : ∀ᵐ x ∂μ, h.heat t (D.j u) x ≤ C := by
  obtain ⟨b,hb,_⟩ := h.markov (C⁻¹ • u)
  rw [map_smul] at hb
  have a : ∀ᵐ x ∂μ, 0 ≤ D.j b x ∧ D.j b x ≤ 1 := by
    filter_upwards [hb] with x hx
    rw [hx]
    exact ⟨le_min zero_le_one (le_max_left _ _),min_le_left _ _⟩
  have k := h.heat_nonneg ht (C • D.j b - D.j u) (by
    filter_upwards [hu,hb,Lp.coeFn_smul C⁻¹ (D.j u),Lp.coeFn_smul C (D.j b),
      Lp.coeFn_sub (C • D.j b) (D.j u)] with x he hy h1 h2 h3
    rw [h3,Pi.sub_apply,h2,Pi.smul_apply,smul_eq_mul,hy,h1,Pi.smul_apply,smul_eq_mul,
      sub_nonneg]
    rw [← inv_mul_le_iff₀ hc]
    exact le_min ((inv_mul_le_iff₀ hc).mpr (by simpa)) (le_max_right _ _))
  change ∀ᵐ x ∂μ, 0 ≤ h.heatMap t (C • D.j b - D.j u) x at k
  rw [map_sub,map_smul] at k
  filter_upwards [k,h.heat_subMarkov ht _ a,Lp.coeFn_smul C (h.heatMap t (D.j b)),
    Lp.coeFn_sub (C • h.heatMap t (D.j b)) (h.heatMap t (D.j u))]
    with x hx hy h1 h2
  rw [h2,Pi.sub_apply,h1,Pi.smul_apply,smul_eq_mul,sub_nonneg] at hx
  exact hx.trans (mul_le_of_le_one_right hc.le hy.2)

theorem heat_square_test {t : ℝ} (ht : 0 ≤ t) {u v : F}
    (hv : ∀ᵐ x ∂μ, D.j v x = (D.j u x) ^ 2) (c : ℝ) :
    ∀ᵐ x ∂μ, 2*c*h.heat t (D.j u) x - h.heat t (D.j v) x ≤ c^2 := by
  by_cases hc : c = 0
  · filter_upwards [h.heat_nonneg ht (D.j v) (hv.mono fun _ e => e.symm ▸ sq_nonneg _)]
      with x hx
    simpa [hc]
  have e := h.heat_upper ht ((2*c) • u - v) (sq_pos_of_ne_zero hc) (by
    rw [map_sub,map_smul]
    filter_upwards [hv,Lp.coeFn_smul (2*c) (D.j u),Lp.coeFn_sub ((2*c) • D.j u) (D.j v)]
      with x hx h1 h2
    rw [h2,Pi.sub_apply,h1,Pi.smul_apply,smul_eq_mul,hx]
    nlinarith [sq_nonneg (D.j u x - c)])
  change ∀ᵐ x ∂μ, h.heatMap t (D.j ((2*c) • u - v)) x ≤ c^2 at e
  rw [map_sub,map_smul,map_sub,map_smul] at e
  filter_upwards [e,Lp.coeFn_smul (2*c) (h.heatMap t (D.j u)),
    Lp.coeFn_sub ((2*c) • h.heatMap t (D.j u)) (h.heatMap t (D.j v))]
    with x hx h1 h2
  rw [h2,Pi.sub_apply,h1,Pi.smul_apply,smul_eq_mul] at hx
  exact hx

theorem heat_jensen {t : ℝ} (ht : 0 ≤ t) {u v : F}
    (hv : ∀ᵐ x ∂μ, D.j v x = (D.j u x) ^ 2) :
    ∀ᵐ x ∂μ, (h.heat t (D.j u) x) ^ 2 ≤ h.heat t (D.j v) x := by
  let d := TopologicalSpace.denseSeq ℝ
  filter_upwards [ae_all_iff.mpr (fun n => h.heat_square_test ht hv (d n))] with x hx
  let a := h.heat t (D.j u) x
  let b := h.heat t (D.j v) x
  have e : IsClosed {c : ℝ | 2*c*a - b ≤ c^2} := isClosed_le (by fun_prop) (by fun_prop)
  have k : 2*a*a - b ≤ a^2 :=
    closure_minimal (show range d ⊆ {c : ℝ | 2*c*a - b ≤ c^2} by
      rintro _ ⟨n,rfl⟩; exact hx n) e (TopologicalSpace.denseRange_denseSeq ℝ a)
  change a^2 ≤ b
  linarith


theorem heat_energy_nonneg {t : ℝ} (ht : 0 ≤ t) {u v w z : F}
    (hv : ∀ᵐ x ∂μ, D.j v x = (D.j u x) ^ 2)
    (hw : ∀ᵐ x ∂μ, 0 ≤ D.j w x)
    (hz : ∀ᵐ x ∂μ, D.j z x = D.j u x * D.j w x) :
    inner ℝ (D.j v - h.heat t (D.j v)) (D.j w) ≤
      2 * inner ℝ (D.j u - h.heat t (D.j u)) (D.j z) := by
  let a := D.j v - h.heat t (D.j v)
  let b := D.j u - h.heat t (D.j u)
  rw [L2.inner_def,L2.inner_def,← integral_const_mul]
  refine integral_mono_ae (L2.integrable_inner (𝕜 := ℝ) a (D.j w))
    ((L2.integrable_inner (𝕜 := ℝ) b (D.j z)).const_mul 2) ?_
  filter_upwards [h.heat_jensen ht hv,hv,hw,hz,Lp.coeFn_sub (D.j v) (h.heat t (D.j v)),
    Lp.coeFn_sub (D.j u) (h.heat t (D.j u))] with x hj he hn hm h1 h2
  change D.j w x * a x ≤ 2 * (D.j z x * b x)
  unfold a b
  rw [h1,h2,Pi.sub_apply,Pi.sub_apply,he,hm]
  have e : (D.j u x) ^ 2 - h.heat t (D.j v) x ≤
      2 * D.j u x * (D.j u x - h.heat t (D.j u) x) := by
    nlinarith [sq_nonneg (D.j u x - h.heat t (D.j u) x)]
  exact (mul_le_mul_of_nonneg_left e hn).trans_eq (by ring)

include h in
theorem energy_functional_nonneg {u v w z : F}
    (hv : ∀ᵐ x ∂μ, D.j v x = (D.j u x) ^ 2)
    (hw : ∀ᵐ x ∂μ, 0 ≤ D.j w x)
    (hz : ∀ᵐ x ∂μ, D.j z x = D.j u x * D.j w x) :
    0 ≤ D.energy u z - D.energy v w / 2 := by
  have e : D.energy v w ≤ 2 * D.energy u z := by
    apply le_of_tendsto_of_tendsto (h.heat_form_limit v w)
      ((h.heat_form_limit u z).const_mul 2)
    filter_upwards [self_mem_nhdsWithin] with t ht
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (h.heat_energy_nonneg (le_of_lt ht) hv hw hz) (le_of_lt ht)
  linarith

end
end LiYau.FormData.IsDirichlet
