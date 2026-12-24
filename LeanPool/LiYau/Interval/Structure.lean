/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Interval.Slope
public import LeanPool.LiYau.Interval.Calculus
public import LeanPool.LiYau.Interval.Gradient
public import LeanPool.LiYau.Interval.Strong
public import LeanPool.LiYau.Form.Multiplier
public import LeanPool.LiYau.Gradients

/-! # The Neumann interval as a gradient kernel space -/

@[expose] public section

open MeasureTheory Set Filter Topology

namespace LiYau.Interval
noncomputable section

/-- The energy structure of the reflecting interval with Lebesgue measure. -/
def energyStructure : EnergyStructure X where
  μ := volume
  isOpenPosMeasure := full_support
  Floc := localForm
  Γ := gamma
  Γ_nonneg _ _ := sq_nonneg _
  Floc_sUnion _ h _ hx := by
    obtain ⟨U,hu,hx⟩ := hx
    exact h U hu hx
  lipschitz := local_lipschitz
  slope := local_slope
  Floc_mono h hf := h.trans hf
  tk_lin := local_lin
  tk_add_le _ hf hg := by
    filter_upwards [slopeD_add hf hg] with x hx
    simp only [gamma,Real.sqrt_sq_eq_abs,hx]
    exact abs_add_le _ _
  tk_smul _ a := gamma_smul a
  Γ_add_const f a := by
    funext x
    rw [gamma,gamma,slopeD_add_const]
  Γ_local f g U ho he := by
    have ha : f =ᵐ[volume.restrict U] g :=
      (ae_restrict_mem ho.measurableSet).mono he
    filter_upwards [ae_restrict_mem ho.measurableSet] with x hx
    rw [gamma,gamma,slopeD_eq ho hx ha]
  Γ_congr f g he := by
    exact ae_of_all _ fun x => congrArg (· ^ 2)
      (slopeD_eq isOpen_univ (mem_univ x) (ae_restrict_of_ae he))
  wc_abs f a hf := by
    apply gamma_contraction (T := fun z => |z-a|) _ hf
    apply LipschitzWith.of_dist_le_mul
    intro x y
    simpa only [Real.dist_eq,NNReal.coe_one,one_mul,sub_sub_sub_cancel_right] using
      (abs_abs_sub_abs_le_abs_sub (x-a) (y-a))
  wc_mul f g hf hg _ _ := by
    obtain ⟨u,hu⟩ := localForm_lift hf
    obtain ⟨v,hv⟩ := localForm_lift hg
    obtain ⟨h,hd⟩ := product_lift hu hv
    refine ⟨localForm_iff.mpr h,?_⟩
    filter_upwards [hd] with x hx
    simp only [gamma,Real.sqrt_sq_eq_abs,hx]
    simpa only [abs_mul] using abs_add_le (f x * slopeD g x) (g x * slopeD f x)
  wc_chain _ _ _ _ _ hi hd hc h hf := by
    obtain ⟨hl,he⟩ := gamma_chain hi hd hc h hf
    exact ⟨hl,he.mono fun _ e => e.le⟩

theorem compatible : FormData.Compatible energyStructure form :=
  ⟨fun a _ ha => ⟨localForm_iff.mpr ⟨a,ha⟩,gamma_energy ha⟩,
    fun _ _ _ hf => localForm_lift hf⟩

/-- Lemma Lipschitz-calculus (b) as a bounded operator on the Neumann domain. -/
theorem multiplier {φ : X → ℝ} {M : ℝ} {k : NNReal}
    (hl : LipschitzWith k φ) (hm : ∀ x, |φ x| ≤ M) :
    ∃ L : F →L[ℝ] F, (∀ a, ∀ᵐ x ∂volume, form.j (L a) x = φ x * form.j a x) ∧
      ∀ a, form.energy (L a) (L a) ≤ 2*M^2*form.energy a a + 2*(k:ℝ)^2*‖form.j a‖^2 :=
  compatible.multiplier dirichlet hl hm

/-- The heat-kernel space for the reflecting interval and its energy structure. -/
def heatKernelSpace : HeatKernelSpace X where
  toEnergyStructure := energyStructure
  p := kernel
  p' := timeSeries 1
  pos _ ht := kernel_pos ht
  symm := kernel_symm
  cont := kernel_continuous
  cont' := timeSeries_continuous 1
  hasDerivAt _ ht := kernel_hasDerivAt ht
  integrable _ ht x := (kernel_slice ht x).integrable_of_hasCompactSupport (μ := volume)
    (HasCompactSupport.of_compactSpace _)
  semigroup _ hs _ ht x y := (kernel_semigroup hs ht x y).symm
  sq_integrable _ ht x := ((kernel_slice ht x).pow 2).integrable_of_hasCompactSupport (μ := volume)
    (HasCompactSupport.of_compactSpace _)
  measure_ball_lt_top _ _ := measure_lt_top volume _

/-- The reflecting interval heat kernel together with its gradient-theorem hypotheses. -/
def gradientKernel : GradientKernel X where
  toHeatKernelSpace := heatKernelSpace
  Γb := cross
  Γ_measurable f := (slopeD_meas f).pow_const 2
  mass_le_one _ ht x := (kernel_mass ht x).le
  mass_antitone x _ _ hs hst := ((kernel_mass (hs.trans_le hst) x).trans (kernel_mass hs x).symm).le
  chain_log _ ht := chain_log ht
  cs f g := ae_of_all _ (cross_cs f g)
  ibp h hl _ x _ ht := ibp h hl x ht
  Ph_continuous h hl hc _ ht := by
    obtain ⟨_,hk⟩ := hl
    exact heat_continuous ht (hk.continuous.integrable_of_hasCompactSupport hc)
  l2_strong := l2_strong

end
end LiYau.Interval
