/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Form.Density
public import LeanPool.LiYau.Form.Strong

/-! # Weighted L¹ convergence on a space-time box -/

@[expose] public section

open MeasureTheory Set Filter Topology

namespace LiYau.FormData

variable {X F : Type*} [MetricSpace X] [MeasurableSpace X]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] {G : EnergyStructure X}
  {D : FormData G.μ F} [SFinite G.μ] {J : Set ℝ} {O : Set X}

/-- Joint measurability is needed only for the chosen space-time errors.
The representatives of the F-valued lifts only enter individual slices. -/
theorem Compatible.weighted_limit (hc : Compatible G D) (hd : D.IsDirichlet)
    (hJ : MeasurableSet J) (ho : MeasurableSet O) {f : ℝ → F} (hf : MemLp f 2 volume)
    {p : ℕ → ℝ × X → ℝ} {q : ℝ × X → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hp : ∀ᶠ n in atTop, ∀ z ∈ J ×ˢ O, |p n z| ≤ B)
    (hu : TendstoUniformlyOn p q atTop (J ×ˢ O))
    {e : ℕ → ℝ × X → ℝ}
    (hm : ∀ᶠ n in atTop, AEStronglyMeasurable (e n)
      (((volume : Measure ℝ).prod G.μ).restrict (J ×ˢ O)))
    (heq : ∀ᶠ n in atTop, ∀ᵐ t ∂(volume : Measure ℝ).restrict J, ∀ᵐ x ∂G.μ.restrict O,
      e n (t, x) = p n (t, x) * G.Γ (D.j (smoothTime f (kernel n) t)) x -
        q (t, x) * G.Γ (D.j (f t)) x) :
    Tendsto (fun n => ∫⁻ z in J ×ˢ O, ‖e n z‖ₑ ∂((volume : Measure ℝ).prod G.μ))
      atTop (𝓝 0) := by
  rw [← Measure.prod_restrict] at hm ⊢
  let R := ∫ t, ‖f t‖^2
  rw [ENNReal.tendsto_nhds_zero]
  intro δ hδ
  have h0 : Tendsto (fun ε : ℝ => ENNReal.ofReal ((B+1)*ε*R)) (𝓝[>] 0) (𝓝 0) := by
    have hh : Continuous (fun ε : ℝ => ENNReal.ofReal ((B+1)*ε*R)) :=
      ENNReal.continuous_ofReal.comp (by fun_prop : Continuous (fun ε : ℝ => (B+1)*ε*R))
    simpa using hh.continuousWithinAt (x := 0) (s := Ioi 0) |>.tendsto
  obtain ⟨ε,hε,hsmall⟩ := ((show ∀ᶠ ε : ℝ in 𝓝[>] 0, ε ∈ Ioi 0 from self_mem_nhdsWithin).and
      (h0.eventually (gt_mem_nhds hδ))).exists
  change 0 < ε at hε
  let C := B*(1+1/ε)
  let L := (B+1)*ε
  have ht : Tendsto (fun n => ENNReal.ofReal
      (C*(∫ t, ‖smoothTime f (kernel n) t - f t‖^2) + L*R)) atTop
      (𝓝 (ENNReal.ofReal (L*R))) := by
    simpa using ENNReal.tendsto_ofReal (((smoothTime_L2 hf).const_mul C).add_const (L*R))
  filter_upwards [hp,hm,heq,Metric.tendstoUniformlyOn_iff.mp hu ε hε,
    ht.eventually (gt_mem_nhds hsmall)] with n hpn hmn hen hun hn
  let g := fun t => C*‖smoothTime f (kernel n) t - f t‖^2 + L*‖f t‖^2
  have hi := (smoothTime_error hf n).1.const_mul C
  have hj := (square_int hf).const_mul L
  have hg : Integrable g volume := hi.add hj
  rw [lintegral_prod _ hmn.eNorm]
  calc
    _ ≤ ∫⁻ t in J, ENNReal.ofReal (g t) := by
      apply lintegral_mono_ae
      filter_upwards [hen,ae_restrict_mem (show MeasurableSet J from hJ)] with t he hj'
      refine le_trans (le_of_eq (lintegral_congr_ae (he.mono fun x h => congrArg (‖·‖ₑ) h))) ?_
      apply hc.weighted_L1 hd ho _ _ hB hε (p := fun x => p n (t,x)) (q := fun x => q (t,x))
        (fun x hx => hpn _ ⟨hj',hx⟩)
      intro x hx
      have hh := hun (t,x) ⟨hj',hx⟩
      rw [dist_comm,Real.dist_eq] at hh
      exact hh.le
    _ ≤ ∫⁻ t, ENNReal.ofReal (g t) := lintegral_mono' Measure.restrict_le_self le_rfl
    _ ≤ δ := by
      have hnn : ∀ᵐ t ∂(volume : Measure ℝ), 0 ≤ g t :=
        Eventually.of_forall fun t => by unfold g C L; positivity
      rw [← ofReal_integral_eq_lintegral_ofReal hg hnn]
      unfold g
      rw [integral_add hi hj,integral_const_mul,integral_const_mul]
      exact hn.le

end LiYau.FormData
