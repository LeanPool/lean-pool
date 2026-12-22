/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
public import LeanPool.LiYau.Interval.Form

/-! # Locality and uniqueness of the weak derivative on the interval -/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ContDiff

namespace LiYau.Interval

lemma test_integral {φ f : ℝ → ℝ} (hs : tsupport φ ⊆ Ioo (0 : ℝ) 1) :
    (∫ x : X, φ x * f x) = ∫ x, φ x * f x := by
  rw [integral_subtype measurableSet_Icc (fun x => φ x * f x)]
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro x hx
  rw [image_eq_zero_of_notMem_tsupport (fun h => hx (Ioo_subset_Icc_self (hs h))), zero_mul]

lemma parts {f g φ : ℝ → ℝ} (hf : ∀ x, HasDerivAt f (g x) x) (hg : Continuous g)
    (hφ : ContDiff ℝ ∞ φ) (hs : tsupport φ ⊆ Ioo (0 : ℝ) 1) :
    (∫ x : X, deriv φ x * f x) + (∫ x : X, φ x * g x) = 0 := by
  have hc : Continuous f := continuous_iff_continuousAt.mpr fun x => (hf x).continuousAt
  have hk : HasCompactSupport φ := isCompact_Icc.of_isClosed_subset
    (isClosed_tsupport _) (hs.trans Ioo_subset_Icc_self)
  rw [test_integral ((tsupport_deriv_subset (f := φ)).trans hs),test_integral hs]
  have h := integral_mul_deriv_eq_deriv_mul_of_integrable (u := φ) (u' := deriv φ)
    (v := f) (v' := g) (fun x _ => ((hφ.differentiable (by simp)) x).hasDerivAt)
    (fun x _ => hf x) ((hφ.continuous.mul hg).integrable_of_hasCompactSupport hk.mul_right)
    (((hφ.continuous_deriv (by simp)).mul hc).integrable_of_hasCompactSupport hk.deriv.mul_right)
    ((hφ.continuous.mul hc).integrable_of_hasCompactSupport hk.mul_right)
  rw [h,add_neg_cancel]

theorem grad_local (u : F) {U : Set X} (ho : IsOpen U) {c : ℝ}
    (hu : ∀ᵐ x ∂(volume : Measure X), x ∈ U → form.j u x = c) :
    ∀ᵐ x ∂(volume : Measure X), x ∈ U → grad u x = 0 := by
  let π := projIcc (0:ℝ) 1 zero_le_one
  have ep (x : X) : π x = x := projIcc_of_mem _ x.property
  let V := Ioo (0:ℝ) 1 ∩ π ⁻¹' U
  have hv : IsOpen V := isOpen_Ioo.inter (ho.preimage continuous_projIcc)
  let g : ℝ → ℝ := fun x => grad u (π x)
  have eg (x : X) : g x = grad u x := by simp only [g,ep]
  have hi : IntegrableOn g unitInterval volume := by
    apply (unitInterval.measurePreserving_subtypeVal.integrable_comp_emb
      (MeasurableEmbedding.subtypeVal measurableSet_Icc)).mp
    exact ((Lp.memLp (grad u)).integrable (by norm_num)).congr (ae_of_all _ fun x => (eg x).symm)
  have hz : ∀ᵐ x ∂volume, x ∈ V → g x = 0 := by
    apply hv.ae_eq_zero_of_integral_contDiff_smul_eq_zero
      (hi.mono_set (inter_subset_left.trans Ioo_subset_Icc_self)).locallyIntegrableOn
    intro φ hφ _ hs
    have hs' := hs.trans inter_subset_left
    have he : (∫ x : X, deriv φ x * form.j u x) = ∫ x : X, deriv φ x * c := by
      apply integral_congr_ae
      filter_upwards [hu] with x hx
      by_cases h : ↑x ∈ tsupport (deriv φ)
      · have hh := (hs (tsupport_deriv_subset h)).2
        change π x ∈ U at hh
        rw [ep] at hh
        rw [hx hh]
      simp [image_eq_zero_of_notMem_tsupport h]
    have h0 := parts (fun x => hasDerivAt_const x c) continuous_const hφ hs'
    simp only [mul_zero,integral_zero,add_zero] at h0
    have hh := weak_derivative u φ hφ hs'
    rw [he,h0,zero_add] at hh
    simp only [smul_eq_mul,← test_integral (f := g) hs',eg]
    exact hh
  have hh : ∀ᵐ x ∂(volume : Measure ℝ).restrict unitInterval, π x ∈ U → g x = 0 := by
    rw [show unitInterval = Icc (0:ℝ) 1 from rfl,← Measure.restrict_congr_set Ioo_ae_eq_Icc]
    filter_upwards [ae_restrict_mem measurableSet_Ioo,ae_restrict_of_ae hz] with x hx hx'
    exact fun h => hx' ⟨hx,h⟩
  filter_upwards [unitInterval.measurePreserving_subtypeVal.quasiMeasurePreserving.ae hh] with x hx
  simpa only [ep,eg] using hx

theorem injective : Function.Injective form.j := by
  intro u v he
  have h := grad_local (u-v) isOpen_univ (c := 0) (by
    rw [map_sub,he,sub_self]
    filter_upwards [Lp.coeFn_zero ℝ 2 (volume : Measure X)] with x hx
    exact fun _ => hx)
  have hg : grad u = grad v := by
    rw [← sub_eq_zero,← map_sub]
    apply Lp.ext
    filter_upwards [h,Lp.coeFn_zero ℝ 2 (volume : Measure X)] with x hx hz
    exact (hx (mem_univ _)).trans hz.symm
  apply Subtype.ext
  rw [← WithLp.toLp_ofLp 2 u.val,← WithLp.toLp_ofLp 2 v.val]
  exact congrArg (WithLp.toLp 2) (Prod.ext he hg)

theorem stronglyLocal (U : Set X) (ho : IsOpen U) (φ : F) (ht : form.Test U φ)
    (u : F) (c : ℝ) (hu : ∀ᵐ x ∂(volume : Measure X), x ∈ U → form.j u x = c) :
    form.energy u φ = 0 := by
  obtain ⟨K,hk,hs,hφ⟩ := ht
  rw [energy_integral]
  apply integral_eq_zero_of_ae
  filter_upwards [grad_local u ho hu,grad_local φ hk.isClosed.isOpen_compl hφ] with x hx hy
  by_cases h : x ∈ K
  · exact mul_eq_zero_of_left (hx (hs h)) _
  exact mul_eq_zero_of_right _ (hy h)

end LiYau.Interval
