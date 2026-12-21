/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Form.KernelMass
public import LeanPool.LiYau.Form.Product

/-! # Kernel pairings against arbitrary L² data -/

@[expose] public section

open Set Filter Topology MeasureTheory
namespace LiYau.FormData.IsDirichlet.Kernel
noncomputable section

variable {X F : Type*} [MetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
  {μ : Measure X} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {D : FormData μ F} {h : D.IsDirichlet} {p : ℝ → X → X → ℝ} (K : h.Kernel p)
  {t s : ℝ} {f : X → ℝ} {v : Lp ℝ 2 μ}


theorem pair_eq (ht : 0 < t) (x : X) (e : ⇑v =ᵐ[μ] f) :
    (∫ y, p t x y * f y ∂μ) = inner ℝ v (K.row t x) := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [e,K.row_ae ht x] with y he hy
  rw [he,hy]
  simp [RCLike.inner_apply]

include K in
theorem pair_continuous (ht : 0 < t) (e : ⇑v =ᵐ[μ] f) :
    Continuous (fun x => ∫ y, p t x y * f y ∂μ) := by
  simp_rw [K.pair_eq ht _ e]
  exact continuous_const.inner (K.row_continuous ht)

theorem row_derivative (ht : 0 < t) (x : X) :
    HasDerivAt (fun r => K.row r x) (D.j (K.formRow 1 t x)) t := by
  rw [K.j_formRow 1 ht]
  simpa only [rowD,iteratedDeriv_zero] using K.rowD_deriv 0 ht x

theorem pair_derivative (ht : 0 < t) (x : X) (e : ⇑v =ᵐ[μ] f) :
    HasDerivAt (fun r => ∫ y, p r x y * f y ∂μ) (inner ℝ v (D.j (K.formRow 1 t x))) t := by
  have a := (hasDerivAt_const t v).inner ℝ (K.row_derivative ht x)
  rw [inner_zero_left,add_zero] at a
  apply a.congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds ht] with r hr
  exact K.pair_eq hr x e

include K in
theorem pair_strong (e : ⇑v =ᵐ[μ] f) :
    (∀ s > 0, Integrable (fun x => (∫ y, p s x y * f y ∂μ - f x)^2) μ) ∧
    Tendsto (fun s => ∫ x, (∫ y, p s x y * f y ∂μ - f x)^2 ∂μ) (𝓝[>] 0) (𝓝 0) := by
  have a (s) (hs : 0 < s) : ⇑(h.heat s v - v) =ᵐ[μ]
      fun x => (∫ y, p s x y * f y ∂μ) - f x := by
    filter_upwards [K.heat_version hs v,e,Lp.coeFn_sub (h.heat s v) v] with x hx he hi
    rw [hi,Pi.sub_apply,hx,he,K.pair_eq hs x e]
  refine ⟨fun s hs => (sq_L2 _ (a s hs)).1,?_⟩
  have t := ((((h.heat_continuous v).tendsto 0).sub_const v).norm.pow 2)
  rw [h.heat_zero,sub_self,norm_zero,zero_pow (by decide : 2 ≠ 0)] at t
  apply (t.mono_left nhdsWithin_le_nhds).congr'
  filter_upwards [self_mem_nhdsWithin] with s hs
  exact (sq_L2 _ (a s hs)).2.symm

include K in
theorem mass_antitone [μ.IsOpenPosMeasure] [SigmaFinite μ] (x : X) (hs : 0 < s) (j : s ≤ t) :
    (∫ y, p t x y ∂μ) ≤ ∫ y, p s x y ∂μ := by
  rcases j.eq_or_lt with rfl|u
  · exact le_rfl
  have ht := hs.trans u
  have a := tendsto_setIntegral_of_monotone (measurableSet_spanningSets μ)
    (monotone_spanningSets μ) (K.integrable ht x).integrableOn
  rw [iUnion_spanningSets,setIntegral_univ] at a
  apply le_of_tendsto' a
  intro n
  let S := spanningSets μ n
  let f := indicatorConstLp 2 (measurableSet_spanningSets μ n)
    (measure_spanningSets_lt_top μ n).ne (1:ℝ)
  have e : ⇑f =ᵐ[μ] S.indicator (fun _ => (1:ℝ)) := indicatorConstLp_coeFn
  have b : (∫ y in S, p t x y ∂μ) = inner ℝ f (K.row t x) := by
    rw [← K.pair_eq ht x e,← integral_indicator (measurableSet_spanningSets μ n)]
    apply integral_congr_ae
    filter_upwards with y
    by_cases h' : y ∈ S <;> simp [S] at h' ⊢ <;> simp [h']
  have i : ∀ᵐ y ∂μ, 0 ≤ f y ∧ f y ≤ 1 := by
    filter_upwards [e] with y hy
    rw [hy]
    by_cases h' : y ∈ S <;> simp [h']
  have r := sub_pos.mpr u
  have q := K.heat_row hs r x
  rw [show s + (t-s) = t by ring] at q
  rw [b,← q,← h.heat_symm r.le,L2.inner_def]
  apply integral_mono_ae (L2.integrable_inner (𝕜 := ℝ) _ _) (K.integrable hs x)
  filter_upwards [h.heat_subMarkov r.le f i,K.row_ae hs x] with y hy he
  rw [he]
  exact mul_le_of_le_one_right (K.pos _ hs x y).le hy.2

end
end LiYau.FormData.IsDirichlet.Kernel
