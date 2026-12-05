/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C187.C187SmoothAdditive
public import LeanPool.C187.C187AdditiveLimit
public import Mathlib.Analysis.Calculus.ContDiff.Convolution
public import Mathlib.Analysis.Distribution.Distribution
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Tactic.Positivity

/-! # Weak additive -/

public section

open ContinuousLinearMap Filter Function MeasureTheory MeasureTheory.Measure Metric Set
open scoped ContDiff Convolution Distributions Topology

namespace C187

private abbrev Plane := ℝ × ℝ

private instance : IsAddHaarMeasure (volume : Measure Plane) := prod.instIsAddHaarMeasure _ _
private abbrev xAxis : Plane := (1, 0)
private abbrev yAxis : Plane := (0, 1)
private noncomputable def along (v : Plane) (g : Plane → ℝ) : Plane → ℝ :=
  fun z ↦ fderiv ℝ g z v

private theorem contDiff_along {g : Plane → ℝ} (hg : ContDiff ℝ ∞ g) (v : Plane) :
    ContDiff ℝ ∞ (along v g) :=
  (hg.contDiff_fderiv_apply (by simp)).comp (contDiff_id.prodMk contDiff_const)

private theorem contDiff_iterate_along {g : Plane → ℝ} (hg : ContDiff ℝ ∞ g)
    (v : Plane) (n : ℕ) : ContDiff ℝ ∞ ((along v)^[n] g) := by
  induction n with
  | zero => exact hg
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact contDiff_along ih v

private theorem tsupport_iterate_along_subset (g : Plane → ℝ) (v : Plane) (n : ℕ) :
    tsupport ((along v)^[n] g) ⊆ tsupport g := by
  induction n with
  | zero => exact Subset.rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact (tsupport_fderiv_apply_subset ℝ v).trans ih

private theorem compact_iterate_along {g : Plane → ℝ} (hg : HasCompactSupport g)
    (v : Plane) (n : ℕ) : HasCompactSupport ((along v)^[n] g) :=
  hg.of_isClosed_subset (isClosed_tsupport _) (tsupport_iterate_along_subset g v n)

private noncomputable def conv (w g : Plane → ℝ) : Plane → ℝ :=
  w ⋆[lsmul ℝ ℝ, volume] g

private theorem conv_eq_integral (w g : Plane → ℝ) (z : Plane) :
    conv w g z = ∫ q, w q * g (z - q) := rfl

private theorem deriv_conv_along {w g : Plane → ℝ} {γ : ℝ → Plane} {v : Plane}
    (hw : LocallyIntegrable w volume) (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g)
    (hγ : ∀ t, HasDerivAt γ v t) (t : ℝ) :
    deriv (fun a ↦ conv w g (γ a)) t = conv w (along v g) (γ t) := by
  have hg' : ContDiff ℝ 1 g := hg.of_le (by decide)
  have hd := (hc.hasFDerivAt_convolution_right (lsmul ℝ ℝ) hw hg' (γ t)).comp_hasDerivAt t (hγ t)
  change deriv ((w ⋆[lsmul ℝ ℝ, volume] g) ∘ γ) t = _
  rw [hd.deriv]
  exact convolution_precompR_apply (lsmul ℝ ℝ) hw (hc.fderiv ℝ)
    (hg'.continuous_fderiv (by decide)) (γ t) v

private theorem iteratedDeriv_conv_along {w g : Plane → ℝ} {γ : ℝ → Plane} {v : Plane}
    (hw : LocallyIntegrable w volume) (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g)
    (hγ : ∀ t, HasDerivAt γ v t) (n : ℕ) :
    iteratedDeriv n (fun a ↦ conv w g (γ a)) = fun t ↦ conv w ((along v)^[n] g) (γ t) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [iteratedDeriv_succ, ih, Function.iterate_succ_apply']
    funext t
    exact deriv_conv_along hw (contDiff_iterate_along hg v n) (compact_iterate_along hc v n) hγ t

private theorem hasDerivAt_xSlice (y t : ℝ) : HasDerivAt (fun x : ℝ ↦ (x, y)) xAxis t :=
  (hasDerivAt_id' t).prodMk (hasDerivAt_const t y)

private theorem hasDerivAt_ySlice (x t : ℝ) : HasDerivAt (fun y : ℝ ↦ (x, y)) yAxis t :=
  (hasDerivAt_const t x).prodMk (hasDerivAt_id' t)

/-- The ordinary mixed derivative of a smooth two-dimensional test function, with the
coordinate directions and both derivative orders fixed as in Pass B. -/
noncomputable def passBTestDerivative (k : ℕ) (g : ℝ × ℝ → ℝ) : ℝ × ℝ → ℝ :=
  (along xAxis)^[k] ((along yAxis)^[2] g)

private theorem mixed_conv {w g : Plane → ℝ}
    (hw : LocallyIntegrable w volume) (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g)
    (k : ℕ) (x y : ℝ) :
    passBMixedDeriv k (fun a b ↦ conv w g (a, b)) x y =
      conv w (passBTestDerivative k g) (x, y) := by
  have hy (a : ℝ) := congrFun (iteratedDeriv_conv_along hw hg hc (hasDerivAt_ySlice a) 2) y
  unfold passBMixedDeriv passBTestDerivative
  rw [show (fun a ↦ iteratedDeriv 2 (fun b ↦ conv w g (a, b)) y) = _ from funext hy]
  exact congrFun (iteratedDeriv_conv_along hw (contDiff_iterate_along hg yAxis 2)
    (compact_iterate_along hc yAxis 2) (hasDerivAt_xSlice y) k) x

private theorem conv_bounded {w g : Plane → ℝ}
    (hw : LocallyIntegrable w volume) (hg : Continuous g) (hc : HasCompactSupport g)
    (hgs : tsupport g ⊆ closedBall 0 1)
    (hB : ∀ a : Plane, (∫ z in closedBall a 1, |w z|) ≤ B) :
    ∃ C : ℝ, ∀ a : Plane, |conv w g a| ≤ C := by
  obtain ⟨C, hC⟩ := hg.bounded_above_of_compact_support hc
  have hC₀ : 0 ≤ C := (norm_nonneg (g 0)).trans (hC 0)
  refine ⟨C * B, fun a ↦ ?_⟩
  rw [conv_eq_integral, ← Real.norm_eq_abs]
  calc
    ‖∫ q, w q * g (a - q)‖ ≤
        ∫ q, (closedBall a 1).indicator (fun q ↦ C * |w q|) q := by
      apply norm_integral_le_of_norm_le
      · rw [integrable_indicator_iff isClosed_closedBall.measurableSet]
        simpa only [IntegrableOn, Real.norm_eq_abs] using
          (hw.integrableOn_isCompact (isCompact_closedBall a 1)).norm.const_mul C
      · filter_upwards with q
        by_cases hq : q ∈ closedBall a 1
        · rw [indicator_of_mem hq, norm_mul, Real.norm_eq_abs, mul_comm C]
          exact mul_le_mul_of_nonneg_left (hC (a - q)) (abs_nonneg _)
        · have hq' : a - q ∉ tsupport g := by
            intro h
            apply hq
            rw [mem_closedBall, dist_eq_norm]
            simpa [mem_closedBall, dist_eq_norm, norm_sub_rev q a] using hgs h
          simp [indicator_of_notMem hq, image_eq_zero_of_notMem_tsupport hq']
    _ = C * (∫ q in closedBall a 1, |w q|) := by
      rw [integral_indicator isClosed_closedBall.measurableSet, integral_const_mul]
    _ ≤ C * B := mul_le_mul_of_nonneg_left (hB a) hC₀

private theorem contDiff_conv {w g : Plane → ℝ}
    (hw : LocallyIntegrable w volume) (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g) :
    ContDiff ℝ ∞ (conv w g) :=
  hc.contDiff_convolution_right (lsmul ℝ ℝ) hw hg

private theorem conv_additive {w g : Plane → ℝ} {k : ℕ} (hk : 0 < k)
    (hw : LocallyIntegrable w volume) (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g)
    (hs : tsupport g ⊆ closedBall 0 1)
    (hB : ∀ a : Plane, (∫ z in closedBall a 1, |w z|) ≤ B)
    (hzero : ∀ a, conv w (passBTestDerivative k g) a = 0) :
    ∀ x y, conv w g (x, y) = conv w g (x, 0) + conv w g (0, y) - conv w g (0, 0) := by
  refine (passBMixedDeriv_eq_zero_iff_additive k hk (fun x y ↦ conv w g (x, y)) ?_ ?_ ?_ ?_).mp
    (fun x y ↦ (mixed_conv hw hg hc k x y).trans (hzero (x, y)))
  · intro x
    exact ((contDiff_conv hw hg hc).comp (contDiff_const.prodMk contDiff_id)).of_le
      (show (2 : ℕ∞ω) ≤ ∞ from WithTop.coe_le_coe.mpr le_top)
  · intro y
    have heq (u : ℝ) := congrFun (iteratedDeriv_conv_along hw hg hc (hasDerivAt_ySlice u) 2) y
    rw [funext heq]
    exact (contDiff_conv hw (contDiff_iterate_along hg yAxis 2)
      (compact_iterate_along hc yAxis 2)).comp (contDiff_id.prodMk contDiff_const)
  · obtain ⟨C, hC⟩ := conv_bounded hw hg.continuous hc hs hB
    exact ⟨C, fun x y ↦ hC (x, y)⟩
  · intro y n
    obtain ⟨C, hC⟩ := conv_bounded hw
      (contDiff_iterate_along (contDiff_iterate_along hg yAxis 2) xAxis n).continuous
      (compact_iterate_along (compact_iterate_along hc yAxis 2) xAxis n)
      ((tsupport_iterate_along_subset _ xAxis n).trans
        ((tsupport_iterate_along_subset g yAxis 2).trans hs)) hB
    refine ⟨C, fun x ↦ ?_⟩
    change |passBMixedDeriv n (fun a b ↦ conv w g (a, b)) x y| ≤ C
    rw [mixed_conv hw hg hc]
    exact hC (x, y)

private noncomputable def reflect (a : Plane) (g : Plane → ℝ) : Plane → ℝ :=
  fun z ↦ g (a - z)

private theorem along_reflect {g : Plane → ℝ} (hg : ContDiff ℝ ∞ g) (a v : Plane) :
    along v (reflect a g) = (-1 : ℝ) • reflect a (along v g) := by
  funext z
  have hd := ((hg.differentiable (by simp) (a - z)).hasFDerivAt.comp z
    ((hasFDerivAt_const a z).sub (hasFDerivAt_id z)))
  change fderiv ℝ (g ∘ fun q ↦ a - q) z v = -1 * fderiv ℝ g (a - z) v
  rw [hd.fderiv]
  simp

private theorem along_smul (v : Plane) (c : ℝ) (g : Plane → ℝ) :
    along v (c • g) = c • along v g := by
  funext z
  change fderiv ℝ (c • g) z v = _
  rw [fderiv_const_smul_field c]
  rfl

private theorem iterate_along_smul (v : Plane) (c : ℝ) (g : Plane → ℝ) (n : ℕ) :
    (along v)^[n] (c • g) = c • ((along v)^[n] g) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, along_smul, Function.iterate_succ_apply']

private theorem iterate_along_reflect {g : Plane → ℝ} (hg : ContDiff ℝ ∞ g)
    (a v : Plane) (n : ℕ) :
    (along v)^[n] (reflect a g) = (-1 : ℝ)^n • reflect a ((along v)^[n] g) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, along_smul,
      along_reflect (contDiff_iterate_along hg v n), smul_smul,
      ← pow_succ, Function.iterate_succ_apply']

private theorem passBTestDerivative_reflect {g : Plane → ℝ} (hg : ContDiff ℝ ∞ g)
    (a : Plane) (k : ℕ) :
    passBTestDerivative k (reflect a g) =
      (-1 : ℝ)^k • reflect a (passBTestDerivative k g) := by
  unfold passBTestDerivative
  rw [iterate_along_reflect hg a yAxis 2, iterate_along_smul,
    iterate_along_reflect (contDiff_iterate_along hg yAxis 2), smul_smul]
  norm_num

private theorem conv_mixed_zero_of_test_zero {k : ℕ} {w g : Plane → ℝ}
    (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g)
    (hzero : ∀ η : Plane → ℝ, ContDiff ℝ ∞ η → HasCompactSupport η →
      (∫ z, w z * passBTestDerivative k η z) = 0) (a : Plane) :
    conv w (passBTestDerivative k g) a = 0 := by
  have h := hzero (reflect a g) (hg.comp (contDiff_const.sub contDiff_id))
    (hc.comp_homeomorph (Homeomorph.subLeft a))
  rw [passBTestDerivative_reflect hg a k] at h
  have h' : (-1 : ℝ)^k * (∫ z, w z * passBTestDerivative k g (a - z)) = 0 := by
    rw [← integral_const_mul]
    convert h using 1
    apply integral_congr_ae
    filter_upwards with z
    change (-1 : ℝ)^k * (w z * passBTestDerivative k g (a - z)) =
      w z * ((-1 : ℝ)^k * passBTestDerivative k g (a - z))
    rw [mul_left_comm]
  rw [conv_eq_integral]
  exact (mul_eq_zero.mp h').resolve_left (pow_ne_zero k (by norm_num))

private noncomputable def shrinkBump (n : ℕ) : ContDiffBump (0 : Plane) :=
  { rIn := (1 / ((n : ℝ) + 1)) / 2
    rOut := 1 / ((n : ℝ) + 1)
    rIn_pos := by positivity
    rIn_lt_rOut := by
      have h : 0 < 1 / ((n : ℝ) + 1) := by positivity
      linarith }

private theorem shrinkBump_radius_le_one (n : ℕ) : (shrinkBump n).rOut ≤ 1 := by
  change 1 / ((n : ℝ) + 1) ≤ 1
  exact (div_le_one (by positivity)).mpr (le_add_of_nonneg_left (Nat.cast_nonneg n))

private theorem conv_flip (w g : Plane → ℝ) :
    (g ⋆[lsmul ℝ ℝ, volume] w) = conv w g := by
  have hflip : (lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ).flip = lsmul ℝ ℝ := by
    apply ContinuousLinearMap.ext
    intro a
    apply ContinuousLinearMap.ext
    intro b
    exact mul_comm b a
  exact convolution_symm (μ := (volume : Measure Plane)) (lsmul ℝ ℝ) hflip

/-- Weak annihilation of the Pass B mixed derivative forces actual fixed-axis
additivity almost everywhere for locally integrable interactions with uniformly
bounded absolute mass on unit balls. The weak hypothesis tests against every smooth
compactly supported function, with the harmless distributional sign omitted. -/
theorem ae_additive_of_passB_weak_mixedDeriv_eq_zero (k : ℕ) (hk : 0 < k)
    (w : ℝ × ℝ → ℝ) (hw : LocallyIntegrable w volume)
    (hmass : ∃ B : ℝ, ∀ a : ℝ × ℝ, (∫ z in closedBall a 1, |w z|) ≤ B)
    (hzero : ∀ η : ℝ × ℝ → ℝ, ContDiff ℝ ∞ η → HasCompactSupport η →
      (∫ z, w z * passBTestDerivative k η z) = 0) :
    ∃ f h : ℝ → ℝ, LocallyIntegrable f volume ∧ LocallyIntegrable h volume ∧
      ∀ᵐ z ∂volume, w z = f z.1 + h z.2 := by
  obtain ⟨B, hB⟩ := hmass
  let g (n : ℕ) := (shrinkBump n).normed (volume : Measure Plane)
  have hg (n : ℕ) : ContDiff ℝ ∞ (g n) := (shrinkBump n).contDiff_normed
  have hcompact (n : ℕ) : HasCompactSupport (g n) := (shrinkBump n).hasCompactSupport_normed
  have hsupp (n : ℕ) : tsupport (g n) ⊆ closedBall 0 1 := by
    change tsupport ((shrinkBump n).normed (volume : Measure Plane)) ⊆ closedBall 0 1
    rw [(shrinkBump n).tsupport_normed_eq]
    exact closedBall_subset_closedBall (shrinkBump_radius_le_one n)
  have hadd (n : ℕ) := conv_additive hk hw (hg n) (hcompact n) (hsupp n) hB
    (conv_mixed_zero_of_test_zero (hg n) (hcompact n) hzero)
  have hradius : Tendsto (fun n ↦ (shrinkBump n).rOut) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hratio : ∀ᶠ n in atTop, (shrinkBump n).rOut ≤ 2 * (shrinkBump n).rIn := by
    filter_upwards with n
    change 1 / ((n : ℝ) + 1) ≤ 2 * ((1 / ((n : ℝ) + 1)) / 2)
    linarith
  have hlim : ∀ᵐ z ∂volume, Tendsto (fun n ↦ conv w (g n) z) atTop (𝓝 (w z)) := by
    filter_upwards [ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable hradius
        hratio hw]
      with z hz
    simpa only [conv_flip] using hz
  obtain ⟨x₀, y₀, hf, hh, heq⟩ := ae_eq_additive_of_ae_tendsto hadd hw hlim
  refine ⟨fun x ↦ w (x, y₀), fun y ↦ w (x₀, y) - w (x₀, y₀), hf,
    hh.sub (locallyIntegrable_const _), ?_⟩
  filter_upwards [heq] with z hz
  linarith

private theorem locallyIntegrable_coordinate_lifts {f h : ℝ → ℝ}
    (hf : LocallyIntegrable f volume) (hh : LocallyIntegrable h volume) :
    LocallyIntegrable (fun z : Plane ↦ f z.1) volume ∧
      LocallyIntegrable (fun z : Plane ↦ h z.2) volume := by
  constructor <;> rw [locallyIntegrable_iff] <;> intro K hK
  · let A := Prod.fst '' K
    let B := Prod.snd '' K
    have hA := hK.image continuous_fst
    have hB := hK.image continuous_snd
    have : IsFiniteMeasure ((volume : Measure ℝ).restrict B) :=
      ⟨by simpa using hB.measure_lt_top (μ := (volume : Measure ℝ))⟩
    have hprod := (hf.integrableOn_isCompact hA).comp_fst ((volume : Measure ℝ).restrict B)
    rw [Measure.prod_restrict] at hprod
    exact (show IntegrableOn (fun z : Plane ↦ f z.1) (A ×ˢ B) volume from hprod).mono_set
      (fun z hz ↦ ⟨mem_image_of_mem _ hz, mem_image_of_mem _ hz⟩)
  · let A := Prod.fst '' K
    let B := Prod.snd '' K
    have hA := hK.image continuous_fst
    have hB := hK.image continuous_snd
    have : IsFiniteMeasure ((volume : Measure ℝ).restrict A) :=
      ⟨by simpa using hA.measure_lt_top (μ := (volume : Measure ℝ))⟩
    have hprod := (hh.integrableOn_isCompact hB).comp_snd ((volume : Measure ℝ).restrict A)
    rw [Measure.prod_restrict] at hprod
    exact (show IntegrableOn (fun z : Plane ↦ h z.2) (A ×ˢ B) volume from hprod).mono_set
      (fun z hz ↦ ⟨mem_image_of_mem _ hz, mem_image_of_mem _ hz⟩)

private theorem along_commute {g : Plane → ℝ} (hg : ContDiff ℝ ∞ g) (u v : Plane) :
    along u (along v g) = along v (along u g) := by
  funext z
  unfold along
  have hd : DifferentiableAt ℝ (fderiv ℝ g) z :=
    ((hg.fderiv_right (m := 1) (by decide)).differentiable (by decide)).differentiableAt
  rw [fderiv_clm_apply hd (differentiableAt_const v), fderiv_clm_apply hd
      (differentiableAt_const u)]
  simpa only [fderiv_const_apply, comp_zero, zero_add, flip_apply] using
    (second_derivative_symmetric
    (fun q ↦ (hg.differentiable (by simp) q).hasFDerivAt) hd.hasFDerivAt u v)

private theorem along_iterate_commute {g : Plane → ℝ} (hg : ContDiff ℝ ∞ g)
    (u v : Plane) (n : ℕ) :
    along u ((along v)^[n] g) = (along v)^[n] (along u g) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', along_commute (contDiff_iterate_along hg v n), ih,
      Function.iterate_succ_apply']

private theorem integral_mul_along_eq_zero {f g : Plane → ℝ} {v : Plane}
    (hf : LocallyIntegrable f volume) (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g)
    (hfc : ∀ z, HasLineDerivAt ℝ f 0 z v) :
    (∫ z, f z * along v g z) = 0 := by
  have (z : Plane) : HasLineDerivAt ℝ g (along v g z) z v :=
    ((hg.differentiable (by simp) z).hasFDerivAt).hasLineDerivAt v
  have h₁ : Integrable (fun z : Plane ↦ f z * along v g z) volume :=
    hf.integrable_smul_right_of_hasCompactSupport (contDiff_along hg v).continuous
      (hc.of_isClosed_subset (isClosed_tsupport _) (tsupport_fderiv_apply_subset ℝ v))
  have h₂ : Integrable (fun z : Plane ↦ f z * g z) volume :=
    hf.integrable_smul_right_of_hasCompactSupport hg.continuous hc
  have h₀ : Integrable (fun z : Plane ↦ (lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ) 0 (g z)) volume := by
    simp
  simpa only [lsmul_apply, smul_eq_mul, zero_mul, integral_zero, neg_zero] using
    (integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable
      (μ := (volume : Measure Plane)) h₀ h₁ h₂ (fun z _ ↦ hfc z) (fun z _ ↦ this z))

/-- Fixed-axis additivity with locally integrable representatives annihilates
the weak Pass B mixed derivative. -/
theorem passB_weak_mixedDeriv_eq_zero_of_ae_additive {k : ℕ} (hk : 0 < k)
    {w : ℝ × ℝ → ℝ} (hadd : ∃ f h : ℝ → ℝ, LocallyIntegrable f volume ∧
      LocallyIntegrable h volume ∧ ∀ᵐ z ∂volume, w z = f z.1 + h z.2)
    {η : ℝ × ℝ → ℝ} (hη : ContDiff ℝ ∞ η) (hc : HasCompactSupport η) :
    (∫ z, w z * passBTestDerivative k η z) = 0 := by
  obtain ⟨f, h, hf, hh, hw⟩ := hadd
  obtain ⟨hF, hH⟩ := locallyIntegrable_coordinate_lifts hf hh
  let T := passBTestDerivative k η
  have hT : Continuous T :=
    (contDiff_iterate_along (contDiff_iterate_along hη yAxis 2) xAxis k).continuous
  have hTc : HasCompactSupport T := compact_iterate_along (compact_iterate_along hc yAxis 2) xAxis k
  have hFzero : (∫ z : Plane, f z.1 * T z) = 0 := by
    have hy : T = along yAxis ((along xAxis)^[k] (along yAxis η)) := by
      unfold T passBTestDerivative
      rw [along_iterate_commute (contDiff_along hη yAxis)]
      rfl
    rw [hy]
    exact integral_mul_along_eq_zero hF
      (contDiff_iterate_along (contDiff_along hη yAxis) xAxis k)
      (compact_iterate_along
        (hc.of_isClosed_subset (isClosed_tsupport _) (tsupport_fderiv_apply_subset ℝ yAxis))
        xAxis k) (fun z ↦ by
          change HasDerivAt (fun t : ℝ ↦ f (z + t • yAxis).1) 0 0
          simpa [yAxis] using hasDerivAt_const (0 : ℝ) (f z.1))
  have hHzero : (∫ z : Plane, h z.2 * T z) = 0 := by
    obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk)
    unfold T passBTestDerivative
    rw [hn, Function.iterate_succ_apply']
    exact integral_mul_along_eq_zero hH
      (contDiff_iterate_along (contDiff_iterate_along hη yAxis 2) xAxis n)
      (compact_iterate_along (compact_iterate_along hc yAxis 2) xAxis n) (fun z ↦ by
        change HasDerivAt (fun t : ℝ ↦ h (z + t • xAxis).2) 0 0
        simpa [xAxis] using hasDerivAt_const (0 : ℝ) (h z.2))
  change (∫ z, w z * T z) = 0
  calc
    (∫ z, w z * T z) = ∫ z, (f z.1 * T z + h z.2 * T z) := by
      apply integral_congr_ae
      filter_upwards [hw] with z hz
      rw [hz, add_mul]
    _ = (∫ z, f z.1 * T z) + (∫ z, h z.2 * T z) :=
      integral_add (hF.integrable_smul_right_of_hasCompactSupport hT hTc)
        (hH.integrable_smul_right_of_hasCompactSupport hT hTc)
    _ = 0 := by rw [hFzero, hHzero, add_zero]

/-- The weak derivative part of the exact translated-response nullspace is an
equivalence on the uniformly locally integrable interaction class. -/
theorem passB_weak_mixedDeriv_eq_zero_iff_ae_additive (k : ℕ) (hk : 0 < k)
    (w : ℝ × ℝ → ℝ) (hw : LocallyIntegrable w volume)
    (hmass : ∃ B : ℝ, ∀ a : ℝ × ℝ, (∫ z in closedBall a 1, |w z|) ≤ B) :
    (∀ η : ℝ × ℝ → ℝ, ContDiff ℝ ∞ η → HasCompactSupport η →
      (∫ z, w z * passBTestDerivative k η z) = 0) ↔
      ∃ f h : ℝ → ℝ, LocallyIntegrable f volume ∧ LocallyIntegrable h volume ∧
        ∀ᵐ z ∂volume, w z = f z.1 + h z.2 :=
  ⟨ae_additive_of_passB_weak_mixedDeriv_eq_zero k hk w hw hmass,
    fun h η hs hc ↦ passB_weak_mixedDeriv_eq_zero_of_ae_additive hk h (η := η) hs hc⟩

private abbrev Test := 𝓓((⊤ : TopologicalSpace.Opens Plane), ℝ)
private abbrev Dist := 𝓓'((⊤ : TopologicalSpace.Opens Plane), ℝ)

private noncomputable def distAlong (v : Plane) (T : Dist) : Dist :=
  Distribution.lineDerivCLM v T

private noncomputable def testAlong (v : Plane) (η : Test) : Test :=
  TestFunction.lineDerivCLM ℝ v η

private theorem testAlong_coe (v : Plane) (η : Test) : ⇑(testAlong v η) = along v η := by
  funext z
  unfold testAlong along
  rw [TestFunction.lineDerivCLM_apply_of_le (by simp)]
  exact ((η.contDiff.differentiable (by simp)) z).lineDeriv_eq_fderiv

private theorem testAlong_iterate_coe (v : Plane) (n : ℕ) (η : Test) :
    ⇑((testAlong v)^[n] η) = (along v)^[n] η := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', testAlong_coe, ih, Function.iterate_succ_apply']

private theorem distAlong_iterate_apply (v : Plane) (n : ℕ) (T : Dist) (η : Test) :
    ((distAlong v)^[n] T) η = (-1 : ℝ)^n * T ((testAlong v)^[n] η) := by
  induction n generalizing η with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    change Distribution.lineDerivCLM v ((distAlong v)^[n] T) η = _
    rw [Distribution.lineDerivCLM_apply]
    change -((distAlong v)^[n] T) (testAlong v η) = _
    rw [ih, Function.iterate_succ_apply (f := testAlong v), pow_succ]
    ring

private theorem swap_iterate_along_two {η : Plane → ℝ} (hη : ContDiff ℝ ∞ η)
    (u v : Plane) (n : ℕ) :
    (along u)^[2] ((along v)^[n] η) = (along v)^[n] ((along u)^[2] η) := by
  change along u (along u ((along v)^[n] η)) = (along v)^[n] (along u (along u η))
  rw [along_iterate_commute hη]
  exact along_iterate_commute (contDiff_along hη u) u v n

/-- The mixed distributional derivative uses the actual two coordinate directions,
taking order two in the second coordinate and then order `k` in the first. -/
noncomputable def passBDistributionDerivative (k : ℕ)
    (T : 𝓓'((⊤ : TopologicalSpace.Opens (ℝ × ℝ)), ℝ)) :
    𝓓'((⊤ : TopologicalSpace.Opens (ℝ × ℝ)), ℝ) :=
  (distAlong xAxis)^[k] ((distAlong yAxis)^[2] T)

private theorem passBDistributionDerivative_apply {w : Plane → ℝ}
    (hw : LocallyIntegrable w volume) (k : ℕ) (η : Test) :
    passBDistributionDerivative k (Distribution.ofFun ⊤ w volume ⊤) η =
      (-1 : ℝ)^k * ∫ z, w z * passBTestDerivative k η z := by
  unfold passBDistributionDerivative
  rw [distAlong_iterate_apply, distAlong_iterate_apply]
  norm_num only [neg_one_sq, one_mul]
  rw [Distribution.ofFun_apply (hw.locallyIntegrableOn _)]
  congr 1
  have heq : ⇑((testAlong yAxis)^[2] ((testAlong xAxis)^[k] η)) = passBTestDerivative k η := by
    rw [testAlong_iterate_coe, testAlong_iterate_coe, swap_iterate_along_two η.contDiff]
    rfl
  simp_rw [heq, smul_eq_mul, mul_comm (passBTestDerivative k η _)]

/-- For locally integrable interactions with uniformly bounded absolute unit-ball
mass, the Pass B mixed distributional derivative vanishes exactly for
fixed-axis sums almost everywhere. -/
theorem passBDistributionDerivative_eq_zero_iff_ae_additive (k : ℕ) (hk : 0 < k)
    (w : ℝ × ℝ → ℝ) (hw : LocallyIntegrable w volume)
    (hmass : ∃ B : ℝ, ∀ a : ℝ × ℝ, (∫ z in closedBall a 1, |w z|) ≤ B) :
    passBDistributionDerivative k (Distribution.ofFun ⊤ w volume ⊤) = 0 ↔
      ∃ f h : ℝ → ℝ, LocallyIntegrable f volume ∧ LocallyIntegrable h volume ∧
        ∀ᵐ z ∂volume, w z = f z.1 + h z.2 := by
  rw [← passB_weak_mixedDeriv_eq_zero_iff_ae_additive k hk w hw hmass]
  constructor
  · intro hz η hs hc
    let ψ : Test := ⟨η, hs, hc, subset_univ _⟩
    have h := congrArg (fun T : Dist ↦ T ψ) hz
    change passBDistributionDerivative k (Distribution.ofFun ⊤ w volume ⊤) ψ = 0 at h
    rw [passBDistributionDerivative_apply hw] at h
    exact (mul_eq_zero.mp h).resolve_left (pow_ne_zero k (by norm_num))
  · intro hz
    ext η
    rw [passBDistributionDerivative_apply hw, hz η η.contDiff η.hasCompactSupport, mul_zero]
    rfl

end C187
