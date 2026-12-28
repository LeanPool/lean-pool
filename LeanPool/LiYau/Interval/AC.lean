/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
public import LeanPool.LiYau.Interval.Core

/-! # Absolutely continuous representatives of interval form elements -/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ContDiff

namespace LiYau.Interval

lemma zero_of_tests (w : H) (hm : (∫ x, w x) = 0)
    (ht : ∀ φ : ℝ → ℝ, ContDiff ℝ 1 φ → φ 0 = 0 ∧ φ 1 = 0 →
      (∫ x : X, deriv φ x * w x) = 0) : w = 0 := by
  have he : DenseRange embed := ContinuousMap.toLp_denseRange ℝ volume ℝ (by norm_num)
  suffices hh : ∀ f : C(X,ℝ), inner ℝ (embed f) w = 0 by
    have e := he.equalizer (g := fun z => inner ℝ z w) (h := fun _ => (0:ℝ))
      (continuous_id.inner continuous_const) continuous_const (funext hh)
    have hw : inner ℝ w w = 0 := congrFun e w
    rw [real_inner_self_eq_norm_sq] at hw
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hw)
  intro f
  let m := ∫ x, f x
  let g : ℝ → ℝ := fun x => f (projIcc 0 1 zero_le_one x) - m
  have hg : Continuous g := (f.continuous.comp continuous_projIcc).sub continuous_const
  have eg (x : X) : g x = f x - m := by unfold g; rw [projIcc_of_mem _ x.property]
  let φ := fun t => ∫ x in (0:ℝ)..t, g x
  have hd (t : ℝ) : HasDerivAt φ (g t) t := intervalIntegral.integral_hasDerivAt_right
    (hg.intervalIntegrable _ _) (hg.stronglyMeasurableAtFilter _ _) hg.continuousAt
  have ed : deriv φ = g := funext fun t => (hd t).deriv
  have hc : ContDiff ℝ 1 φ := contDiff_one_iff_deriv.mpr
    ⟨fun t => (hd t).differentiableAt,by rw [ed]; exact hg⟩
  have hf := f.continuous.integrable_of_hasCompactSupport (μ := volume)
    (HasCompactSupport.of_compactSpace _)
  have h1 : φ 1 = 0 := by
    unfold φ
    rw [← integral_interval g]
    simp_rw [eg]
    rw [integral_sub hf (integrable_const m)]
    simp [m]
  have h := ht φ hc ⟨by simp [φ],h1⟩
  have hi := (Lp.memLp w).integrable (by norm_num)
  simp_rw [ed,eg,sub_mul] at h
  have hfw : MemLp f 2 volume := f.continuous.memLp_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)
  rw [integral_sub (show Integrable (fun x => f x * w x) volume from hfw.integrable_mul
    (Lp.memLp w)) (hi.const_mul m),
    integral_const_mul,hm,mul_zero,sub_zero] at h
  rw [pair_integral]
  exact h

lemma acContinuous {f : ℝ → ℝ} (hf : AbsolutelyContinuousOnInterval f 0 1) :
    Continuous (fun x : X => f x) := by
  have h := hf.continuousOn
  rw [uIcc_of_le zero_le_one] at h
  exact continuousOn_iff_continuous_domRestrict.mp h

lemma ac_deriv_ae {f : ℝ → ℝ} (hf : AbsolutelyContinuousOnInterval f 0 1) :
    ∀ᵐ (x : X) ∂volume, DifferentiableAt ℝ f (x:ℝ) := by
  apply unitInterval.measurePreserving_subtypeVal.quasiMeasurePreserving.ae
    (p := fun x => DifferentiableAt ℝ f x)
  rw [ae_restrict_iff' measurableSet_Icc]
  simpa only [uIcc_of_le zero_le_one] using hf.ae_differentiableAt

theorem primitive (w : H) : ∃ p : ℝ → ℝ, AbsolutelyContinuousOnInterval p 0 1 ∧
    (∀ᵐ (x : X) ∂volume, HasDerivAt p (w x) x) ∧ p 0 = 0 ∧ p 1 = ∫ x, w x := by
  let g := fun x => w (projIcc 0 1 zero_le_one x)
  have eg (x : X) : g x = w x := by unfold g; rw [projIcc_of_mem _ x.property]
  have hi : IntervalIntegrable g volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one]
    apply (unitInterval.measurePreserving_subtypeVal.integrable_comp_emb
      (MeasurableEmbedding.subtypeVal measurableSet_Icc)).mp
    exact ((Lp.memLp (w)).integrable (by norm_num)).congr (ae_of_all _ fun x => (eg x).symm)
  let p := fun t => ∫ x in (0:ℝ)..t, g x
  have hp : AbsolutelyContinuousOnInterval p 0 1 :=
    hi.absolutelyContinuousOnInterval_intervalIntegral (by simp)
  refine ⟨p,hp,?_,by simp [p],?_⟩
  · have hd : ∀ᵐ x ∂(volume : Measure ℝ).restrict unitInterval, HasDerivAt p (g x) x := by
      rw [ae_restrict_iff' measurableSet_Icc]
      filter_upwards [hi.ae_hasDerivAt_integral] with x hx hx'
      exact hx (by rwa [uIcc_of_le zero_le_one]) 0 (by simp)
    filter_upwards
      [unitInterval.measurePreserving_subtypeVal.quasiMeasurePreserving.ae hd] with x hx
    exact hx.congr_deriv (eg x)
  · unfold p
    rw [← integral_interval g]
    simp_rw [eg]

lemma ac_primitive (u : F) : ∃ f : ℝ → ℝ, AbsolutelyContinuousOnInterval f 0 1 ∧
    (∀ᵐ (x : X) ∂volume, deriv f x = grad u x) ∧
    (∫ x : X, f x) = ∫ x, form.j u x := by
  obtain ⟨p,hp,hd,_,_⟩ := primitive (grad u)
  let c := (∫ x, form.j u x) - ∫ x : X, p x
  have hcc : AbsolutelyContinuousOnInterval (fun _ => c) 0 1 :=
    contDiffOn_const.absolutelyContinuousOnInterval
  refine ⟨fun t => p t + c,hp.add hcc,?_,?_⟩
  · filter_upwards [hd] with x hx
    exact (hx.add_const c).deriv
  · rw [integral_add ((acContinuous hp).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)) (integrable_const c)]
    simp [c]

theorem of_ac {f : ℝ → ℝ} (hf : AbsolutelyContinuousOnInterval f 0 1)
    {w : H} (hw : ∀ᵐ (x : X) ∂volume, deriv f x = w x) :
    ∃ v : F, (∀ᵐ (x : X) ∂volume, form.j v x = f x) ∧ grad v = w := by
  let fc : C(X,ℝ) := ⟨_,acContinuous hf⟩
  have he : ∀ᵐ (x : X) ∂volume, embed fc x = f x :=
    ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) volume fc
  suffices hh : WithLp.toLp 2 (embed fc,w) ∈ graph from ⟨⟨_,hh⟩,he,rfl⟩
  apply (mem_graph _).mpr
  intro φ hφ hs
  change inner ℝ (embed (restrictFn (deriv φ) (hφ.continuous_deriv (by simp)))) (embed fc) +
    inner ℝ (embed (restrictFn φ hφ.continuous)) w = 0
  rw [pair_integral,pair_integral]
  refine Eq.trans (congrArg₂ (· + ·) (integral_congr_ae ?_) (integral_congr_ae ?_))
    (ac_parts hf hφ hs)
  · exact he.mono fun x hx => congrArg (deriv φ x * ·) hx
  · exact hw.mono fun x hx => congrArg (φ x * ·) hx.symm

theorem representative (u : F) : ∃ f : ℝ → ℝ, AbsolutelyContinuousOnInterval f 0 1 ∧
    (∀ᵐ (x : X) ∂volume, form.j u x = f x) ∧ (∀ᵐ (x : X) ∂volume, deriv f x = grad u x) := by
  obtain ⟨f,hf,hd,hm⟩ := ac_primitive u
  obtain ⟨v,hv,hg⟩ := of_ac hf hd
  suffices he : form.j (u-v) = 0 by
    have e : u = v := sub_eq_zero.mp (injective (he.trans (map_zero form.j).symm))
    exact ⟨f,hf,e.symm ▸ hv,hd⟩
  apply zero_of_tests
  · rw [map_sub]
    have he := Lp.coeFn_sub (form.j u) (form.j v)
    rw [integral_congr_ae he]
    simp only [Pi.sub_apply]
    rw [integral_sub ((Lp.memLp _).integrable (by norm_num)) ((Lp.memLp _).integrable
      (by norm_num)),
      integral_congr_ae hv,hm,sub_self]
  intro φ hφ hs
  have h := by_parts (u-v) φ hφ hs
  rw [map_sub grad,hg,sub_self] at h
  have hz : (∫ x : X, φ x * (0 : H) x) = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [Lp.coeFn_zero ℝ 2 (volume : Measure X)] with x hx
    exact mul_eq_zero_of_right _ hx
  rwa [hz,add_zero] at h

end LiYau.Interval
