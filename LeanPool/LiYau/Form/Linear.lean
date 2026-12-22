/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import Mathlib.Analysis.Calculus.Deriv.Support
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import LeanPool.LiYau.Form.Weak

/-! # Linearity of local solutions and invariance under measurable a.e. changes -/

@[expose] public section

open MeasureTheory Set Filter
open scoped ContDiff

namespace LiYau.FormData

variable {X F : Type*} [MeasurableSpace X] [TopologicalSpace X] {μ : Measure X}
  [NormedAddCommGroup F] [NormedSpace ℝ F] {D : FormData μ F}
  {u v : ℝ → X → ℝ} {J I : Set ℝ} {O U : Set X} {f g : ℝ → F}

lemma Weak.congr [SFinite μ] (hu : D.Weak I U u)
    (hm : Measurable ((I ×ˢ U).indicator (fun q : ℝ × X => v q.1 q.2)))
    (he : ∀ᵐ q ∂((volume : Measure ℝ).prod μ), q ∈ I ×ˢ U → u q.1 q.2 = v q.1 q.2) :
    D.Weak I U v := by
  refine ⟨hm,?_⟩
  intro K hc hj hi V ho hk hv
  obtain ⟨w,hw,hh⟩ := hu.2 K hc hj hi V ho hk hv
  refine ⟨w,⟨hw.1,?_⟩,hh⟩
  filter_upwards [hw.2,Measure.ae_ae_of_ae_prod he] with s h h'
  intro hs
  filter_upwards [h hs,h'] with x hx hx'
  exact fun hV => (hx hV).trans (hx' ⟨hi hs,hv (subset_closure hV)⟩)


omit [TopologicalSpace X] in
private lemma test_int {w : ℝ → F} (hw : MemLp w 2 volume) (L : F →L[ℝ] ℝ)
      {η : ℝ → ℝ} (hc : Continuous η) (h : HasCompactSupport η) :
      Integrable (fun s => η s * L (w s)) volume := by
  simpa only [smul_eq_mul] using ((hw.continuousLinearMap_comp L).locallyIntegrable (by norm_num)
      ).integrable_smul_left_of_hasCompactSupport hc h

lemma Equation.add (hj : IsCompact J) (hf : MemLp f 2 volume) (hg : MemLp g 2 volume)
    (he : D.Equation J O f) (he' : D.Equation J O g) :
    D.Equation J O (fun s => f s + g s) := by
  intro ζ hζ hs φ hφ
  have hk : HasCompactSupport ζ := hj.of_isClosed_subset (isClosed_tsupport _)
    (hs.trans interior_subset)
  have h1 := test_int hf (D.mass φ) (hζ.continuous_deriv (by simp)) hk.deriv
  have h2 := test_int hg (D.mass φ) (hζ.continuous_deriv (by simp)) hk.deriv
  have h3 := test_int hf (D.energy.flip φ) hζ.continuous hk
  have h4 := test_int hg (D.energy.flip φ) hζ.continuous hk
  simp only [ContinuousLinearMap.flip_apply] at h3 h4
  change _ = ∫ s, ζ s * D.energy.flip φ (f s + g s)
  simp only [map_add,mul_add]
  simp only [ContinuousLinearMap.flip_apply]
  rw [integral_add h1 h2,integral_add h3 h4,he ζ hζ hs φ hφ,he' ζ hζ hs φ hφ]

lemma Weak.add (hu : D.Weak I U u) (hv : D.Weak I U v) :
    D.Weak I U (fun s x => u s x + v s x) := by
  constructor
  · convert hu.1.add hv.1 using 1
    ext q
    by_cases h : q ∈ I ×ˢ U <;> simp [h]
  intro K hc hj hi V ho hk hV
  obtain ⟨w,hw,he⟩ := hu.2 K hc hj hi V ho hk hV
  obtain ⟨z,hz,he'⟩ := hv.2 K hc hj hi V ho hk hV
  refine ⟨_,⟨hw.1.add hz.1,?_⟩,he.add hc hw.1 hz.1 he'⟩
  filter_upwards [hw.2,hz.2] with s h h'
  intro hs
  rw [Pi.add_apply,map_add]
  filter_upwards [h hs,h' hs,Lp.coeFn_add (D.j (w s)) (D.j (z s))] with x hx hx' hh
  intro hV'
  rw [hh,Pi.add_apply,hx hV',hx' hV']

lemma Weak.smul (hu : D.Weak I U u) (a : ℝ) :
    D.Weak I U (fun s x => a * u s x) := by
  constructor
  · convert (measurable_const (a := a)).mul hu.1 using 1
    ext q
    by_cases h : q ∈ I ×ˢ U <;> simp [h]
  intro K hc hj hi V ho hk hV
  obtain ⟨w,hw,he⟩ := hu.2 K hc hj hi V ho hk hV
  refine ⟨fun s => a • w s,⟨hw.1.const_smul a,?_⟩,?_⟩
  · filter_upwards [hw.2] with s h
    intro hs
    rw [map_smul]
    filter_upwards [h hs,Lp.coeFn_smul a (D.j (w s))] with x hx hh
    intro hV'
    rw [hh,Pi.smul_apply,hx hV',smul_eq_mul]
  intro ζ hζ hs φ hφ
  change _ = ∫ s, ζ s * D.energy.flip φ (a • w s)
  simp only [map_smul,smul_eq_mul]
  simp only [ContinuousLinearMap.flip_apply]
  simp_rw [mul_left_comm _ a,integral_const_mul,he ζ hζ hs φ hφ]

end LiYau.FormData
