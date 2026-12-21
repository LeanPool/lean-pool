/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.Brownian.Fdd.Increment

import all LeanPool.KPZDirectedLandscape.Brownian.Reflect.StoppedSymmetry
import LeanPool.KPZDirectedLandscape.Brownian.Bridge.Halves
import LeanPool.KPZDirectedLandscape.Brownian.Fdd.Symmetry

/-! Terminal reflection and the distribution of a closed upper hit for diffusion two. -/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace KPZDirectedLandscape.Brownian

/-- The closed upper hit of the relative path within a compact forward window. -/
@[expose] def upperHit (s : ℝ) (T : ℝ≥0) (u : ℝ) : Set C(ℝ, ℝ) :=
  {f | ∃ t ∈ Icc (0 : ℝ) (T : ℝ), u ≤ f (s + t) - f s}

private def reflectHalf (k : ℝ) (f : C(ℝ, ℝ)) : C(ℝ≥0, ℝ) :=
  ⟨fun t => k * f t, continuous_const.mul (f.continuous.comp continuous_subtype_val)⟩

private theorem measurable_reflectHalf (k : ℝ) : Measurable (reflectHalf k) :=
  ContinuousMap.measurable_iff_eval.2 fun t =>
    measurable_const.mul (ContinuousMap.measurable_eval (t : ℝ))

private theorem reflectHalf_relative (k s : ℝ) (t : ℝ≥0) (f : C(ℝ, ℝ)) :
    reflectHalf k (reanchor s f) t - reflectHalf k (reanchor s f) 0 =
      k * (f (s + t) - f s) := by
  change k * (f (s + (t : ℝ)) - f s) - k * (f (s + ((0 : ℝ≥0) : ℝ)) - f s) = _
  rw [NNReal.coe_zero, add_zero, sub_self, mul_zero, sub_zero]

private theorem upperHit_eq_preimage_oneSided (s : ℝ) (T : ℝ≥0) (u : ℝ)
    {c : ℝ} (hc : 0 < c) :
    upperHit s T u = (reflectHalf c⁻¹ ∘ reanchor s) ⁻¹' oneSidedUpperHit T (u / c) := by
  ext f
  change (∃ t ∈ Icc (0 : ℝ) (T : ℝ), u ≤ f (s + t) - f s) ↔
    ∃ t : ℝ≥0, t ≤ T ∧ u / c ≤
      reflectHalf c⁻¹ (reanchor s f) t - reflectHalf c⁻¹ (reanchor s f) 0
  simp only [reflectHalf_relative, ← div_eq_inv_mul, div_le_div_iff_of_pos_right hc]
  exact ⟨fun ⟨t, ht, hu⟩ => ⟨⟨t, ht.1⟩, ht.2, hu⟩,
    fun ⟨t, ht, hu⟩ => ⟨t, ⟨t.coe_nonneg, NNReal.coe_le_coe.mpr ht⟩, hu⟩⟩

theorem measurableSet_upperHit (s : ℝ) (T : ℝ≥0) (u : ℝ) :
    MeasurableSet (upperHit s T u) := by
  rw [upperHit_eq_preimage_oneSided s T u (show (0 : ℝ) < 1 from zero_lt_one)]
  exact (measurableSet_oneSidedUpperHit _ _).preimage
    ((measurable_reflectHalf _).comp (measurable_reanchor s))

private theorem isBrownianReal_reflectHalf_map {W : PathLaw} (hW : is_two_sided_wiener₂ W) :
    IsBrownianReal (fun t (f : C(ℝ≥0, ℝ)) => f t)
      ((W.map (reflectHalf (Real.sqrt 2)⁻¹) : ProbabilityMeasure C(ℝ≥0, ℝ)) : Measure C(ℝ≥0,
        ℝ)) := by
  have hpos := ((is_two_sided_brownian_iff_standardized_halves 2 (by norm_num) 0 W).1 hW).1
  let k := (Real.sqrt 2)⁻¹
  refine ⟨⟨fun I => ?_⟩, Filter.Eventually.of_forall fun f => f.continuous⟩
  let eval : C(ℝ≥0, ℝ) → (I → ℝ) := fun f t => f t
  have he : Measurable eval := Measurable.of_eval fun t => ContinuousMap.measurable_eval (t : ℝ≥0)
  refine ⟨he.aemeasurable, ?_⟩
  change ((W : Measure C(ℝ, ℝ)).map (reflectHalf k)).map eval = _
  rw [Measure.map_map he (measurable_reflectHalf k)]
  have heval : (eval ∘ reflectHalf k) =
      fun f => I.restrict (fun t => standardizedHalf 2 0 (fun x => (x : ℝ)) t f) := by
    funext f t
    change k * f t = (Real.sqrt ((2 : ℝ≥0) : ℝ))⁻¹ * (f t - 0 * (t : ℝ))
    rw [zero_mul, sub_zero, NNReal.coe_ofNat]
  rw [heval]
  exact (hpos.toIsPreBrownianReal.hasLaw I).map_eq

theorem measure_upperHit_terminal_eq_reflect {W : PathLaw} (hW : is_two_sided_wiener₂ W)
    (s : ℝ) {T : ℝ≥0} (_hT : 0 < T) {u : ℝ} (hu : 0 < u)
    {A : Set ℝ} (hA : MeasurableSet A) (hle : A ⊆ Iio u) :
    (W : Measure C(ℝ, ℝ))
        (upperHit s T u ∩ {f | f (s + T) - f s ∈ A}) =
      (W : Measure C(ℝ, ℝ)) {f | 2 * u - (f (s + T) - f s) ∈ A} := by
  let c := Real.sqrt 2
  have hc : 0 < c := Real.sqrt_pos.2 (by norm_num)
  let F := reflectHalf c⁻¹ ∘ reanchor s
  let B := (fun x : ℝ => c * x) ⁻¹' A
  let V := W.map (reflectHalf c⁻¹)
  have hB : MeasurableSet B := hA.preimage (measurable_const.mul measurable_id)
  have hF : Measurable F := (measurable_reflectHalf _).comp (measurable_reanchor s)
  have hmap : (W : Measure C(ℝ, ℝ)).map F = (V : Measure C(ℝ≥0, ℝ)) := by
    rw [← Measure.map_map (measurable_reflectHalf _) (measurable_reanchor s), map_reanchor hW s]
    rfl
  have hvalue (f : C(ℝ, ℝ)) : c * (F f T - F f 0) = f (s + T) - f s := by
    change c * (reflectHalf c⁻¹ (reanchor s f) T - reflectHalf c⁻¹ (reanchor s f) 0) = _
    rw [reflectHalf_relative, ← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul]
  let L : Set C(ℝ≥0, ℝ) := oneSidedUpperHit T (u / c) ∩ {g | g T - g 0 ∈ B}
  let R : Set C(ℝ≥0, ℝ) := {g | 2 * (u / c) - (g T - g 0) ∈ B}
  have hm : Measurable (fun g : C(ℝ≥0, ℝ) => g T - g 0) :=
    (ContinuousMap.measurable_eval T).sub (ContinuousMap.measurable_eval 0)
  have hL : MeasurableSet L := (measurableSet_oneSidedUpperHit _ _).inter (hB.preimage hm)
  have hR : MeasurableSet R := hB.preimage (measurable_const.sub hm)
  have hrhit : R ⊆ oneSidedUpperHit T (u / c) := by
    intro g hg
    have hg' : c * (2 * (u / c) - (g T - g 0)) < u := hle hg
    have hd : c * (u / c) = u := by field_simp
    refine ⟨T, le_rfl, (le_of_lt ((mul_lt_mul_iff_right₀ hc).mp ?_))⟩
    rw [hd]
    linarith only [hg', hd]
  have hsym : (V : Measure C(ℝ≥0, ℝ)) L = (V : Measure C(ℝ≥0, ℝ)) R := by
    have hs := oneSidedUpperHit_terminal_symmetry (isBrownianReal_reflectHalf_map hW)
      T (div_pos hu hc) hB
    change (V : Measure C(ℝ≥0, ℝ)) L =
      (V : Measure C(ℝ≥0, ℝ)) (oneSidedUpperHit T (u / c) ∩ R) at hs
    rwa [inter_eq_right.mpr hrhit] at hs
  have hleft : F ⁻¹' L = upperHit s T u ∩ {f | f (s + T) - f s ∈ A} := by
    rw [upperHit_eq_preimage_oneSided s T u hc]
    ext f
    change (F f ∈ oneSidedUpperHit T (u / c) ∧ c * (F f T - F f 0) ∈ A) ↔
      (F f ∈ oneSidedUpperHit T (u / c) ∧ f (s + T) - f s ∈ A)
    rw [hvalue]
  have hright : F ⁻¹' R = {f | 2 * u - (f (s + T) - f s) ∈ A} := by
    ext f
    change c * (2 * (u / c) - (F f T - F f 0)) ∈ A ↔
      2 * u - (f (s + T) - f s) ∈ A
    have hd : c * (u / c) = u := by field_simp
    rw [mul_sub, mul_comm 2, ← mul_assoc, hd, mul_comm u, hvalue]
  rw [← hmap, Measure.map_apply hF hL, Measure.map_apply hF hR, hleft, hright] at hsym
  exact hsym

theorem measure_upperHit_eq_two_mul {W : PathLaw} (hW : is_two_sided_wiener₂ W)
    (s : ℝ) {T : ℝ≥0} (hT : 0 < T) {u : ℝ} (hu : 0 < u) :
    (W : Measure C(ℝ, ℝ)) (upperHit s T u) =
      2 * (W : Measure C(ℝ, ℝ)) {f | u ≤ f (s + T) - f s} := by
  let μ : Measure C(ℝ, ℝ) := W
  let X : C(ℝ, ℝ) → ℝ := fun f => f (s + T) - f s
  let low := upperHit s T u ∩ X ⁻¹' Iio u
  let high := X ⁻¹' Ici u
  let above := X ⁻¹' Ioi u
  let atLevel := X ⁻¹' {u}
  have hm : Measurable X :=
    (ContinuousMap.measurable_eval (s + T)).sub (ContinuousMap.measurable_eval s)
  have hhigh : high ⊆ upperHit s T u := fun f hf =>
    ⟨T, ⟨T.coe_nonneg, le_rfl⟩, hf⟩
  have hsplit : low ∪ high = upperHit s T u := by
    ext f
    exact ⟨fun h => h.elim And.left (fun hh => hhigh hh), fun hf =>
      (lt_or_ge (X f) u).elim (fun hl => Or.inl ⟨hf, hl⟩) Or.inr⟩
  have hdisj : Disjoint low high :=
    disjoint_left.2 fun _ hl hh => (not_lt_of_ge hh) hl.2
  have hlow : μ low = μ above := by
    have hr := measure_upperHit_terminal_eq_reflect hW s hT hu measurableSet_Iio
      (Subset.rfl : Iio u ⊆ Iio u)
    have he : {f : C(ℝ, ℝ) | 2 * u - (f (s + T) - f s) ∈ Iio u} = above := by
      ext f
      change 2 * u - X f < u ↔ u < X f
      constructor <;> intro h <;> linarith only [h]
    rwa [he] at hr
  have hv : (2 : ℝ≥0) * T ≠ 0 := mul_ne_zero (by norm_num) hT.ne'
  have hatom : μ atLevel = 0 := by
    have hl := (hasLaw_increment hW s (s + T)).map_eq
    have htime : s + (T : ℝ) - s = T := add_sub_cancel_left s (T : ℝ)
    rw [htime, zero_mul, abs_of_nonneg T.coe_nonneg, Real.toNNReal_coe] at hl
    have := nullSingletonClass_gaussianReal (μ := 0) hv
    rw [← Measure.map_apply hm (measurableSet_singleton u), hl, measure_singleton]
  have hhigh_eq : high = above ∪ atLevel := by
    ext f
    change u ≤ X f ↔ u < X f ∨ X f = u
    rw [le_iff_lt_or_eq, eq_comm]
  have hdisj' : Disjoint above atLevel := disjoint_left.2 fun f hf he => by
    change u < X f at hf
    change X f = u at he
    exact hf.ne he.symm
  have heq : μ high = μ above := by
    rw [hhigh_eq, measure_union hdisj' ((measurableSet_singleton u).preimage hm), hatom, add_zero]
  change μ (upperHit s T u) = 2 * μ high
  rw [← hsplit, measure_union hdisj (measurableSet_Ici.preimage hm), hlow, ← heq, two_mul]

end KPZDirectedLandscape.Brownian
