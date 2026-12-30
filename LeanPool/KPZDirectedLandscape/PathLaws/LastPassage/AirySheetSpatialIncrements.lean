/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

import Mathlib.MeasureTheory.Order.Group.Lattice
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.AirySheetLawUniqueness
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.AirySheetReflectionLaw
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.ContinuumLandscapeLawInterface
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.ContinuumDyadicLandscapeLawInterface

/-! # Airy sheet spatial increments -/

@[expose] public section

open Filter MeasureTheory Set
open PathLaws.BrownianBridgeGibbs

namespace PathLaws.DL

/-- DOV `D:airy-sheet`: diagonal stationarity and the common zero-row coupling
transfer a two-point centered increment event to the actual line law. -/
theorem airySheet_row_increment_event
    (P : ProbabilityMeasure LineEnsemble)
    (σ : ProbabilityMeasure C(ℝ × ℝ, ℝ)) (hσ : IsAirySheetLaw P σ)
    (x y z r : ℝ) :
    σ.toMeasure.real {f | r < |(f (x,y) + (x-y)^2) -
        (f (x,z) + (x-z)^2)|} =
      P.toMeasure.real {L | r < |(L 0 (y-x) + (y-x)^2) -
        (L 0 (z-x) + (z-x)^2)|} := by
  obtain ⟨hstationary, π, hfst, hsnd, hcouple⟩ := hσ
  let A : Set LineEnsemble := {L | r < |(L 0 (y-x) + (y-x)^2) -
    (L 0 (z-x) + (z-x)^2)|}
  let B : Set C(ℝ × ℝ, ℝ) := {f | r < |(f (0,y-x) + (y-x)^2) -
    (f (0,z-x) + (z-x)^2)|}
  let D : Set C(ℝ × ℝ, ℝ) := {f | r < |(f (x,y) + (x-y)^2) -
    (f (x,z) + (x-z)^2)|}
  have hA : MeasurableSet A := by
    apply measurableSet_lt measurable_const
    exact (((((ContinuousMap.measurable_eval (y-x)).comp
      (measurable_pi_apply (X := fun _ : ℕ => C(ℝ, ℝ)) 0)).add measurable_const).sub
      (((ContinuousMap.measurable_eval (z-x)).comp
      (measurable_pi_apply (X := fun _ : ℕ => C(ℝ, ℝ)) 0)).add measurable_const)).abs)
  have hB : MeasurableSet B := by
    exact measurableSet_lt measurable_const
      ((((ContinuousMap.measurable_eval (0,y-x)).add measurable_const).sub
        ((ContinuousMap.measurable_eval (0,z-x)).add measurable_const)).abs)
  -- Both evaluations are identified on the same coupling event.
  have hcoupleSet : Prod.fst ⁻¹' A =ᵐ[π.toMeasure] Prod.snd ⁻¹' B := by
    filter_upwards [hcouple] with w hw
    simp only [Set.mem_preimage, A, B, mem_ofPred_eq, hw.1 (y-x), hw.1 (z-x)]
  have hrow : P.toMeasure.real A = σ.toMeasure.real B := by
    have hf := congrArg ProbabilityMeasure.toMeasure hfst
    have hs := congrArg ProbabilityMeasure.toMeasure hsnd
    simp only [ProbabilityMeasure.toMeasure_map] at hf hs
    simp only [measureReal_def, ← hf, ← hs,
      Measure.map_apply measurable_fst hA, Measure.map_apply measurable_snd hB]
    rw [measure_congr hcoupleSet]
  -- Shift both evaluations together, retaining their joint law.
  have hshift : σ.toMeasure.real D = σ.toMeasure.real B := by
    have hpre : airySheetDiagonalShift x ⁻¹' B = D := by
      ext f
      simp only [Set.mem_preimage, B, D, mem_ofPred_eq,
        airySheetDiagonalShift, ContinuousMap.coe_mk, zero_add]
      have hy : y - x + x = y := by ring
      have hz : z - x + x = z := by ring
      have hy2 : (y - x)^2 = (x-y)^2 := by ring
      have hz2 : (z - x)^2 = (x-z)^2 := by ring
      rw [hy, hz, hy2, hz2]
    simp only [measureReal_def]
    calc
      (σ.toMeasure D).toReal = ((σ.toMeasure.map (airySheetDiagonalShift x)) B).toReal := by
        rw [Measure.map_apply (measurable_airySheet_diagonalShift x) hB, hpre]
      _ = (σ.toMeasure B).toReal := by rw [hstationary x]
  exact hshift.trans hrow.symm

/-- DOV `L:airy-facts` and `D:airy-sheet`: reflection transfers a two-point
column increment to the common top-row law. -/
theorem airySheet_column_increment_event
    (P : ProbabilityMeasure LineEnsemble)
    (σ : ProbabilityMeasure C(ℝ × ℝ, ℝ)) (hσ : IsAirySheetLaw P σ)
    (hreflect : σ.toMeasure.map airySheetReflection = σ.toMeasure)
    (x z y r : ℝ) :
    σ.toMeasure.real {f | r < |(f (x,y) + (x-y)^2) -
        (f (z,y) + (z-y)^2)|} =
      P.toMeasure.real {L | r < |(L 0 (y-x) + (y-x)^2) -
        (L 0 (y-z) + (y-z)^2)|} := by
  let B : Set C(ℝ × ℝ, ℝ) := {f | r < |(f (-y,-x) + (-y - -x)^2) -
    (f (-y,-z) + (-y - -z)^2)|}
  let D : Set C(ℝ × ℝ, ℝ) := {f | r < |(f (x,y) + (x-y)^2) -
    (f (z,y) + (z-y)^2)|}
  have hB : MeasurableSet B := by
    exact measurableSet_lt measurable_const
      ((((ContinuousMap.measurable_eval (-y,-x)).add measurable_const).sub
        ((ContinuousMap.measurable_eval (-y,-z)).add measurable_const)).abs)
  have hpre : airySheetReflection ⁻¹' B = D := by
    ext f
    simp only [Set.mem_preimage, B, D, mem_ofPred_eq, airySheetReflection,
      ContinuousMap.coe_comp, Function.comp_apply, ContinuousMap.coe_mk, neg_neg]
    have hx : (-y - -x)^2 = (x-y)^2 := by ring
    have hz : (-y - -z)^2 = (z-y)^2 := by ring
    rw [hx, hz]
  have hshift : σ.toMeasure.real D = σ.toMeasure.real B := by
    simp only [measureReal_def]
    calc
      (σ.toMeasure D).toReal = ((σ.toMeasure.map airySheetReflection) B).toReal := by
        rw [Measure.map_apply continuous_airySheetReflection.measurable hB, hpre]
      _ = (σ.toMeasure B).toReal := by rw [hreflect]
  rw [hshift]
  have h := airySheet_row_increment_event P σ hσ (-y) (-x) (-z) r
  simpa only [B, neg_sub_neg, sub_neg_eq_add, neg_add_eq_sub] using h

-- Order the clocks before applying the positive-increment tail bound.
private theorem top_increment_tail
    (P : ProbabilityMeasure LineEnsemble) (c a : ℝ)
    (hGaussian : ∀ (t s m : ℝ), 0 < s → 0 < m →
      P.toMeasure.real {L | m * Real.sqrt s <
        |(L 0 t + t^2) - (L 0 (t+s) + (t+s)^2)|} ≤
        c * Real.exp (-a * m ^ 2))
    (hc : 0 < c) (t u m : ℝ) (hm : 0 < m) :
    P.toMeasure.real {L | m * Real.sqrt |t-u| <
      |(L 0 t + t^2) - (L 0 u + u^2)|} ≤ c * Real.exp (-a * m ^ 2) := by
  rcases lt_trichotomy t u with htu | rfl | hut
  · have h := hGaussian t (u-t) m (sub_pos.mpr htu) hm
    have he : t + (u-t) = u := by ring
    rw [he] at h
    rw [abs_of_neg (sub_neg.mpr htu)]
    have habs : -(t-u) = u-t := by ring
    rw [habs]
    exact h
  · simp only [sub_self, abs_zero, Real.sqrt_zero, mul_zero, lt_self_iff_false,
      ofPred_false, measureReal_empty]
    positivity
  · have h := hGaussian u (t-u) m (sub_pos.mpr hut) hm
    have he : u + (t-u) = t := by ring
    rw [he] at h
    rw [abs_of_pos (sub_pos.mpr hut)]
    simpa only [abs_sub_comm] using h

-- The two coordinate legs inherit the same top-line estimate.
private theorem row_tail
    (P : ProbabilityMeasure LineEnsemble) (σ : ProbabilityMeasure C(ℝ × ℝ, ℝ))
    (hσ : IsAirySheetLaw P σ) (c a : ℝ) (hc : 0 < c)
    (hGaussian : ∀ (t s m : ℝ), 0 < s → 0 < m →
      P.toMeasure.real {L | m * Real.sqrt s <
        |(L 0 t + t^2) - (L 0 (t+s) + (t+s)^2)|} ≤ c * Real.exp (-a * m ^ 2))
    (x y z m : ℝ) (hm : 0 < m) :
    σ.toMeasure.real {f | m * Real.sqrt |y-z| <
      |(f (x,y)+(x-y)^2) - (f (x,z)+(x-z)^2)|} ≤ c * Real.exp (-a * m ^ 2) := by
  -- Transfer both evaluations together through the common coupling.
  rw [airySheet_row_increment_event P σ hσ]
  have h := top_increment_tail P c a hGaussian hc (y-x) (z-x) m hm
  have he : y-x-(z-x) = y-z := by ring
  rw [he] at h
  exact h

private theorem column_tail
    (P : ProbabilityMeasure LineEnsemble) (σ : ProbabilityMeasure C(ℝ × ℝ, ℝ))
    (hσ : IsAirySheetLaw P σ)
    (hreflect : σ.toMeasure.map airySheetReflection = σ.toMeasure)
    (c a : ℝ) (hc : 0 < c)
    (hGaussian : ∀ (t s m : ℝ), 0 < s → 0 < m →
      P.toMeasure.real {L | m * Real.sqrt s <
        |(L 0 t + t^2) - (L 0 (t+s) + (t+s)^2)|} ≤ c * Real.exp (-a * m ^ 2))
    (x z y m : ℝ) (hm : 0 < m) :
    σ.toMeasure.real {f | m * Real.sqrt |x-z| <
      |(f (x,y)+(x-y)^2) - (f (z,y)+(z-y)^2)|} ≤ c * Real.exp (-a * m ^ 2) := by
  -- Reflection transfers both column evaluations together to the row.
  rw [airySheet_column_increment_event P σ hσ hreflect]
  have h := top_increment_tail P c a hGaussian hc (y-x) (y-z) m hm
  have he : y-x-(y-z) = -(x-z) := by ring
  rw [he, abs_neg] at h
  exact h

-- Split a spatial increment at the intermediate point (x₁,y₂).
private theorem unit_spatial_tail
    (P : ProbabilityMeasure LineEnsemble) (σ : ProbabilityMeasure C(ℝ × ℝ, ℝ))
    (hσ : IsAirySheetLaw P σ)
    (hreflect : σ.toMeasure.map airySheetReflection = σ.toMeasure)
    (c a : ℝ) (hc : 0 < c)
    (hGaussian : ∀ (t s m : ℝ), 0 < s → 0 < m →
      P.toMeasure.real {L | m * Real.sqrt s <
        |(L 0 t + t^2) - (L 0 (t+s) + (t+s)^2)|} ≤ c * Real.exp (-a * m ^ 2))
    (x₁ y₁ x₂ y₂ m : ℝ) (hm : 0 < m) :
    σ.toMeasure.real {f | m * Real.sqrt (max |x₁-x₂| |y₁-y₂|) <
      |(f (x₁,y₁)+(x₁-y₁)^2) - (f (x₂,y₂)+(x₂-y₂)^2)|} ≤
      2*c * Real.exp (-(a/4)*m^2) := by
  let χ := max |x₁-x₂| |y₁-y₂|
  let A : Set C(ℝ × ℝ, ℝ) := {f | (m/2)*Real.sqrt |y₁-y₂| <
    |(f (x₁,y₁)+(x₁-y₁)^2) - (f (x₁,y₂)+(x₁-y₂)^2)|}
  let B : Set C(ℝ × ℝ, ℝ) := {f | (m/2)*Real.sqrt |x₁-x₂| <
    |(f (x₁,y₂)+(x₁-y₂)^2) - (f (x₂,y₂)+(x₂-y₂)^2)|}
  have hm2 : 0 < m/2 := by positivity
  have hy : Real.sqrt |y₁-y₂| ≤ Real.sqrt χ := Real.sqrt_le_sqrt (le_max_right _ _)
  have hx : Real.sqrt |x₁-x₂| ≤ Real.sqrt χ := Real.sqrt_le_sqrt (le_max_left _ _)
  -- The triangle inequality puts every bad increment in one leg event.
  have hcover : {f : C(ℝ × ℝ, ℝ) | m * Real.sqrt χ <
      |(f (x₁,y₁)+(x₁-y₁)^2) - (f (x₂,y₂)+(x₂-y₂)^2)|} ⊆ A ∪ B := by
    intro f hf
    by_contra hn
    have hna : f ∉ A := fun h => hn (Or.inl h)
    have hnb : f ∉ B := fun h => hn (Or.inr h)
    have ha : |(f (x₁,y₁)+(x₁-y₁)^2) - (f (x₁,y₂)+(x₁-y₂)^2)| ≤
        (m/2)*Real.sqrt |y₁-y₂| := le_of_not_gt (by simpa [A] using hna)
    have hb : |(f (x₁,y₂)+(x₁-y₂)^2) - (f (x₂,y₂)+(x₂-y₂)^2)| ≤
        (m/2)*Real.sqrt |x₁-x₂| := le_of_not_gt (by simpa [B] using hnb)
    have ht := abs_add_le ((f (x₁,y₁)+(x₁-y₁)^2) - (f (x₁,y₂)+(x₁-y₂)^2))
      ((f (x₁,y₂)+(x₁-y₂)^2) - (f (x₂,y₂)+(x₂-y₂)^2))
    have hys := mul_le_mul_of_nonneg_left hy hm2.le
    have hxs := mul_le_mul_of_nonneg_left hx hm2.le
    simp only [mem_ofPred_eq] at hf
    have he : (f (x₁,y₁)+(x₁-y₁)^2) - (f (x₁,y₂)+(x₁-y₂)^2) +
        ((f (x₁,y₂)+(x₁-y₂)^2) - (f (x₂,y₂)+(x₂-y₂)^2)) =
        (f (x₁,y₁)+(x₁-y₁)^2) - (f (x₂,y₂)+(x₂-y₂)^2) := by ring
    rw [he] at ht
    linarith
  have ha := row_tail P σ hσ c a hc hGaussian x₁ y₁ y₂ (m/2) hm2
  have hb := column_tail P σ hσ hreflect c a hc hGaussian x₁ x₂ y₂ (m/2) hm2
  calc
    _ ≤ σ.toMeasure.real (A ∪ B) := measureReal_mono hcover (measure_ne_top _ _)
    _ ≤ σ.toMeasure.real A + σ.toMeasure.real B := measureReal_union_le _ _
    _ ≤ c * Real.exp (-a*(m/2)^2) + c * Real.exp (-a*(m/2)^2) := add_le_add ha hb
    _ = _ := by
      have he : -a*(m/2)^2 = -(a/4)*m^2 := by ring
      rw [he]
      ring

-- Scaling the parabola gives the centered unit sheet at rescaled coordinates.
private theorem centered_scale (d : ℝ) (hd : 0 < d) (f : C(ℝ × ℝ, ℝ)) (x y : ℝ) :
    continuumLandscapeScaleSheet d hd f (x,y) + (x-y)^2/d =
      d^((1:ℝ)/3) * (f (x*d^(-(2:ℝ)/3),y*d^(-(2:ℝ)/3)) +
        (x*d^(-(2:ℝ)/3)-y*d^(-(2:ℝ)/3))^2) := by
  have hp : d^((1:ℝ)/3) * (d^(-(2:ℝ)/3))^2 = d⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hd.le, ← Real.rpow_add hd]
    norm_num
    exact Real.rpow_neg_one d
  change d^((1:ℝ)/3) * f (x*d^(-(2:ℝ)/3),y*d^(-(2:ℝ)/3)) + (x-y)^2/d = _
  have hpar : (x-y)^2/d = d^((1:ℝ)/3) *
      (x*d^(-(2:ℝ)/3)-y*d^(-(2:ℝ)/3))^2 := by
    calc
      _ = (x-y)^2 * d⁻¹ := div_eq_mul_inv _ _
      _ = _ := by rw [← hp]; ring
  rw [hpar]
  ring

private theorem scale_sqrt_cancel (d : ℝ) (hd : 0 < d) :
    d^((1:ℝ)/3) * Real.sqrt (d^(-(2:ℝ)/3)) = 1 := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hd.le, ← Real.rpow_add hd]
  norm_num

/-- DOV `L:mod-sk`, spatial part: the top-line Gaussian increment estimate and
whole-field reflection imply a uniform bound for every positive slab duration.
The top-line input is DOV `L:airy-tails`. -/
theorem airySheet_scaled_spatial_increment_tail
    (P : ProbabilityMeasure LineEnsemble) (σ : ProbabilityMeasure C(ℝ × ℝ, ℝ))
    (hσ : IsAirySheetLaw P σ)
    (hreflect : σ.toMeasure.map airySheetReflection = σ.toMeasure)
    (hGaussian : ∃ c a : ℝ, 0 < c ∧ 0 < a ∧ ∀ (t s m : ℝ), 0 < s → 0 < m →
      P.toMeasure.real {L | m * Real.sqrt s <
        |(L 0 t + t^2) - (L 0 (t+s) + (t+s)^2)|} ≤ c * Real.exp (-a * m ^ 2)) :
    ∃ C D : ℝ, 0 < C ∧ 0 < D ∧ ∀ (d : ℝ) (hd : 0 < d) (x₁ y₁ x₂ y₂ m : ℝ),
      0 < m → (σ.toMeasure.map (continuumLandscapeScaleSheet d hd)).real
        {f | m * Real.sqrt (max |x₁-x₂| |y₁-y₂|) <
          |(f (x₁,y₁)+(x₁-y₁)^2/d) - (f (x₂,y₂)+(x₂-y₂)^2/d)|} ≤
        C * Real.exp (-D*m^2) := by
  obtain ⟨c,a,hc,ha,hG⟩ := hGaussian
  refine ⟨2*c, a/4, by positivity, by positivity, ?_⟩
  intro d hd x₁ y₁ x₂ y₂ m hm
  let q := d^(-(2:ℝ)/3)
  let p := d^((1:ℝ)/3)
  have hp : 0 < p := Real.rpow_pos_of_pos hd _
  have hq : 0 < q := Real.rpow_pos_of_pos hd _
  have hscale : p * Real.sqrt q = 1 := scale_sqrt_cancel d hd
  have hχ : max |x₁*q-x₂*q| |y₁*q-y₂*q| = max |x₁-x₂| |y₁-y₂| * q := by
    rw [← sub_mul, ← sub_mul, abs_mul, abs_mul, abs_of_pos hq, max_mul_of_nonneg _ _ hq.le]
  have hthreshold : p * (m * Real.sqrt (max |x₁*q-x₂*q| |y₁*q-y₂*q|)) =
      m * Real.sqrt (max |x₁-x₂| |y₁-y₂|) := by
    rw [hχ, Real.sqrt_mul (le_max_of_le_left (abs_nonneg _))]
    calc
      _ = (p * Real.sqrt q) * (m * Real.sqrt (max |x₁-x₂| |y₁-y₂|)) := by ring
      _ = _ := by rw [hscale, one_mul]
  have hmeas : Measurable (continuumLandscapeScaleSheet d hd) := by
    apply ContinuousMap.measurable_iff_eval.mpr
    intro z
    change Measurable (fun f : C(ℝ × ℝ, ℝ) => p * f (z.1*q,z.2*q))
    exact measurable_const.mul (ContinuousMap.measurable_eval _)
  let E : Set C(ℝ × ℝ, ℝ) := {f | m * Real.sqrt (max |x₁-x₂| |y₁-y₂|) <
    |(f (x₁,y₁)+(x₁-y₁)^2/d) - (f (x₂,y₂)+(x₂-y₂)^2/d)|}
  have hE : MeasurableSet E := by
    exact measurableSet_lt measurable_const
      ((((ContinuousMap.measurable_eval (x₁,y₁)).add measurable_const).sub
        ((ContinuousMap.measurable_eval (x₂,y₂)).add measurable_const)).abs)
  -- Pull back the whole two-point event through the scaling map.
  have hpre : continuumLandscapeScaleSheet d hd ⁻¹' E =
      {f | m * Real.sqrt (max |x₁*q-x₂*q| |y₁*q-y₂*q|) <
        |(f (x₁*q,y₁*q)+(x₁*q-y₁*q)^2) - (f (x₂*q,y₂*q)+(x₂*q-y₂*q)^2)|} := by
    ext f
    simp only [mem_preimage, E, mem_ofPred_eq]
    rw [centered_scale, centered_scale]
    change _ < |p * _ - p * _| ↔ _
    rw [← mul_sub, abs_mul, abs_of_pos hp, ← hthreshold, mul_lt_mul_iff_right₀ hp]
  rw [show (σ.toMeasure.map (continuumLandscapeScaleSheet d hd)).real E =
      σ.toMeasure.real (continuumLandscapeScaleSheet d hd ⁻¹' E) by
        simp only [measureReal_def, Measure.map_apply hmeas hE]]
  rw [hpre]
  exact unit_spatial_tail P σ hσ hreflect c a hc hG (x₁*q) (y₁*q) (x₂*q) (y₂*q) m hm

/-- DOV `L:mod-sk`, spatial part: every dyadic slab has the same strict
centered spatial increment tail, with the witnesses inherited from the sheet
law. -/
theorem dyadic_airySheet_spatial_increment_tail
    (P : ProbabilityMeasure LineEnsemble) (σ : ProbabilityMeasure C(ℝ × ℝ, ℝ))
    (hσ : IsAirySheetLaw P σ)
    (hreflect : σ.toMeasure.map airySheetReflection = σ.toMeasure)
    (hGaussian : ∃ c a : ℝ, 0 < c ∧ 0 < a ∧ ∀ (t s m : ℝ), 0 < s → 0 < m →
      P.toMeasure.real {L | m * Real.sqrt s <
        |(L 0 t + t^2) - (L 0 (t+s) + (t+s)^2)|} ≤ c * Real.exp (-a * m ^ 2))
    (Pdy : ProbabilityMeasure DyadicLandscape)
    (hP : IsDyadicLandscapeLaw σ Pdy) :
    ∃ C D : ℝ, 0 < C ∧ 0 < D ∧ ∀ (I : DyadicInterval)
      (x₁ y₁ x₂ y₂ m : ℝ), 0 < m →
      Pdy.toMeasure.real {f | m * Real.sqrt (max |x₁-x₂| |y₁-y₂|) <
        |(f I (x₁,y₁)+(x₁-y₁)^2/(I.val.2.val-I.val.1.val)) -
          (f I (x₂,y₂)+(x₂-y₂)^2/(I.val.2.val-I.val.1.val))|} ≤
        C * Real.exp (-D*m^2) := by
  obtain ⟨C, D, hC, hD, htail⟩ := airySheet_scaled_spatial_increment_tail
    P σ hσ hreflect hGaussian
  refine ⟨C, D, hC, hD, ?_⟩
  intro I x₁ y₁ x₂ y₂ m hm
  let d := I.val.2.val-I.val.1.val
  have hd : 0 < d := sub_pos.mpr I.property
  let A : Set C(ℝ × ℝ, ℝ) := {q | m * Real.sqrt (max |x₁-x₂| |y₁-y₂|) <
    |(q (x₁,y₁)+(x₁-y₁)^2/d) - (q (x₂,y₂)+(x₂-y₂)^2/d)|}
  have hA : MeasurableSet A := measurableSet_lt measurable_const
    ((((ContinuousMap.measurable_eval (x₁,y₁)).add measurable_const).sub
      ((ContinuousMap.measurable_eval (x₂,y₂)).add measurable_const)).abs)
  change Pdy.toMeasure.real ((fun f : DyadicLandscape => f I) ⁻¹' A) ≤ _
  rw [← map_measureReal_apply (measurable_pi_apply I) hA, hP.1 I]
  change (σ.toMeasure.map (continuumLandscapeScaleSheet d hd)).real A ≤ _
  exact htail d hd x₁ y₁ x₂ y₂ m hm

end PathLaws.DL
end
