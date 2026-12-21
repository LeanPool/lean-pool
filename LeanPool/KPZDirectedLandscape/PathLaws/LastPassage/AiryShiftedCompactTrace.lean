/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.AiryContourTraceDivergence
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.AiryFredholmTimeSeparation

/-! # Airy shifted compact trace -/

@[expose] public section
namespace PathLaws
open Filter MeasureTheory Set
noncomputable section
/-- The shifted equal-time Airy diagonal has arbitrarily large compact trace,
as used in the fixed-rank tightness step of Corwin–Hammond (2014),
Proposition 3.12. -/
theorem exists_lt_airy_shifted_compact_trace (y M : ℝ) :
    ∃ R : ℝ, 0 ≤ R ∧
      IntegrableOn (fun u : ℝ =>
        physicalAirySpectralKernel 0 (u + y^2) (u + y^2)) (Ioc (-R) 0) ∧
      M < ∫ u in Ioc (-R) 0, physicalAirySpectralKernel 0 (u + y^2) (u + y^2) := by
  -- Identify the diagonal with the integral of the square profile.
  let K : ℝ → ℝ := fun x => physicalAirySpectralKernel 0 x x
  have hK (x : ℝ) : K x = ∫ z in Ici (0 : ℝ), physicalAiryProfile (x+z)^2 := by
    simp only [K, physicalAirySpectralKernel, lt_self_iff_false, ↓reduceIte, zero_mul,
      Real.exp_zero, one_mul, ← pow_two, integral_Ici_eq_integral_Ioi]
  have hinner (x : ℝ) : IntegrableOn (fun z => physicalAiryProfile (x+z)^2) (Ici 0) := by
    apply (integrableOn_Ici_iff_integrableOn_Ioi (by finiteness)).2
    simpa only [lt_self_iff_false, ↓reduceIte, zero_mul, Real.exp_zero, one_mul, ← pow_two] using
      (physicalAirySpectralKernel_integrability 0 x x).2
  have hnonneg (x : ℝ) : 0 ≤ K x := by
    rw [hK]; exact integral_nonneg fun z => sq_nonneg _
  -- The shared spectral envelope makes every lower half-line trace integrable.
  obtain ⟨B, _, hbound⟩ := physicalAirySpectralKernel_shared_bound (c := 1) (δ := 3) (by norm_num)
    (by norm_num)
  have hint (a : ℝ) : IntegrableOn K (Ici a) := by
    apply (integrableOn_Ici_iff_integrableOn_Ioi (by finiteness)).2
    have he : IntegrableOn (fun x : ℝ => B * Real.exp (-2*x)) (Ioi a) :=
      (integrableOn_exp_mul_Ioi (by norm_num : (-2 : ℝ) < 0) a).const_mul B
    apply he.mono' ((measurable_physicalAiry_entry measurable_const measurable_id
      measurable_id).aestronglyMeasurable)
    filter_upwards with x
    rw [Real.norm_eq_abs]
    have h := hbound 0 x x (Or.inl le_rfl)
    convert h using 1
    · rfl
    · rw [mul_assoc, ← Real.exp_add]; congr 2; ring
  -- Convert the nonnegative contour trace to the real diagonal integral.
  have hlin (a : ℝ) : (∫⁻ x in Ici a, ∫⁻ z in Ici (0 : ℝ), ENNReal.ofReal (physicalAiryProfile
    (x+z)^2)) = ENNReal.ofReal (∫ x in Ici a, K x) := by
    rw [ofReal_integral_eq_lintegral_ofReal (hint a) (ae_of_all _ hnonneg)]
    apply lintegral_congr
    intro x
    rw [hK, ofReal_integral_eq_lintegral_ofReal (hinner x) (ae_of_all _ fun z => sq_nonneg _)]
  have hdiv : Tendsto (fun a : ℝ => ∫ x in Ici a, K x) atBot atTop := by
    apply ENNReal.tendsto_ofReal_nhds_top.mp
    simpa only [← hlin, physicalAiryProfile] using airyContour_trace_tendsto_top.2
  -- Pick a lower endpoint whose trace exceeds the finite upper tail by M.
  obtain ⟨a, ha_large, ha⟩ :
      ∃ a : ℝ,
        (M + (∫ x in Ici (y ^ 2), K x) < ∫ x in Ici a, K x) ∧
          a ≤ y ^ 2 := by
    have h₁ : ∀ᶠ a : ℝ in atBot,
        M + (∫ x in Ici (y ^ 2), K x) < ∫ x in Ici a, K x :=
      hdiv.eventually (eventually_gt_atTop _)
    have h₂ : ∀ᶠ a : ℝ in atBot, a ≤ y ^ 2 :=
      eventually_le_atBot (y ^ 2)
    exact (h₁.and h₂).exists

  have hInta : IntegrableOn K (Ici a) := by
    exact hint a

  have hIntInterval : IntegrableOn K (Ioc a (y ^ 2)) := by
    apply hInta.mono_set
    intro x hx
    exact le_of_lt hx.1

  have hIntTail : IntegrableOn K (Ioi (y ^ 2)) := by
    apply hInta.mono_set
    intro x hx
    exact ha.trans (le_of_lt hx)

  have hdisj : Disjoint (Ioc a (y ^ 2)) (Ioi (y ^ 2)) := by
    rw [disjoint_left]
    intro x hx hxi
    exact (not_lt_of_ge hx.2) hxi

  have hset : Ioi a = Ioc a (y ^ 2) ∪ Ioi (y ^ 2) := by
    ext x
    simp only [mem_Ioi, mem_union, mem_Ioc]
    constructor
    · intro hax
      by_cases hx : x ≤ y ^ 2
      · exact Or.inl ⟨hax, hx⟩
      · exact Or.inr (lt_of_not_ge hx)
    · intro hx
      rcases hx with hx | hx
      · exact hx.1
      · exact lt_of_le_of_lt ha hx

  -- Split off the upper tail, keeping the upper endpoint in the compact interval.
  have hsplit :
      (∫ x in Ici a, K x) =
        (∫ x in Ioc a (y ^ 2), K x) + ∫ x in Ici (y ^ 2), K x := by
    calc
      (∫ x in Ici a, K x) = ∫ x in Ioi a, K x := by
        rw [integral_Ici_eq_integral_Ioi]
      _ = (∫ x in Ioc a (y ^ 2), K x) + ∫ x in Ioi (y ^ 2), K x := by
        rw [hset,
          setIntegral_union hdisj measurableSet_Ioi hIntInterval hIntTail]
      _ = (∫ x in Ioc a (y ^ 2), K x) + ∫ x in Ici (y ^ 2), K x := by
        rw [integral_Ici_eq_integral_Ioi]

  have hlarge : M < ∫ x in Ioc a (y ^ 2), K x := by
    have h := ha_large
    rw [hsplit] at h
    linarith

  -- Translate the interval by y squared and retain its integrability certificate.
  have hIntervalIntegrable : IntervalIntegrable K volume a (y ^ 2) := by
    refine ⟨hIntInterval, ?_⟩
    rw [Ioc_eq_empty (not_lt_of_ge ha)]
    simp

  have hShiftInt :
      IntegrableOn (fun u : ℝ => K (u + y ^ 2)) (Ioc (a - y ^ 2) 0) := by
    have h := (hIntervalIntegrable.comp_add_right (y ^ 2)).1
    simpa using h

  have hShiftIntegral :
      (∫ u in Ioc (a - y ^ 2) 0, K (u + y ^ 2)) =
        ∫ x in Ioc a (y ^ 2), K x := by
    have hleft : a - y ^ 2 ≤ 0 := by linarith
    rw [← intervalIntegral.integral_of_le hleft,
      intervalIntegral.integral_comp_add_right, sub_add_cancel, zero_add,
      intervalIntegral.integral_of_le ha]

  refine ⟨y ^ 2 - a, sub_nonneg.mpr ha, ?_, ?_⟩
  · simpa only [K, neg_sub] using hShiftInt
  · calc
      M < ∫ x in Ioc a (y ^ 2), K x := hlarge
      _ = ∫ u in Ioc (a - y ^ 2) 0, K (u + y ^ 2) := hShiftIntegral.symm
      _ = ∫ u in Ioc (-(y ^ 2 - a)) 0,
          physicalAirySpectralKernel 0 (u + y ^ 2) (u + y ^ 2) := by
        simp only [K, neg_sub]

end
end PathLaws
