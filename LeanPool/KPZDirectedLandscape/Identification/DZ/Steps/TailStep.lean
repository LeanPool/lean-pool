/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.Identification.DZ.Assembly.Steps

import LeanPool.KPZDirectedLandscape.Identification.DZ.Steps.TailStepHorizon
import LeanPool.KPZDirectedLandscape.Identification.DZ.Steps.TailStepProb

/-!
# DZ Lemma 3.10: tails of the interpolation increments

`interpTailStepStatement_holds`: for every pre-landscape law `μ`, slopes `a` and endpoints `y`
there are `C` and `c > 0` such that under every coupling of `R ~ horizonLaw a`,
`L ~ dovFieldLaw P`, `M ~ μ` and for all `0 ≤ s < t ≤ 1`,
`P[|M_s^i - M_t^i| > m (1 - log(t - s))² (t - s)^{1/3}] ≤ C e^{-c m}`.

With `Λ = m` and `ρ = m^{2/3}`, the event is contained, for `m` large, in the union of three bad
events, one for each of `R`, `L`, `M` (`tailStep_interp_compare`, `tailStep_eventually_scale`).
Only the marginals of the coupling enter, through the union bound.
-/

public section

open MeasureTheory Set Filter

namespace KPZIdentification.DZ

open KPZDirectedLandscape KPZIdentification.Transport KPZIdentification.Existence
  PathLaws.DL.Draft

/-- **DZ Lemma 3.10.** -/
theorem interpTailStepStatement_holds : InterpTailStepStatement := by
  intro P hP hM μ hμ k a ha y
  obtain ⟨α, C₁, c₁, hα, hc₁, hR⟩ := tailStep_horizon_tail ha
  obtain ⟨c, δ, hc, hδ, hgood⟩ := tailStep_good_tails hP hM hμ
  obtain ⟨m₀, hm₀⟩ := eventually_atTop.mp
    (eventually_all.mpr fun i => tailStep_eventually_scale hα (y i))
  set c' := min c₁ δ
  have hc' : 0 < c' := lt_min hc₁ hδ
  refine ⟨|C₁| + 2 * c + Real.exp (c' * m₀), c', hc', ?_⟩
  intro γ hγ hγR hγL hγM s t hs hst ht i m hm
  set Bad := {ω | m * (1 - Real.log (t - s)) ^ 2 * (t - s) ^ ((1 : ℝ) / 3) <
    |interpVec y s ω i - interpVec y t ω i|}
  have hexp := Real.exp_pos (-(c' * m))
  rcases lt_or_ge m m₀ with hlt | hge
  · have h1 : γ.real Bad ≤ 1 := measureReal_le_one
    have h2 : 1 ≤ Real.exp (c' * m₀) * Real.exp (-(c' * m)) := by
      rw [← Real.exp_add]
      exact Real.one_le_exp (by nlinarith)
    have h3 : 0 ≤ (|C₁| + 2 * c) * Real.exp (-(c' * m)) := by positivity
    linarith
  · set ρ := m ^ ((2 : ℝ) / 3)
    have hρ : 0 < ρ := Real.rpow_pos_of_pos hm _
    have hρm : ρ ^ ((3 : ℝ) / 2) = m := by
      simp only [ρ]
      rw [← Real.rpow_mul hm.le]
      norm_num
    set b := tailStepRadius α m ρ (y i)
    obtain ⟨hL, hMg⟩ := hgood ρ hρ
    have hMst := hMg s t hs hst ht (y i) b
    rw [hρm] at hL hMst
    have hsub : Bad ⊆ Prod.fst ⁻¹' tailStepHorizonBad α m ∪
        ((fun ω => ω.2.1) ⁻¹' {L | ¬ TailStepLGood ρ L} ∪
          (fun ω => ω.2.2) ⁻¹' {M | ¬ TailStepMGood ρ s t (y i) b M}) := by
      intro ω hω
      by_contra hout
      simp only [mem_union, mem_preimage, mem_ofPred_eq, not_or, not_not] at hout
      obtain ⟨hR', hL', hM'⟩ := hout
      simp only [tailStepHorizonBad, mem_ofPred_eq, not_exists, not_or, not_not, not_lt] at hR'
      have hdata : TailStepData α m ρ (y i) (ω.1 i) ω.2.1 :=
        ⟨hα, hm.le, hρ, (hR' i).1, (hR' i).2, hL'⟩
      have h1 := tailStep_interp_compare hdata hs hst ht hM'
      have h2 := hm₀ m hge i (t - s) (sub_pos.mpr hst) (by linarith)
      exact absurd (h1.trans h2) (not_le.mpr hω)
    have tr {Ω : Type} [MeasurableSpace Ω] {f : (Fin k → C(ℝ, ℝ)) × Field × Field → Ω}
        (hf : Measurable f) {ν : Measure Ω} (hν : γ.map f = ν) (S : Set Ω) : γ (f ⁻¹' S) ≤ ν S :=
      hν ▸ Measure.le_map_apply hf.aemeasurable S
    have e₁ : C₁ * Real.exp (-(c₁ * m)) ≤ |C₁| * Real.exp (-(c' * m)) :=
      mul_le_mul (le_abs_self _) (Real.exp_le_exp.mpr
        (neg_le_neg (mul_le_mul_of_nonneg_right (min_le_left _ _) hm.le)))
        (Real.exp_pos _).le (abs_nonneg _)
    have e₂ : c * Real.exp (-δ * m) ≤ c * Real.exp (-(c' * m)) := by
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hc.le
      rw [neg_mul]
      exact neg_le_neg (mul_le_mul_of_nonneg_right (min_le_right _ _) hm.le)
    have hbound : γ Bad ≤ ENNReal.ofReal ((|C₁| + 2 * c) * Real.exp (-(c' * m))) := by
      calc γ Bad ≤ γ (Prod.fst ⁻¹' tailStepHorizonBad α m) +
            (γ ((fun ω => ω.2.1) ⁻¹' {L | ¬ TailStepLGood ρ L}) +
              γ ((fun ω => ω.2.2) ⁻¹' {M | ¬ TailStepMGood ρ s t (y i) b M})) :=
            (measure_mono hsub).trans ((measure_union_le _ _).trans
              (add_le_add le_rfl (measure_union_le _ _)))
        _ ≤ ENNReal.ofReal (|C₁| * Real.exp (-(c' * m))) +
            (ENNReal.ofReal (c * Real.exp (-(c' * m))) +
              ENNReal.ofReal (c * Real.exp (-(c' * m)))) := by
            refine add_le_add ?_ (add_le_add ?_ ?_)
            · exact (tr measurable_fst hγR _).trans ((hR m hm).trans (ENNReal.ofReal_le_ofReal e₁))
            · exact (tr (f := fun ω => ω.2.1) (measurable_fst.comp measurable_snd) hγL _).trans
                (hL.trans (ENNReal.ofReal_le_ofReal e₂))
            · exact (tr (f := fun ω => ω.2.2) (measurable_snd.comp measurable_snd) hγM _).trans
                (hMst.trans (ENNReal.ofReal_le_ofReal e₂))
        _ = _ := by
            rw [← ENNReal.ofReal_add (by positivity) (by positivity),
              ← ENNReal.ofReal_add (by positivity) (by positivity)]
            congr 1
            ring
    have h4 : γ.real Bad ≤ (|C₁| + 2 * c) * Real.exp (-(c' * m)) :=
      ENNReal.toReal_le_of_le_ofReal (by positivity) hbound
    have h5 : 0 ≤ Real.exp (c' * m₀) * Real.exp (-(c' * m)) := by positivity
    linarith

end KPZIdentification.DZ

end
