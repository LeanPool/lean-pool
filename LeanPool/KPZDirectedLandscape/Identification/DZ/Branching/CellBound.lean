/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.Identification.DZ.Branching.Cells
public import LeanPool.KPZDirectedLandscape.Identification.DZ.Branching.DriftMix
public import LeanPool.KPZDirectedLandscape.Identification.DZ.Branching.PairLaw

import LeanPool.KPZDirectedLandscape.Identification.DZ.Branching.LemmaFourFour
import LeanPool.KPZDirectedLandscape.Identification.DZ.Branching.LemmaFourTwo
import LeanPool.KPZDirectedLandscape.Identification.DZ.Steps.TailStepHorizon

/-!
# The probability of one cell

`branchCell_prob_le` combines Dauvergne–Zhang Lemmas 4.2 and 4.4 in one grid cell: for the two-type
horizon `(H₁, H₂)` independent of the columns `(f₁, f₂)`,
`P[A₁ ∩ A₂ ∩ D₁₂ meets the window] ≤ K C₀ (6e)^{4+δ} D⁴ + (errors)`, the errors being the
oscillation tail `exp(-e²/(9ℓ))` of the window of length `ℓ`, the drift tail `τ ≥ ρ{|σ| > D}` and
`(6e)^100`.
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace KPZIdentification.DZ.Branching

open KPZDirectedLandscape.Brownian

/-- The domination hypothesis for the centred column increments on `[-1, 1]`. -/
@[expose] def WindowDominated {β : Type} [MeasurableSpace β] (μ : Measure β) (m : β → C(ℝ, ℝ))
    (K : ℝ) (ρ : Measure ℝ) : Prop :=
  ∀ S : Set C(Icc (-1 : ℝ) 1, ℝ), MeasurableSet S →
    μ ((fun k => (m k).restrict (Icc (-1 : ℝ) 1)) ⁻¹' S) ≤
      ENNReal.ofReal K * branchMix ρ (ContinuousMap.restrict (Icc (-1 : ℝ) 1) ⁻¹' S)

theorem measurableSet_smallOsc (ℓ e : ℝ) : MeasurableSet (smallOsc ℓ e) := by
  have h : IsClosed (smallOsc ℓ e) := by
    simp only [smallOsc, ofPred_forall]
    exact isClosed_iInter fun x => isClosed_iInter fun _ =>
      isClosed_le (continuous_eval_const x).abs continuous_const
  exact h.measurableSet

/-- Brownian oscillation on a window of length `ℓ` at height `e`. -/
private theorem brownian_osc_le {σ D ℓ e : ℝ} (he : 0 < e) (hℓ : 0 < ℓ) (hDℓ : D * ℓ ≤ e / 3)
    (hσ : |σ| ≤ D) : (brownianLaw 2 σ : Measure C(ℝ, ℝ)) (smallOsc ℓ e)ᶜ ≤
      ENNReal.ofReal (4 * Real.exp (-(e ^ 2 / (9 * ℓ)))) := by
  have h := tailStep_brownian_tail σ (div_pos he (by positivity) : 0 < e / (3 * ℓ))
    (by positivity : 0 < e / 3)
  rw [show e / (3 * ℓ) * (e / 3) = e ^ 2 / (9 * ℓ) by field_simp; ring] at h
  refine le_trans (measure_mono_ae ?_) h
  filter_upwards [ae_brownianLaw_zero σ] with f hf hbad
  change ¬ ∀ x ∈ Icc (-ℓ) 0, |f x| ≤ e at hbad
  push Not at hbad
  obtain ⟨x, hx, hlt⟩ := hbad
  have hxℓ : |x| ≤ ℓ := abs_le.2 ⟨hx.1, hx.2.trans hℓ.le⟩
  refine ⟨x, ?_⟩
  have h1 : e / (3 * ℓ) * |x| ≤ e / 3 := by
    calc e / (3 * ℓ) * |x| ≤ e / (3 * ℓ) * ℓ := by gcongr
      _ = e / 3 := by field_simp
  have h2 : |σ * x| ≤ e / 3 := by
    rw [abs_mul]
    exact (mul_le_mul hσ hxℓ (abs_nonneg _) ((abs_nonneg _).trans hσ)).trans hDℓ
  have h3 := abs_sub_abs_le_abs_sub (f x) (σ * x)
  rw [hf, sub_zero]
  linarith

/-- Column oscillation, from the mixture domination. -/
private theorem column_osc_le {β : Type} [MeasurableSpace β] {μ : Measure β}
    [IsProbabilityMeasure μ] {m : β → C(ℝ, ℝ)} {K D ℓ e τ : ℝ} {ρ : Measure ℝ}
    [IsProbabilityMeasure ρ] (hK : 0 ≤ K) (hdom : WindowDominated μ m K ρ) (he : 0 < e)
    (hℓ : 0 < ℓ) (hℓ1 : ℓ ≤ 1) (hDℓ : D * ℓ ≤ e / 3) (hτ : ρ.real {σ | D < |σ|} ≤ τ) :
    μ.real {k | m k ∉ smallOsc ℓ e} ≤ K * (4 * Real.exp (-(e ^ 2 / (9 * ℓ))) + τ) := by
  let S : Set C(Icc (-1 : ℝ) 1, ℝ) := {w | ∀ x : Icc (-1 : ℝ) 1, x.1 ∈ Icc (-ℓ) 0 → |w x| ≤ e}
  have hS : MeasurableSet S := by
    have h : IsClosed S := by
      simp only [S, ofPred_forall]
      exact isClosed_iInter fun x => isClosed_iInter fun _ =>
        isClosed_le (continuous_eval_const x).abs continuous_const
    exact h.measurableSet
  have hiff (f : C(ℝ, ℝ)) : f.restrict (Icc (-1 : ℝ) 1) ∈ S ↔ f ∈ smallOsc ℓ e :=
    ⟨fun h x hx => h ⟨x, by linarith [hx.1], by linarith [hx.2]⟩ hx, fun h x hx => h x hx⟩
  have e1 : {k | m k ∉ smallOsc ℓ e} = (fun k => (m k).restrict (Icc (-1 : ℝ) 1)) ⁻¹' Sᶜ := by
    ext k
    exact not_congr (hiff (m k)).symm
  have e2 : (ContinuousMap.restrict (Icc (-1 : ℝ) 1) ⁻¹' Sᶜ : Set C(ℝ, ℝ)) = (smallOsc ℓ e)ᶜ := by
    ext f
    exact not_congr (hiff f)
  have h1 := hdom Sᶜ hS.compl
  rw [← e1, e2] at h1
  have h2 := h1.trans (mul_le_mul_right (branchMix_le ρ (measurableSet_smallOsc ℓ e).compl
    fun σ hσ => brownian_osc_le he hℓ hDℓ hσ) (ENNReal.ofReal K))
  have hsum : ENNReal.ofReal (4 * Real.exp (-(e ^ 2 / (9 * ℓ)))) + ρ {σ | D < |σ|} ≠ ∞ :=
    ENNReal.add_ne_top.2 ⟨ENNReal.ofReal_ne_top, measure_ne_top _ _⟩
  have h3 := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hsum) h2
  rw [ENNReal.toReal_mul, ENNReal.toReal_add ENNReal.ofReal_ne_top (measure_ne_top _ _),
    ENNReal.toReal_ofReal hK, ENNReal.toReal_ofReal (by positivity)] at h3
  exact h3.trans (mul_le_mul_of_nonneg_left (add_le_add_right hτ _) hK)

/-- **The probability of one cell** (DZ Lemmas 4.2 and 4.4 combined). -/
theorem branchCell_prob_le : ∃ δ C₀ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ 0 < C₀ ∧
    ∀ {β : Type} [MeasurableSpace β] (μ : Measure β) [IsProbabilityMeasure μ]
      (f₁ f₂ : β → C(ℝ, ℝ)) (ρ₁ ρ₂ : Measure ℝ) [IsProbabilityMeasure ρ₁]
      [IsProbabilityMeasure ρ₂] (K a₁ a₂ D ℓ e τ z : ℝ), Measurable f₁ → Measurable f₂ → 0 ≤ K →
      WindowDominated μ (fun k => branchCenter z (f₁ k)) K ρ₁ →
      WindowDominated μ (fun k => branchCenter z (f₂ k)) K ρ₂ →
      a₁ < a₂ → 1 < D → 0 < e → 6 * e < 1 → D < (6 * e) ^ (-(1 / 4 : ℝ)) → |a₁| ≤ D → |a₂| ≤ D →
      0 < ℓ → ℓ ≤ 1 → D * ℓ ≤ e / 3 →
      ρ₁.real {σ | D < |σ|} ≤ τ → ρ₂.real {σ | D < |σ|} ≤ τ →
        (μ.prod (((brownianLaw 2 a₁ : Measure C(ℝ, ℝ)).prod
          (brownianLaw 2 a₂ : Measure C(ℝ, ℝ))).map horizonPair)).real
            {q | ((f₁ q.1, f₂ q.1), q.2) ∈ branchCell z ℓ e} ≤
          (2 + 2 * K) * (4 * Real.exp (-(e ^ 2 / (9 * ℓ)))) + 4 * K * τ + K * (6 * e) ^ 100 +
            K * C₀ * ((6 * e) ^ 4 * (6 * e) ^ δ * D ^ 4) := by
  obtain ⟨C₀, hC₀, h42⟩ := windowTwo_le
  obtain ⟨δ, hδ, hδ1, h44⟩ := windowThree_le
  refine ⟨δ, C₀, hδ, hδ1, hC₀, ?_⟩
  intro β _ μ _ f₁ f₂ ρ₁ ρ₂ _ _ K a₁ a₂ D ℓ e τ z hf₁ hf₂ hK hdom₁ hdom₂ ha hD he he1 hDe h1 h2
    hℓ hℓ1 hDℓ hτ₁ hτ₂
  set μ₁ : Measure C(ℝ, ℝ) := (brownianLaw 2 a₁ : Measure C(ℝ, ℝ))
  set μ₂ : Measure C(ℝ, ℝ) := (brownianLaw 2 a₂ : Measure C(ℝ, ℝ))
  set ω := 4 * Real.exp (-(e ^ 2 / (9 * ℓ)))
  have hω : 0 ≤ ω := by positivity
  set lam := windowLaw a₁ a₂ μ
  have hm₁ : Measurable fun k => branchCenter z (f₁ k) := (measurable_branchCenter z).comp hf₁
  have hm₂ : Measurable fun k => branchCenter z (f₂ k) := (measurable_branchCenter z).comp hf₂
  -- The canonical coordinates.
  have hR : MeasurePreserving (fun p : (C(ℝ, ℝ) × β) × C(ℝ, ℝ) =>
      (p.1.2, horizonPair (p.1.1, p.2))) lam (μ.prod ((μ₁.prod μ₂).map horizonPair)) :=
    ((MeasurePreserving.id μ).prod (⟨measurable_horizonPair, rfl⟩ :
      MeasurePreserving horizonPair (μ₁.prod μ₂) _)).comp
      ((measurePreserving_prodAssoc μ μ₁ μ₂).comp
        ((Measure.measurePreserving_swap (μ := μ₁) (ν := μ)).prod (MeasurePreserving.id μ₂)))
  have hc (a : ℝ) : MeasurePreserving (branchCenter z) (brownianLaw 2 a : Measure C(ℝ, ℝ))
      (brownianLaw 2 a) := ⟨measurable_branchCenter z, map_branchCenter_brownianLaw 2 a z⟩
  have hT : MeasurePreserving (fun p : (C(ℝ, ℝ) × β) × C(ℝ, ℝ) =>
      ((branchCenter z p.1.1, p.1.2), branchCenter z p.2)) lam lam :=
    ((hc a₁).prod (MeasurePreserving.id μ)).prod (hc a₂)
  have hB : MeasurePreserving (fun p : (C(ℝ, ℝ) × β) × C(ℝ, ℝ) => (p.1.1, p.2)) lam
      (μ₁.prod μ₂) := (measurePreserving_fst (μ := μ₁) (ν := μ)).prod (MeasurePreserving.id μ₂)
  have q₁ : MeasurePreserving (fun p : (C(ℝ, ℝ) × β) × C(ℝ, ℝ) => p.1.1) lam μ₁ :=
    measurePreserving_fst.comp measurePreserving_fst
  have q₂ : MeasurePreserving (fun p : (C(ℝ, ℝ) × β) × C(ℝ, ℝ) => p.1.2) lam μ :=
    measurePreserving_snd.comp measurePreserving_fst
  have q₃ : MeasurePreserving (fun p : (C(ℝ, ℝ) × β) × C(ℝ, ℝ) => p.2) lam μ₂ :=
    measurePreserving_snd
  set W := windowTwo (6 * e) (fun k => branchCenter z (f₁ k)) ∩
    windowThree (6 * e) (fun k => branchCenter z (f₂ k))
  have hW : MeasurableSet W :=
    (measurableSet_windowTwo _ hm₁).inter (measurableSet_windowThree _ hm₂)
  have hO := (measurableSet_smallOsc ℓ e).compl
  set O₁ := (fun p : (C(ℝ, ℝ) × β) × C(ℝ, ℝ) => p.1.1) ⁻¹' (branchCenter z ⁻¹' (smallOsc ℓ e)ᶜ)
  set O₂ := (fun p : (C(ℝ, ℝ) × β) × C(ℝ, ℝ) => p.2) ⁻¹' (branchCenter z ⁻¹' (smallOsc ℓ e)ᶜ)
  set O₃ := (fun p : (C(ℝ, ℝ) × β) × C(ℝ, ℝ) => p.1.2) ⁻¹'
    {k | branchCenter z (f₁ k) ∉ smallOsc ℓ e}
  set O₄ := (fun p : (C(ℝ, ℝ) × β) × C(ℝ, ℝ) => p.1.2) ⁻¹'
    {k | branchCenter z (f₂ k) ∉ smallOsc ℓ e}
  have hcell : MeasurableSet {q : β × (C(ℝ, ℝ) × C(ℝ, ℝ)) |
      ((f₁ q.1, f₂ q.1), q.2) ∈ branchCell z ℓ e} :=
    (((hf₁.comp measurable_fst).prodMk (hf₂.comp measurable_fst)).prodMk measurable_snd)
      (measurableSet_branchCell z ℓ e)
  have hincl : lam ((fun p : (C(ℝ, ℝ) × β) × C(ℝ, ℝ) => (p.1.2, horizonPair (p.1.1, p.2))) ⁻¹'
      {q | ((f₁ q.1, f₂ q.1), q.2) ∈ branchCell z ℓ e}) ≤
      lam ((fun p : (C(ℝ, ℝ) × β) × C(ℝ, ℝ) =>
        ((branchCenter z p.1.1, p.1.2), branchCenter z p.2)) ⁻¹' W ∪ (O₁ ∪ (O₂ ∪ (O₃ ∪ O₄)))) := by
    refine measure_mono_ae ?_
    filter_upwards [hB.quasiMeasurePreserving.ae (ae_bddAbove_runSup ha)] with p hb hp
    by_contra hcon
    simp only [mem_union, not_or, O₁, O₂, O₃, O₄, mem_preimage, mem_compl_iff, not_not,
      mem_ofPred_eq] at hcon
    obtain ⟨c0, c1, c2, c3, c4⟩ := hcon
    obtain ⟨w1, w2, w3⟩ := branchCell_subset_window he hb (horizonPair_fst (p.1.1, p.2))
      (horizonPair_snd (p.1.1, p.2)) c1 c2 c3 c4 hp
    exact c0 ⟨⟨w1, w2⟩, w3⟩
  have r₀ : lam.real ((fun p : (C(ℝ, ℝ) × β) × C(ℝ, ℝ) =>
      ((branchCenter z p.1.1, p.1.2), branchCenter z p.2)) ⁻¹' W) ≤
        (6 * e) ^ δ * (K * (C₀ * (6 * e) ^ 4 * D ^ 4 + τ)) + K * ((6 * e) ^ 100 + τ) := by
    rw [measureReal_def, hT.measure_preimage hW.nullMeasurableSet, ← measureReal_def]
    have k1 := h42 μ _ ρ₁ K a₁ a₂ D (6 * e) hm₁ hK hdom₁ hD (by positivity) he1 h1 h2
    have k2 := h44 μ _ _ ρ₂ K a₁ a₂ D (6 * e) hm₁ hm₂ hK hdom₂ hD (by positivity) he1 hDe h2
    refine k2.trans ?_
    gcongr
    exact k1.trans (by gcongr)
  have brown (a : ℝ) (h : |a| ≤ D) : (brownianLaw 2 a : Measure C(ℝ, ℝ)).real
      (branchCenter z ⁻¹' (smallOsc ℓ e)ᶜ) ≤ ω := by
    rw [measureReal_def, (hc a).measure_preimage hO.nullMeasurableSet]
    exact ENNReal.toReal_le_of_le_ofReal hω (brownian_osc_le he hℓ hDℓ h)
  have r₁ : lam.real O₁ ≤ ω := by
    rw [measureReal_def, q₁.measure_preimage (measurable_branchCenter z hO).nullMeasurableSet]
    exact brown a₁ h1
  have r₂ : lam.real O₂ ≤ ω := by
    rw [measureReal_def, q₃.measure_preimage (measurable_branchCenter z hO).nullMeasurableSet]
    exact brown a₂ h2
  have r₃ : lam.real O₃ ≤ K * (ω + τ) := by
    rw [measureReal_def, show lam O₃ = μ {k | branchCenter z (f₁ k) ∉ smallOsc ℓ e} from
      q₂.measure_preimage (hm₁ hO).nullMeasurableSet]
    exact column_osc_le hK hdom₁ he hℓ hℓ1 hDℓ hτ₁
  have r₄ : lam.real O₄ ≤ K * (ω + τ) := by
    rw [measureReal_def, show lam O₄ = μ {k | branchCenter z (f₂ k) ∉ smallOsc ℓ e} from
      q₂.measure_preimage (hm₂ hO).nullMeasurableSet]
    exact column_osc_le hK hdom₂ he hℓ hℓ1 hDℓ hτ₂
  have hτ0 : 0 ≤ τ := measureReal_nonneg.trans hτ₁
  have hpow : (6 * e) ^ δ ≤ 1 := Real.rpow_le_one (by positivity) he1.le hδ.le
  have htot := ENNReal.toReal_mono (measure_ne_top _ _) hincl
  rw [hR.measure_preimage hcell.nullMeasurableSet] at htot
  refine htot.trans ?_
  have u1 := measureReal_union_le (μ := lam) ((fun p : (C(ℝ, ℝ) × β) × C(ℝ, ℝ) =>
    ((branchCenter z p.1.1, p.1.2), branchCenter z p.2)) ⁻¹' W) (O₁ ∪ (O₂ ∪ (O₃ ∪ O₄)))
  have u2 := measureReal_union_le (μ := lam) O₁ (O₂ ∪ (O₃ ∪ O₄))
  have u3 := measureReal_union_le (μ := lam) O₂ (O₃ ∪ O₄)
  have u4 := measureReal_union_le (μ := lam) O₃ O₄
  have u5 : (6 * e) ^ δ * (K * τ) ≤ K * τ := mul_le_of_le_one_left (mul_nonneg hK hτ0) hpow
  change lam.real _ ≤ _
  have e0 : (6 * e) ^ δ * (K * (C₀ * (6 * e) ^ 4 * D ^ 4 + τ)) =
      K * C₀ * ((6 * e) ^ 4 * (6 * e) ^ δ * D ^ 4) + (6 * e) ^ δ * (K * τ) := by ring
  rw [e0] at r₀
  linarith

end KPZIdentification.DZ.Branching

end
