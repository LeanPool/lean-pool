/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.Identification.DZ.Branching.DriftMix
public import LeanPool.KPZDirectedLandscape.Identification.DZ.Branching.WindowEvents

import LeanPool.KPZDirectedLandscape.Identification.DZ.Brownian.Lemma43
import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-!
# Dauvergne–Zhang Lemma 4.2, the main term

`windowTwo_le`: if the increments `m₁` of the column are dominated on `[-1, 1]` by `K` times a
mixture of drifted Brownian laws, then `P[E₁′ ∩ E₂′] ≤ K (C ε⁴ D⁴ + ρ{|σ| > D})`. For each fixed
drift this is DZ Lemma 4.3 (`dz_lemma_4_3`) after the reflection `x ↦ -x`.
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace KPZIdentification.DZ.Branching

open KPZDirectedLandscape.Brownian

/-- The event of Lemma 4.2 for a Brownian `m`, with the constant of Lemma 4.3. -/
private theorem brownian_windowTwo_le : ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ a₁ a₂ σ D ε : ℝ,
    1 < D → 0 < ε → ε < 1 → |a₁| ≤ D → |a₂| ≤ D → |σ| ≤ D →
      ((brownianLaw 2 σ : Measure C(ℝ, ℝ)).prod ((brownianLaw 2 a₁ : Measure C(ℝ, ℝ)).prod
        (brownianLaw 2 a₂ : Measure C(ℝ, ℝ)))) {p | p.2.1 + p.1 ∈ belowOn (-1) 1 ε ∧
          p.2.2 - p.2.1 ∈ belowOn (-1) 0 ε} ≤ ENNReal.ofReal (C₀ * ε ^ 4 * D ^ 4) := by
  obtain ⟨C₀, hC₀, h43⟩ := DZ.Brownian.dz_lemma_4_3 (v := 2) (by norm_num)
  refine ⟨C₀, hC₀, fun a₁ a₂ σ D ε hD hε hε1 h1 h2 hσ => ?_⟩
  set μσ : Measure C(ℝ, ℝ) := (brownianLaw 2 σ : Measure C(ℝ, ℝ))
  set μ₁ : Measure C(ℝ, ℝ) := (brownianLaw 2 a₁ : Measure C(ℝ, ℝ))
  set μ₂ : Measure C(ℝ, ℝ) := (brownianLaw 2 a₂ : Measure C(ℝ, ℝ))
  let r := branchAffine 1 (-1) 0
  have hr : Measurable r := measurable_branchAffine _ _ _
  have hlaw (a : ℝ) : (brownianLaw 2 a : Measure C(ℝ, ℝ)).map r = brownianLaw 2 (1 * -1 * a) :=
    map_branchAffine_brownianLaw 2 a 0 (by simp)
  have habs {a : ℝ} (h : |a| ≤ D) : |1 * -1 * a| ≤ D := by simpa using h
  have p1 : MeasurePreserving (Prod.fst : C(ℝ, ℝ) × C(ℝ, ℝ) × C(ℝ, ℝ) → _)
      (μσ.prod (μ₁.prod μ₂)) μσ := measurePreserving_fst
  have p2 : MeasurePreserving (fun p : C(ℝ, ℝ) × C(ℝ, ℝ) × C(ℝ, ℝ) => p.2.1)
      (μσ.prod (μ₁.prod μ₂)) μ₁ := measurePreserving_fst.comp measurePreserving_snd
  have p3 : MeasurePreserving (fun p : C(ℝ, ℝ) × C(ℝ, ℝ) × C(ℝ, ℝ) => p.2.2)
      (μσ.prod (μ₁.prod μ₂)) μ₂ := measurePreserving_snd.comp measurePreserving_snd
  have hX : HasLaw (fun p : C(ℝ, ℝ) × C(ℝ, ℝ) × C(ℝ, ℝ) => r p.1)
      (brownianLaw 2 (1 * -1 * σ) : Measure C(ℝ, ℝ)) (μσ.prod (μ₁.prod μ₂)) :=
    ((⟨hr, hlaw σ⟩ : MeasurePreserving r μσ _).comp p1).hasLaw
  have hY : HasLaw (fun p : C(ℝ, ℝ) × C(ℝ, ℝ) × C(ℝ, ℝ) => r p.2.1)
      (brownianLaw 2 (1 * -1 * a₁) : Measure C(ℝ, ℝ)) (μσ.prod (μ₁.prod μ₂)) :=
    ((⟨hr, hlaw a₁⟩ : MeasurePreserving r μ₁ _).comp p2).hasLaw
  have hZ : HasLaw (fun p : C(ℝ, ℝ) × C(ℝ, ℝ) × C(ℝ, ℝ) => r p.2.2)
      (brownianLaw 2 (1 * -1 * a₂) : Measure C(ℝ, ℝ)) (μσ.prod (μ₁.prod μ₂)) :=
    ((⟨hr, hlaw a₂⟩ : MeasurePreserving r μ₂ _).comp p3).hasLaw
  have h := h43 (μσ.prod (μ₁.prod μ₂)) _ _ _ _ _ _ D ε hD hε hε1 (habs hσ) (habs h1) (habs h2)
    hX hY hZ (iIndepFun_prod_three μσ μ₁ μ₂ hr hr hr)
  rw [ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) (by positivity)]
  refine le_trans ?_ h.le
  rw [measureReal_def]
  refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
  filter_upwards [p1.quasiMeasurePreserving.ae (ae_brownianLaw_zero σ),
    p2.quasiMeasurePreserving.ae (ae_brownianLaw_zero a₁),
    p3.quasiMeasurePreserving.ae (ae_brownianLaw_zero a₂)] with p z1 z2 z3 hp
  have hrv {f : C(ℝ, ℝ)} (hf : f 0 = 0) (x : ℝ) : r f x = f (-x) := by
    simp [r, branchAffine_apply, hf]
  refine ⟨fun x hx => ?_, fun x hx => ?_⟩
  · have := hp.1 (-x) ⟨by linarith [hx.2], by linarith [hx.1]⟩
    rw [hrv z1, hrv z2, add_comm]
    exact this
  · have := hp.2 (-x) ⟨by linarith [hx.2], by linarith [hx.1]⟩
    rw [hrv z2, hrv z3]
    exact this

/-- **DZ Lemma 4.2, main term**, for a column whose window law is dominated by a mixture. -/
theorem windowTwo_le : ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ {β : Type} [MeasurableSpace β] (μ : Measure β)
    [IsProbabilityMeasure μ] (m₁ : β → C(ℝ, ℝ)) (ρ : Measure ℝ) [IsProbabilityMeasure ρ]
    (K a₁ a₂ D ε : ℝ), Measurable m₁ → 0 ≤ K →
    (∀ S : Set C(Icc (-1 : ℝ) 1, ℝ), MeasurableSet S →
      μ ((fun k => (m₁ k).restrict (Icc (-1 : ℝ) 1)) ⁻¹' S) ≤
        ENNReal.ofReal K * branchMix ρ (ContinuousMap.restrict (Icc (-1 : ℝ) 1) ⁻¹' S)) →
    1 < D → 0 < ε → ε < 1 → |a₁| ≤ D → |a₂| ≤ D →
      (windowLaw a₁ a₂ μ).real (windowTwo ε m₁) ≤
        K * (C₀ * ε ^ 4 * D ^ 4 + ρ.real {σ | D < |σ|}) := by
  obtain ⟨C₀, hC₀, hB⟩ := brownian_windowTwo_le
  refine ⟨C₀, hC₀, ?_⟩
  intro β _ μ _ m₁ ρ _ K a₁ a₂ D ε hm hK hdom hD hε hε1 h1 h2
  set μ₁ : Measure C(ℝ, ℝ) := (brownianLaw 2 a₁ : Measure C(ℝ, ℝ))
  set μ₂ : Measure C(ℝ, ℝ) := (brownianLaw 2 a₂ : Measure C(ℝ, ℝ))
  let res : C(ℝ, ℝ) → C(Icc (-1 : ℝ) 1, ℝ) := ContinuousMap.restrict (Icc (-1 : ℝ) 1)
  have hres : Measurable res := (ContinuousMap.continuous_restrict _).measurable
  -- The event as a set of (window, (b₁, b₂)).
  let U : Set (C(Icc (-1 : ℝ) 1, ℝ) × (C(ℝ, ℝ) × C(ℝ, ℝ))) :=
    {q | res q.2.1 + q.1 ∈ {g : C(Icc (-1 : ℝ) 1, ℝ) | MapsTo g univ (Iio ε)}} ∩
      {q | q.2.2 - q.2.1 ∈ belowOn (-1) 0 ε}
  have hU : MeasurableSet U := by
    refine MeasurableSet.inter ?_ ?_
    · have hadd : Measurable fun q : C(Icc (-1 : ℝ) 1, ℝ) × C(Icc (-1 : ℝ) 1, ℝ) => q.1 + q.2 :=
        (continuous_fst.add continuous_snd).measurable
      exact hadd.comp ((hres.comp (measurable_fst.comp measurable_snd)).prodMk measurable_fst)
        (ContinuousMap.isOpen_setOfPred_mapsTo isCompact_univ isOpen_Iio).measurableSet
    · exact measurable_pathSub.comp ((measurable_snd.comp measurable_snd).prodMk
        (measurable_fst.comp measurable_snd)) (measurableSet_belowOn _ _ _)
  have hUiff (m b₁ b₂ : C(ℝ, ℝ)) : (res m, (b₁, b₂)) ∈ U ↔
      b₁ + m ∈ belowOn (-1) 1 ε ∧ b₂ - b₁ ∈ belowOn (-1) 0 ε :=
    and_congr_left' ⟨fun h x hx => h (mem_univ ⟨x, hx⟩), fun h x _ => h x.val x.property⟩
  have hR : MeasurePreserving (fun p : (C(ℝ, ℝ) × β) × C(ℝ, ℝ) => (p.1.2, (p.1.1, p.2)))
      (windowLaw a₁ a₂ μ) (μ.prod (μ₁.prod μ₂)) :=
    (measurePreserving_prodAssoc μ μ₁ μ₂).comp
      ((Measure.measurePreserving_swap (μ := μ₁) (ν := μ)).prod (MeasurePreserving.id μ₂))
  have hwm : Measurable fun q : β × (C(ℝ, ℝ) × C(ℝ, ℝ)) => (res (m₁ q.1), q.2) :=
    (hres.comp (hm.comp measurable_fst)).prodMk measurable_snd
  have hrm : Measurable fun q : C(ℝ, ℝ) × (C(ℝ, ℝ) × C(ℝ, ℝ)) => (res q.1, q.2) :=
    (hres.comp measurable_fst).prodMk measurable_snd
  have hset : windowTwo ε m₁ = (fun p : (C(ℝ, ℝ) × β) × C(ℝ, ℝ) => (p.1.2, (p.1.1, p.2))) ⁻¹'
      ((fun q : β × (C(ℝ, ℝ) × C(ℝ, ℝ)) => (res (m₁ q.1), q.2)) ⁻¹' U) := by
    ext p
    exact (hUiff (m₁ p.1.2) p.1.1 p.2).symm
  have hmain : windowLaw a₁ a₂ μ (windowTwo ε m₁) ≤ ENNReal.ofReal K *
      (ENNReal.ofReal (C₀ * ε ^ 4 * D ^ 4) + ρ {σ | D < |σ|}) := by
    rw [hset, hR.measure_preimage (hwm hU).nullMeasurableSet, Measure.prod_apply_symm (hwm hU)]
    calc _ ≤ ∫⁻ b, ENNReal.ofReal K * branchMix ρ ((fun m => (m, b)) ⁻¹'
            ((fun q : C(ℝ, ℝ) × (C(ℝ, ℝ) × C(ℝ, ℝ)) => (res q.1, q.2)) ⁻¹' U)) ∂(μ₁.prod μ₂) :=
          lintegral_mono fun b => hdom _ (measurable_prodMk_right (y := b) hU)
      _ = ENNReal.ofReal K * ((branchMix ρ).prod (μ₁.prod μ₂))
            ((fun q : C(ℝ, ℝ) × (C(ℝ, ℝ) × C(ℝ, ℝ)) => (res q.1, q.2)) ⁻¹' U) := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, Measure.prod_apply_symm (hrm hU)]
      _ ≤ _ := by
          gcongr
          refine branchMix_prod_le ρ _ (hrm hU) fun σ hσ => ?_
          refine (measure_mono fun q hq => ?_).trans (hB a₁ a₂ σ D ε hD hε hε1 h1 h2 hσ)
          exact (hUiff q.1 q.2.1 q.2.2).1 hq
  have hsum : ENNReal.ofReal (C₀ * ε ^ 4 * D ^ 4) + ρ {σ | D < |σ|} ≠ ∞ :=
    ENNReal.add_ne_top.2 ⟨ENNReal.ofReal_ne_top, measure_ne_top _ _⟩
  have h := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hsum) hmain
  rwa [ENNReal.toReal_mul, ENNReal.toReal_add ENNReal.ofReal_ne_top (measure_ne_top _ _),
    ENNReal.toReal_ofReal hK, ENNReal.toReal_ofReal (by positivity)] at h

end KPZIdentification.DZ.Branching

end
