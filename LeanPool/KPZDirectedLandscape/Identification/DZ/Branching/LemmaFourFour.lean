/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.Identification.DZ.Branching.DriftMix
public import LeanPool.KPZDirectedLandscape.Identification.DZ.Branching.WindowEvents

import LeanPool.KPZDirectedLandscape.Identification.Dau24.Interface.Lemma45Density
import Mathlib.Probability.ConditionalProbability

/-!
# Dauvergne–Zhang Lemma 4.4, the main term

`windowThree_le`: with `G = E₁′ ∩ E₂′` (`windowTwo`) and `E₃′` (`windowThree`),
`P[G ∩ E₃′] ≤ ε^δ P[G] + K (ε^100 + ρ{|σ| > D})`, when the column increments `m₂` are dominated
on `[-1, 1]` by `K` times a mixture of drifted Brownian laws.

`G` depends on `b₂` only through its left half, so the right half may be resampled
(`map_branchJoin_brownianLaw`) and is independent of `(G, m₂)`. Given `G`, the law of `-m₂` is
dominated with constant `K / P[G]`, and Lemma 4.5 in the mixture form
(`dz_lemma_4_5_mixture_window`) applies. Multiplying by `P[G]` removes the factor `1 / P[G]`, so
the hypothesis `P[G] > r^{10}` of DZ Lemma 4.4 is not needed.
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace KPZIdentification.DZ.Branching

open KPZDirectedLandscape.Brownian

private theorem measurable_pathNeg : Measurable fun f : C(ℝ, ℝ) => -f :=
  continuous_neg.measurable

private theorem map_neg_brownianLaw (σ : ℝ) :
    (brownianLaw 2 σ : Measure C(ℝ, ℝ)).map (fun f => -f) = brownianLaw 2 (-σ) := by
  have h := map_branchAffine_brownianLaw 2 σ (c := -1) (k := 1) 0 (by simp)
  rw [mul_one, neg_one_mul] at h
  rw [← h]
  refine Measure.map_congr ?_
  filter_upwards [ae_brownianLaw_zero σ] with f hf
  ext x
  simp [branchAffine_apply, hf]

/-- The domination hypothesis passes to `-m` on `[0, 1]`, with the reflected drift law. -/
private theorem neg_window_dom {β : Type} [MeasurableSpace β] {μ : Measure β} {m : β → C(ℝ, ℝ)}
    {ρ : Measure ℝ} [IsProbabilityMeasure ρ] {K : ℝ}
    (hdom : ∀ S : Set C(Icc (-1 : ℝ) 1, ℝ), MeasurableSet S →
      μ ((fun k => (m k).restrict (Icc (-1 : ℝ) 1)) ⁻¹' S) ≤
        ENNReal.ofReal K * branchMix ρ (ContinuousMap.restrict (Icc (-1 : ℝ) 1) ⁻¹' S))
    {S : Set C(Icc (0 : ℝ) 1, ℝ)} (hS : MeasurableSet S) :
    μ {k | (-(m k)).restrict (Icc (0 : ℝ) 1) ∈ S} ≤ ENNReal.ofReal K *
      ∫⁻ σ, (brownianLaw 2 σ : Measure C(ℝ, ℝ)) (ContinuousMap.restrict (Icc (0 : ℝ) 1) ⁻¹' S)
        ∂(ρ.map Neg.neg) := by
  let ι : C(Icc (0 : ℝ) 1, Icc (-1 : ℝ) 1) :=
    ⟨fun x => ⟨x.1, by linarith [x.2.1], x.2.2⟩, by fun_prop⟩
  let g : C(Icc (-1 : ℝ) 1, ℝ) → C(Icc (0 : ℝ) 1, ℝ) := fun w => -(w.comp ι)
  have hg : Measurable g := (ContinuousMap.continuous_precomp ι).neg.measurable
  have hr : Measurable (ContinuousMap.restrict (Icc (0 : ℝ) 1) : C(ℝ, ℝ) → _) :=
    (ContinuousMap.continuous_restrict _).measurable
  have hr' : Measurable (ContinuousMap.restrict (Icc (-1 : ℝ) 1) : C(ℝ, ℝ) → _) :=
    (ContinuousMap.continuous_restrict _).measurable
  refine (hdom _ (hg hS)).trans (le_of_eq ?_)
  rw [branchMix_apply ρ (hr' (hg hS)),
    lintegral_map (measurable_brownianLaw_apply (hr hS)) measurable_neg]
  congr 1
  refine lintegral_congr fun σ => ?_
  rw [← map_neg_brownianLaw σ, Measure.map_apply measurable_pathNeg (hr hS)]
  rfl

/-- **DZ Lemma 4.4, main term**, for a column whose window law is dominated by a mixture. -/
theorem windowThree_le : ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ {β : Type} [MeasurableSpace β]
    (μ : Measure β) [IsProbabilityMeasure μ] (m₁ m₂ : β → C(ℝ, ℝ)) (ρ : Measure ℝ)
    [IsProbabilityMeasure ρ] (K a₁ a₂ D ε : ℝ), Measurable m₁ → Measurable m₂ → 0 ≤ K →
    (∀ S : Set C(Icc (-1 : ℝ) 1, ℝ), MeasurableSet S →
      μ ((fun k => (m₂ k).restrict (Icc (-1 : ℝ) 1)) ⁻¹' S) ≤
        ENNReal.ofReal K * branchMix ρ (ContinuousMap.restrict (Icc (-1 : ℝ) 1) ⁻¹' S)) →
    1 < D → 0 < ε → ε < 1 → D < ε ^ (-(1 / 4 : ℝ)) → |a₂| ≤ D →
      (windowLaw a₁ a₂ μ).real (windowTwo ε m₁ ∩ windowThree ε m₂) ≤
        ε ^ δ * (windowLaw a₁ a₂ μ).real (windowTwo ε m₁) +
          K * (ε ^ 100 + ρ.real {σ | D < |σ|}) := by
  obtain ⟨δ₀, hδ₀, h45⟩ := Dau24.Interface.dz_lemma_4_5_mixture_window (v := 2) (by norm_num)
  refine ⟨min δ₀ 1, lt_min hδ₀ one_pos, min_le_right _ _, ?_⟩
  intro β _ μ _ m₁ m₂ ρ _ K a₁ a₂ D ε hm₁ hm₂ hK hdom hD hε hε1 hDε h2
  set μ₂ : Measure C(ℝ, ℝ) := (brownianLaw 2 a₂ : Measure C(ℝ, ℝ))
  set lam := windowLaw a₁ a₂ μ
  set G := windowTwo ε m₁
  have hG : MeasurableSet G := measurableSet_windowTwo ε hm₁
  -- Resample the right half of `b₂`.
  have hJ : MeasurePreserving (fun p : ((C(ℝ, ℝ) × β) × C(ℝ, ℝ)) × C(ℝ, ℝ) =>
      (p.1.1, branchJoin (p.1.2, p.2))) (lam.prod μ₂) lam :=
    ((MeasurePreserving.id ((brownianLaw 2 a₁ : Measure C(ℝ, ℝ)).prod μ)).prod
      (⟨measurable_branchJoin, map_branchJoin_brownianLaw (by norm_num) a₂⟩ :
        MeasurePreserving branchJoin (μ₂.prod μ₂) μ₂)).comp (measurePreserving_prodAssoc _ _ _)
  let Y : ((C(ℝ, ℝ) × β) × C(ℝ, ℝ)) → C(ℝ, ℝ) := fun q => -(m₂ q.1.2)
  have hY : Measurable Y := measurable_pathNeg.comp (hm₂.comp (measurable_snd.comp measurable_fst))
  let A : Set (((C(ℝ, ℝ) × β) × C(ℝ, ℝ)) × C(ℝ, ℝ)) :=
    {p | ∀ x ∈ Icc (0 : ℝ) 1, p.2 x < Y p.1 x + ε}
  have hstep : lam (G ∩ windowThree ε m₂) ≤ (lam.prod μ₂) (G ×ˢ univ ∩ A) := by
    rw [← hJ.measure_preimage
      (hG.inter (measurableSet_windowThree ε hm₂)).nullMeasurableSet]
    refine measure_mono_ae ?_
    filter_upwards [(measurePreserving_snd (μ := lam) (ν := μ₂)).quasiMeasurePreserving.ae
      (ae_brownianLaw_zero a₂), ((measurePreserving_snd (ν := μ₂)).comp
        (measurePreserving_fst (μ := lam) (ν := μ₂))).quasiMeasurePreserving.ae
      (ae_brownianLaw_zero a₂)] with p z1 z2 hp
    change p.2 0 = 0 at z1
    change p.1.2 0 = 0 at z2
    refine ⟨⟨⟨hp.1.1, fun x hx => ?_⟩, mem_univ _⟩, fun x hx => ?_⟩
    · have h : p.1.2 (min x 0) + p.2 (max x 0) - p.1.1.1 x < ε := hp.1.2 x hx
      rw [min_eq_left hx.2, max_eq_right hx.2, z1, add_zero] at h
      exact h
    · have h : p.1.2 (min x 0) + p.2 (max x 0) + m₂ p.1.1.2 x < ε := hp.2 x hx
      rw [min_eq_right hx.1, max_eq_left hx.1, z2, zero_add] at h
      change p.2 x < -(m₂ p.1.1.2 x) + ε
      linarith
  have hρ0 : 0 ≤ ρ.real {σ | D < |σ|} := measureReal_nonneg
  have hεδ : ε ^ δ₀ ≤ ε ^ min δ₀ 1 :=
    Real.rpow_le_rpow_of_exponent_ge hε hε1.le (min_le_left _ _)
  by_cases hG0 : lam G = 0
  · have h0 : lam.real (G ∩ windowThree ε m₂) = 0 :=
      (measureReal_eq_zero_iff).2 (measure_mono_null inter_subset_left hG0)
    rw [h0]
    positivity
  -- Condition on `G`.
  have hGr : 0 < lam.real G := ENNReal.toReal_pos hG0 (measure_ne_top _ _)
  set PG := lam[|G]
  have hPG : IsProbabilityMeasure PG := cond_isProbabilityMeasure hG0
  let K' : ℝ≥0 := (K / lam.real G).toNNReal
  have hK' : (K' : ℝ≥0∞) = (lam G)⁻¹ * ENNReal.ofReal K := by
    change ENNReal.ofReal (K / lam.real G) = _
    rw [div_eq_inv_mul, ENNReal.ofReal_mul (inv_nonneg.2 hGr.le), ENNReal.ofReal_inv_of_pos hGr,
      ofReal_measureReal]
  have hρn : IsProbabilityMeasure (ρ.map Neg.neg) :=
    ⟨by rw [Measure.map_apply measurable_neg MeasurableSet.univ, preimage_univ, measure_univ]⟩
  have hdom' : ∀ S : Set C(Icc (0 : ℝ) 1, ℝ), MeasurableSet S →
      ((PG.prod μ₂).map fun p => Y p.1) (ContinuousMap.restrict (Icc (0 : ℝ) 1) ⁻¹' S) ≤
        K' * ∫⁻ σ, (brownianLaw 2 σ : Measure C(ℝ, ℝ))
          (ContinuousMap.restrict (Icc (0 : ℝ) 1) ⁻¹' S) ∂(ρ.map Neg.neg) := by
    intro S hS
    have hSr : MeasurableSet (ContinuousMap.restrict (Icc (0 : ℝ) 1) ⁻¹' S : Set C(ℝ, ℝ)) :=
      (ContinuousMap.continuous_restrict _).measurable hS
    have hk : MeasurePreserving (fun q : (C(ℝ, ℝ) × β) × C(ℝ, ℝ) => q.1.2) lam μ :=
      measurePreserving_snd.comp measurePreserving_fst
    have hSk : MeasurableSet {k | (-(m₂ k)).restrict (Icc (0 : ℝ) 1) ∈ S} :=
      (measurable_pathNeg.comp hm₂) hSr
    have hmap : (PG.prod μ₂).map (fun p => Y p.1) = PG.map Y := by
      change (PG.prod μ₂).map (Y ∘ Prod.fst) = _
      rw [← Measure.map_map hY measurable_fst, Measure.map_fst_prod, measure_univ, one_smul]
    rw [hmap, Measure.map_apply hY hSr, cond_apply hG, hK', mul_assoc]
    gcongr
    refine (measure_mono inter_subset_right).trans ?_
    refine le_trans (le_of_eq ?_) (neg_window_dom hdom hS)
    exact hk.measure_preimage hSk.nullMeasurableSet
  have hind : IndepFun (fun p : ((C(ℝ, ℝ) × β) × C(ℝ, ℝ)) × C(ℝ, ℝ) => p.2) (fun p => Y p.1)
      (PG.prod μ₂) := (indepFun_prod hY measurable_id).symm
  have h := h45 (PG.prod μ₂) (fun p => p.2) (fun p => Y p.1) _ (ρ.map Neg.neg) K' a₂ D ε hD hε
    hε1 hDε h2 (measurePreserving_snd).hasLaw ⟨(hY.comp measurable_fst).aemeasurable, rfl⟩
    hdom' hind
  -- Undo the conditioning.
  have hcond : (lam.prod μ₂) (G ×ˢ univ ∩ A) = lam G * (PG.prod μ₂) A := by
    have hr : (lam.prod μ₂).restrict (G ×ˢ univ) = (lam.restrict G).prod μ₂ := by
      rw [← Measure.prod_restrict, Measure.restrict_univ]
    rw [inter_comm, ← Measure.restrict_apply' (hG.prod MeasurableSet.univ), hr]
    change _ = lam G * ((((lam G)⁻¹ • lam.restrict G).prod μ₂) A)
    rw [Measure.prod_smul_left, smul_apply, smul_eq_mul, ← mul_assoc,
      ENNReal.mul_inv_cancel hG0 (measure_ne_top _ _), one_mul]
  have hρr : (ρ.map Neg.neg).real {σ | D < |σ|} = ρ.real {σ | D < |σ|} := by
    rw [measureReal_def, Measure.map_apply measurable_neg
      (measurableSet_lt measurable_const continuous_abs.measurable), measureReal_def]
    congr 2
    ext σ
    simp
  rw [hρr] at h
  have hfin : lam.real (G ∩ windowThree ε m₂) ≤ lam.real G * (PG.prod μ₂).real A := by
    have h1 := ENNReal.toReal_mono (measure_ne_top _ _) hstep
    rw [hcond, ENNReal.toReal_mul] at h1
    exact h1
  have hKr : (K' : ℝ) = K / lam.real G := Real.coe_toNNReal _ (div_nonneg hK hGr.le)
  rw [hKr] at h
  calc lam.real (G ∩ windowThree ε m₂) ≤ lam.real G * (PG.prod μ₂).real A := hfin
    _ ≤ lam.real G * (ε ^ δ₀ + K / lam.real G * (ε ^ 100 + ρ.real {σ | D < |σ|})) := by
        gcongr
    _ = ε ^ δ₀ * lam.real G + K * (ε ^ 100 + ρ.real {σ | D < |σ|}) := by
        field_simp
    _ ≤ _ := by gcongr

end KPZIdentification.DZ.Branching

end
