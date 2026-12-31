/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Paper.Ratio.Ratiop.Moments
public import LeanPool.SolaUnique.Paper.Ratio.Jc
public import LeanPool.SolaUnique.Library.Common.Potential.LocalIntegrability

/-! `ratiop#limit-test`. Testing the limit identity. -/

@[expose] public section

open Filter MeasureTheory Topology
open scoped CompactlySupported ENNReal

namespace PLaplace.Paper.ratiop

variable {n : ℕ} {Q Q' : TopologicalSpace.Opens (Fin n → ℝ)}
  {p : ℝ} {hp : 2 < p} {hpn : p < n}
  {b A E : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)}
  {I : ℕ} {hI : 2 ≤ I} {mSeq : Fin I → ℕ → Radon.LocalSigned Q}
  {vSeq : Fin I → ℕ → (Fin n → ℝ) → ℝ}
  {v₁ v₂ : (Fin n → ℝ) → ℝ} {H₁ H₂ : (Fin n → ℝ) → (Fin n → ℝ)}
  {u₁ u₂ : (Fin n → ℝ) → EReal} {cStar : ℝ} {m : Radon.LocalSigned Q}

private theorem add_dot (u v w : Fin n → ℝ) : dot (u + v) w = dot u w + dot v w := by
  simp only [dot, Pi.add_apply, add_mul, Finset.sum_add_distrib]

private theorem continuous_weights (hp : 2 < p) (t₀ : unitInterval) :
    Continuous (ratioG p hp t₀) ∧ Continuous (ratioH p hp t₀) ∧ Continuous (ratioJ p hp t₀) := by
  have hc : Continuous (fun x : ℝ => x ^ p) := Real.continuous_rpow_const (by linarith)
  have hc' : Continuous (fun x : ℝ => x ^ (p - 1)) := Real.continuous_rpow_const (by linarith)
  have hg : Continuous (ratioG p hp t₀) := by
    simp only [show ratioG p hp t₀ = fun t : unitInterval =>
      ((1 - (t₀ : ℝ)) ^ p - (1 - (t : ℝ)) ^ p) / p from
      funext fun _ => A2_integral_one_sub_rpow _ hp _ _]
    exact (continuous_const.sub (hc.comp (continuous_const.sub continuous_subtypeVal))).div_const _
  have hh : Continuous (ratioH p hp t₀) := by
    rw [show ratioH p hp t₀ = fun t : unitInterval =>
      -(((t : ℝ) ^ p - (t₀ : ℝ) ^ p) / p) from
      funext fun _ => congrArg Neg.neg (A2_integral_rpow _ hp _ _)]
    exact (((hc.comp continuous_subtypeVal).sub continuous_const).div_const _).neg
  exact ⟨hg, hh, ((hc'.comp continuous_subtypeVal).mul hg).add
    ((hc'.comp (continuous_const.sub continuous_subtypeVal)).mul hh)⟩

private theorem limit_band
    (hset : IsRatioSetting Q p hp hpn b I hI mSeq vSeq v₁ v₂ H₁ H₂ Q' u₁ u₂ cStar)
    (hAE : IsRecessionDecomposition Q p hp hpn b A E)
    (hm : IsLocalFluxLimitMeasure Q mSeq m)
    (hpol : letI : Fact (1 ≤ p) := ⟨by linarith⟩
      ∃ N : Set Q, MeasurableSet N ∧ IsPolar p (Subtype.val '' N) ∧
        m.pos Nᶜ = 0 ∧ m.neg Nᶜ = 0)
    {Pi : Set.Ici (1 : ℝ) → Measure (↥Q' × unitInterval)}
    (hPi : ∀ N : Set.Ici (1 : ℝ), IsBandMeasure Q p hp hpn b I hI mSeq vSeq v₁ v₂ H₁ H₂ Q' u₁ u₂
        cStar hset A E hAE
      N N.property (Pi N))
    {s : ℕ → Set.Ici (1 : ℝ)} (hs : Tendsto s atTop atTop)
    {P : Measure (↥Q' × unitInterval)} [IsLocallyFiniteMeasure P]
    (hv : ∀ φ : C_c(↥Q' × unitInterval, ℝ),
      Tendsto (fun j => ∫ z, φ z ∂Pi (s j)) atTop (𝓝 (∫ z, φ z ∂P)))
    (t₀ : unitInterval) {η : (Fin n → ℝ) → ℝ} (hc : Continuous η)
    (hk : HasCompactSupport η) (hsupp : tsupport η ⊆ (Q' : Set (Fin n → ℝ))) :
    Integrable (fun z => η z.1 * ratioJ p hp t₀ z.2) P ∧
    Tendsto (fun j => 1 / (s j : ℝ) *
      ∫ x in ratioBand Q' v₁ v₂ cStar (s j) (s j).property,
        η x * dot (ratioFluxJ p hp b v₁ v₂ cStar H₁ H₂ t₀ x) (H₁ x + H₂ x))
      atTop (𝓝 (∫ z, η z.1 * ratioJ p hp t₀ z.2 ∂P)) := by
  obtain ⟨hg, hh, hj⟩ := continuous_weights hp t₀
  obtain ⟨φ, hφ⟩ := product_test hc hk hsupp hj
  have heq : (fun z : ↥Q' × unitInterval => η z.1 * ratioJ p hp t₀ z.2) = ⇑φ :=
    funext fun z => (hφ z).symm
  rw [heq]
  refine ⟨φ.integrable, ?_⟩
  let τ : (Fin n → ℝ) → unitInterval :=
    fun x => Set.projIcc 0 1 zero_le_one (ratioT v₁ v₂ cStar x)
  obtain ⟨hu, hv'⟩ := hset.gradients (p-1) (by linarith) (sStar_spec n p hp hpn).1
  have hU := (hu.1 Q' hset.compact_closure hset.closure_subset).aemeasurable
  have hV := (hv'.1 Q' hset.compact_closure hset.closure_subset).aemeasurable
  have hτ : AEMeasurable τ (volume.restrict (Q' : Set (Fin n → ℝ))) :=
    continuous_projIcc.measurable.comp_aemeasurable (hU.div (hU.add hV))
  obtain ⟨M, hM⟩ := hc.bounded_above_of_compact_support hk
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  have hθ (w : unitInterval → ℝ) (hw : ∀ t, |w t| ≤ |(t : ℝ) - t₀|) (x) :
      |η x * w (τ x)| ≤ (tsupport η).indicator (fun _ => M) x := by
    by_cases h : x ∈ tsupport η
    · rw [Set.indicator_of_mem h, abs_mul]
      have h1 : |w (τ x)| ≤ 1 := (hw _).trans (abs_le.mpr
        ⟨by linarith [(τ x).property.1, t₀.property.2], by linarith [(τ x).property.2,
                                                             t₀.property.1]⟩)
      exact (mul_le_of_le_one_right (abs_nonneg _) h1).trans (by simpa using hM x)
    · simp [h, image_eq_zero_of_notMem_tsupport h]
  obtain ⟨_, _, _, _, _, _, _, _, _, hA, _⟩ := id hAE
  obtain ⟨hi₁, h₁⟩ := (step2 hset hAE hm hpol hA hk hsupp H₁ _ (.inl ⟨rfl, rfl⟩)).2.2
    M hM0 (fun _ x => η x * ratioG p hp t₀ (τ x))
    (fun _ => hc.aemeasurable.mul (hg.measurable.comp_aemeasurable hτ))
    (fun _ => Eventually.of_forall (hθ _ (fun t => (lem_jc p hp t₀ t).1.1)))
  obtain ⟨hi₂, h₂⟩ := (step2 hset hAE hm hpol hA hk hsupp H₂ _ (.inr ⟨rfl, rfl⟩)).2.2
    M hM0 (fun _ x => η x * ratioH p hp t₀ (τ x))
    (fun _ => hc.aemeasurable.mul (hh.measurable.comp_aemeasurable hτ))
    (fun _ => Eventually.of_forall (hθ _ (fun t => (lem_jc p hp t₀ t).1.2)))
  have ht := ((hv φ).add (h₁.comp hs)).add (h₂.comp hs)
  rw [add_zero, add_zero] at ht
  apply ht.congr'
  filter_upwards [hs.eventually hi₁, hs.eventually hi₂] with j hi₁j hi₂j
  have hd : volume.restrict (ratioBand Q' v₁ v₂ cStar (s j) (s j).property) ≤
      volume.restrict (Q' : Set (Fin n → ℝ)) :=
    Measure.restrict_mono_set _ (fun _ h => h.1)
  dsimp only [Function.comp_apply]
  have hi := (hPi (s j)).integrableOn φ
  rw [(hPi (s j)).action φ, ← mul_add, ← mul_add, ← integral_add' hi hi₁j,
    ← integral_add (hi.add hi₁j) hi₂j]
  congr 1
  apply integral_congr_ae
  filter_upwards [ae_mono hd (ae_restrict_mem Q'.isOpen.measurableSet), ae_mono hd hset.ae_bounds]
    with x hx htx
  simp only [_root_.Pi.add_apply, bandIntegrand, dite_eq_left hx, hφ, ratioJ, ratioXi,
      ratioZeta, ratioFluxJ,
    add_dot, dot_sub_left, smul_dot, τ, Set.projIcc_of_mem zero_le_one (show ratioT v₁ v₂ cStar
        x ∈ Set.Icc 0 1 from
      ⟨htx.2.2.2.1.le, htx.2.2.2.2.le⟩)]
  ring

private theorem flux_integrable
    (hset : IsRatioSetting Q p hp hpn b I hI mSeq vSeq v₁ v₂ H₁ H₂ Q' u₁ u₂ cStar)
    (hm : IsLocalFluxLimitMeasure Q mSeq m)
    (t₀ : unitInterval) {η : (Fin n → ℝ) → ℝ} (hlip : ∃ L, LipschitzWith L η)
    (hk : HasCompactSupport η) (hsupp : tsupport η ⊆ (Q' : Set (Fin n → ℝ))) :
    IntegrableOn (fun x => dot (ratioFluxJ p hp b v₁ v₂ cStar H₁ H₂ t₀ x)
      (WithLp.ofLp (smoothGradient η x))) (Q' : Set (Fin n → ℝ)) := by
  let τ : (Fin n → ℝ) → unitInterval :=
    fun x => Set.projIcc 0 1 zero_le_one (ratioT v₁ v₂ cStar x)
  obtain ⟨hu, hv⟩ := hset.gradients (p-1) (by linarith) (sStar_spec n p hp hpn).1
  have hU := (hu.1 Q' hset.compact_closure hset.closure_subset).aemeasurable
  have hV := (hv.1 Q' hset.compact_closure hset.closure_subset).aemeasurable
  have hτ : AEMeasurable τ (volume.restrict (Q' : Set (Fin n → ℝ))) :=
    continuous_projIcc.measurable.comp_aemeasurable (hU.div (hU.add hV))
  have hq : (Q' : Set (Fin n → ℝ)) ⊆ Q := subset_closure.trans hset.closure_subset
  have hc := lem_cv_local Q p hp hpn b I (by omega) mSeq vSeq hset.localFlux hset.nonneg
    hset.recession m hm
  have hf := ((hc _ _ _ hset.limit₁).2.1 η hlip hk (hsupp.trans hq)).1.mono_set hq
  have hf' := ((hc _ _ _ hset.limit₂).2.1 η hlip hk (hsupp.trans hq)).1.mono_set hq
  obtain ⟨hg, hh, _⟩ := continuous_weights hp t₀
  have h1 (t : unitInterval) : |(t : ℝ) - t₀| ≤ 1 :=
    abs_le.mpr ⟨by linarith [t.property.1, t₀.property.2], by linarith [t.property.2,
                                                                t₀.property.1]⟩
  have h₁ := Integrable.bdd_mul hf (hg.measurable.comp_aemeasurable hτ).aestronglyMeasurable
    (c := 1) (Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs]; exact (lem_jc p hp t₀ (τ x)).1.1.trans (h1 _))
  have h₂ := Integrable.bdd_mul hf' (hh.measurable.comp_aemeasurable hτ).aestronglyMeasurable
    (c := 1) (Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs]; exact (lem_jc p hp t₀ (τ x)).1.2.trans (h1 _))
  simp only [ratioFluxJ, add_dot, smul_dot]
  exact h₁.add h₂

/-- `ratiop#limit-test`. For the given subsequence,
the ratio identity passes to its limit for all choices of the two tests. -/
theorem limit_test
    (hset : IsRatioSetting Q p hp hpn b I hI mSeq vSeq v₁ v₂ H₁ H₂ Q' u₁ u₂ cStar)
    (hAE : IsRecessionDecomposition Q p hp hpn b A E)
    (hm : IsLocalFluxLimitMeasure Q mSeq m)
    (hpol : letI : Fact (1 ≤ p) := ⟨by linarith⟩
      ∃ N : Set Q, MeasurableSet N ∧ IsPolar p (Subtype.val '' N) ∧
        m.pos Nᶜ = 0 ∧ m.neg Nᶜ = 0)
    {Pi : Set.Ici (1 : ℝ) → Measure (↥Q' × unitInterval)}
    (hPi : ∀ N : Set.Ici (1 : ℝ), IsBandMeasure Q p hp hpn b I hI mSeq vSeq v₁ v₂ H₁ H₂ Q' u₁ u₂
        cStar hset A E hAE
      N N.property (Pi N))
    {s : ℕ → Set.Ici (1 : ℝ)} (hs : Tendsto s atTop atTop)
    {P : Measure (↥Q' × unitInterval)} [IsLocallyFiniteMeasure P]
    (hv : ∀ φ : C_c(↥Q' × unitInterval, ℝ),
      Tendsto (fun j => ∫ z, φ z ∂Pi (s j)) atTop (𝓝 (∫ z, φ z ∂P))) :
    ∀ (t₀ : unitInterval) (η : (Fin n → ℝ) → ℝ), (∃ L, LipschitzWith L η) →
      HasCompactSupport η → tsupport η ⊆ (Q' : Set (Fin n → ℝ)) →
      Integrable (fun z => η z.1 * ratioJ p hp t₀ z.2) P ∧
      IntegrableOn (fun x => η x * ratioEnergy p hp b v₁ v₂ cStar H₁ H₂ x)
        (Q' : Set (Fin n → ℝ)) ∧
      IntegrableOn (fun x => dot (ratioFluxJ p hp b v₁ v₂ cStar H₁ H₂ t₀ x)
        (WithLp.ofLp (smoothGradient η x))) (Q' : Set (Fin n → ℝ)) ∧
      (∫ z, η z.1 * ratioJ p hp t₀ z.2 ∂P) =
        (∫ x in (Q' : Set (Fin n → ℝ)), η x * ratioEnergy p hp b v₁ v₂ cStar H₁ H₂ x) +
        ∫ x in (Q' : Set (Fin n → ℝ)), dot (ratioFluxJ p hp b v₁ v₂ cStar H₁ H₂ t₀ x)
          (WithLp.ofLp (smoothGradient η x)) := by
  intro t₀ η hl hk hsupp
  obtain ⟨L, hlip⟩ := hl
  obtain ⟨hP, hband⟩ := limit_band hset hAE hm hpol hPi hs hv t₀ hlip.continuous hk hsupp
  have hJ := flux_integrable hset hm t₀ ⟨L, hlip⟩ hk hsupp
  have hi := (lem_integr Q p hp hpn b A E I hI mSeq vSeq v₁ v₂ H₁ H₂ Q' u₁ u₂ cStar
    hset hAE m hm hpol).2.1
  have he : IntegrableOn (fun x => η x * ratioEnergy p hp b v₁ v₂ cStar H₁ H₂ x)
      (Q' : Set (Fin n → ℝ)) := by
    exact (integrable_mul_of_tsupport (fun _ hK hQ => integrableOn_of_isCompact hi hK hQ)
      hlip.continuous hk hsupp).congr (Eventually.of_forall fun _ => mul_comm _ _)
  obtain ⟨ν, Λ, hν, hνΛ, hb, _, _, _, _, hA, _⟩ := id hAE
  obtain ⟨_, hr⟩ := lem_ratio_id p hp ν hν
  have hid (j : ℕ) := (hr hpn Q Λ hνΛ b A E I hI mSeq vSeq v₁ v₂ H₁ H₂ Q' u₁ u₂ cStar
    hset hb hA hAE m hm hpol).1 (s j) (s j).property t₀ η ⟨L, hlip⟩ hk hsupp
  have eLim := cutoff_limit (S := ratioS v₁ v₂ cStar) hs he (fun j => by
    refine (hid j).1.aestronglyMeasurable.congr (Eventually.of_forall fun x => ?_)
    dsimp only
    ring)
  have jLim := cutoff_limit (S := ratioS v₁ v₂ cStar) hs hJ
    (fun j => (hid j).2.1.aestronglyMeasurable)
  refine ⟨hP, he, hJ, tendsto_nhds_unique hband ((eLim.add jLim).congr ?_)⟩
  intro j
  refine Eq.trans ?_ (hid j).2.2.2
  congr 1
  apply integral_congr_ae
  exact Eventually.of_forall fun x => by ring

end PLaplace.Paper.ratiop

end
