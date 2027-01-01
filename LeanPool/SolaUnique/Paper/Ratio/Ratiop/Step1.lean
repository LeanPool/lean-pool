/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Paper.Ratio.Integr
public import LeanPool.SolaUnique.Paper.Ratio.Setup.BandEnergy
public import LeanPool.SolaUnique.Library.Common.Flux
public import LeanPool.SolaUnique.Paper.Intro.Assec.Exponents.Spec
public import LeanPool.SolaUnique.Library.Measure.VagueCompactness.Subsequence

/-! `ratiop#step1`. Compactness of the band measures. -/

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

private theorem energy_bounds {ν Λ : ℝ} {hν : 0 < ν} {hνΛ : ν < Λ}
    (hA : SatisfiesHomogeneity Q p hp hpn ν Λ hν hνΛ A) :
    ∀ᵐ x ∂volume.restrict (Q : Set (Fin n → ℝ)), ∀ z,
      ν * len z ^ p ≤ dot (A x z) z ∧ dot (A x z) z ≤ Λ * len z ^ p := by
  filter_upwards [hA] with x hx z
  obtain ⟨hl, h0, hu⟩ := hx z z 0 0 le_rfl
  rw [zero_smul, Real.zero_rpow (by linarith : p - 1 ≠ 0), zero_smul] at h0
  rw [h0, sub_zero, sub_zero] at hl hu
  rw [len_zero, add_zero] at hu
  refine ⟨hl, (le_abs_self _).trans ((abs_dot_le _ _).trans ?_)⟩
  apply (mul_le_mul_of_nonneg_right hu (len_nonneg z)).trans
  rw [mul_assoc Λ, mul_assoc Λ, ← Real.rpow_add_one' (len_nonneg z) (by linarith : p - 2 + 1 ≠ 0),
    ← Real.rpow_add_one' (len_nonneg z) (by linarith : p - 2 + 1 + 1 ≠ 0)]
  rw [show p - 2 + 1 + 1 = p by ring]

private theorem construct
    (hset : IsRatioSetting Q p hp hpn b I hI mSeq vSeq v₁ v₂ H₁ H₂ Q' u₁ u₂ cStar)
    (hAE : IsRecessionDecomposition Q p hp hpn b A E)
    {ν Λ : ℝ} {hν : 0 < ν} {hνΛ : ν < Λ}
    (hA : SatisfiesHomogeneity Q p hp hpn ν Λ hν hνΛ A) (N : Set.Ici (1 : ℝ)) :
    ∃ P : Measure (↥Q' × unitInterval),
      IsBandMeasure Q p hp hpn b I hI mSeq vSeq v₁ v₂ H₁ H₂ Q' u₁ u₂ cStar hset A E hAE N
        N.property P ∧
      ∀ K : Set (Fin n → ℝ), IsCompact K → K ⊆ (Q' : Set (Fin n → ℝ)) →
        P {z | (z.1 : Fin n → ℝ) ∈ K} ≤
          ENNReal.ofReal (Λ / N) *
            ∫⁻ x in K ∩ {x | ratioS v₁ v₂ cStar x < 2 * N},
              ENNReal.ofReal (ratioGradSum H₁ H₂ x ^ p) := by
  classical
  let D := ratioBand Q' v₁ v₂ cStar N N.property
  have hd : D ⊆ (Q' : Set (Fin n → ℝ)) := fun _ h => h.1
  rcases isEmpty_or_nonempty ↥Q' with he | hn
  · have hD : ratioBand Q' v₁ v₂ cStar N N.property = ∅ :=
      Set.eq_empty_of_forall_notMem fun x hx => he.false ⟨x, hd hx⟩
    exact ⟨0, ⟨inferInstance, by simp [hD], by simp [hD]⟩, by simp⟩
  let z₀ : Q' := Classical.choice hn
  have hΛ := hν.trans hνΛ
  have hN : 0 < (N : ℝ) := zero_lt_one.trans_le N.property
  let μ := volume.restrict D
  let W := fun x => dot (A x (H₁ x + H₂ x)) (H₁ x + H₂ x)
  let w := fun x => ENNReal.ofReal (W x)
  let F : (Fin n → ℝ) → ↥Q' := fun x => if h : x ∈ (Q' : Set (Fin n → ℝ)) then ⟨x, h⟩ else z₀
  let G : (Fin n → ℝ) → ↥Q' × unitInterval := fun x => (F x, Set.projIcc (0 : ℝ) 1 zero_le_one
      (ratioT v₁ v₂ cStar x))
  have hl : μ ≤ volume.restrict (Q' : Set (Fin n → ℝ)) := Measure.restrict_mono hd le_rfl
  have hq : (Q' : Set (Fin n → ℝ)) ⊆ Q := subset_closure.trans hset.closure_subset
  have hl' : μ ≤ volume.restrict (Q : Set (Fin n → ℝ)) :=
    Measure.restrict_mono (hd.trans hq) le_rfl
  have hmem := ae_mono hl (ae_restrict_mem Q'.isOpen.measurableSet)
  obtain ⟨hu, hv⟩ := hset.gradients (p-1) (by linarith) (sStar_spec n p hp hpn).1
  have hU := (hu.1 Q' hset.compact_closure hset.closure_subset).aemeasurable.mono_measure hl
  have hV := (hv.1 Q' hset.compact_closure hset.closure_subset).aemeasurable.mono_measure hl
  have hF : Measurable F :=
    Measurable.dite (f := fun x : Q' => x) measurable_id
      (g := fun _ => z₀) measurable_const Q'.isOpen.measurableSet
  have hG : AEMeasurable G μ :=
    hF.aemeasurable.prodMk (continuous_projIcc.measurable.comp_aemeasurable
      (hU.div (hU.add hV)))
  have hG' := hG.mono_ac (withDensity_absolutelyContinuous μ w)
  have hH : AEStronglyMeasurable (fun x => H₁ x + H₂ x) μ :=
    ((hu.2.1 Q' hset.compact_closure hset.closure_subset).aestronglyMeasurable.add
      (hv.2.1 Q' hset.compact_closure hset.closure_subset).aestronglyMeasurable).mono_measure hl
  have hw : AEMeasurable w μ := by
    obtain ⟨_, _, _, _, _, _, _, hc, _⟩ := hAE
    have ha := aestronglyMeasurable_comp_of_caratheodory
      (fun z => (hc.1 z).mono_measure hl') (ae_mono hl' hc.2) hH
    exact (continuous_dot.measurable.comp_aemeasurable
      (ha.aemeasurable.prodMk hH.aemeasurable)).ennreal_ofReal
  have hW : ∀ᵐ x ∂μ, 0 ≤ W x ∧ W x ≤ Λ * ratioGradSum H₁ H₂ x ^ p := by
    filter_upwards [ae_mono hl' (energy_bounds hA)] with x hx
    obtain ⟨ha, hb⟩ := hx (H₁ x + H₂ x)
    exact ⟨(mul_nonneg hν.le (Real.rpow_nonneg (len_nonneg _) _)).trans ha,
      hb.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (len_nonneg _)
        (len_add_le _ _) (by linarith)) hΛ.le)⟩
  let π := (μ.withDensity w).map G
  have bound (K : Set (Fin n → ℝ)) (hK : IsCompact K) :
      π {z | (z.1 : Fin n → ℝ) ∈ K} ≤ ENNReal.ofReal Λ *
        ∫⁻ x in K ∩ {x | ratioS v₁ v₂ cStar x < 2 * N},
          ENNReal.ofReal (ratioGradSum H₁ H₂ x ^ p) := by
    have hs : MeasurableSet {z : ↥Q' × unitInterval | (z.1 : Fin n → ℝ) ∈ K} :=
      hK.measurableSet.preimage (measurable_subtypeVal.comp measurable_fst)
    unfold π
    rw [Measure.map_apply_of_aemeasurable hG' hs]
    have he : G ⁻¹' {z | (z.1 : Fin n → ℝ) ∈ K} =ᵐ[μ.withDensity w] K := by
      filter_upwards [(withDensity_absolutelyContinuous μ w).ae_le hmem] with x hx
      change ((F x : Fin n → ℝ) ∈ K) ↔ (x ∈ K)
      simp only [F, dite_eq_left hx]
    rw [measure_congr he, withDensity_apply _ hK.measurableSet,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    have hle : μ.restrict K ≤
        volume.restrict (K ∩ {x | ratioS v₁ v₂ cStar x < 2 * N}) := by
      unfold μ
      rw [Measure.restrict_restrict hK.measurableSet]
      apply Measure.restrict_mono _ le_rfl
      exact fun _ h => ⟨h.1, h.2.2.2⟩
    apply le_trans _ (lintegral_mono' hle (le_refl _))
    apply lintegral_mono_ae
    filter_upwards [ae_mono Measure.restrict_le_self hW] with x hx
    rw [← ENNReal.ofReal_mul hΛ.le]
    exact ENNReal.ofReal_le_ofReal hx.2
  have : IsFiniteMeasureOnCompacts π := by
    constructor
    intro K hK
    let B := (fun z : ↥Q' × unitInterval => (z.1 : Fin n → ℝ)) '' K
    have hB : IsCompact B := hK.image (continuous_subtypeVal.comp continuous_fst)
    obtain ⟨C, hC⟩ := lem_setup.band_energy Q p hp hpn b I hI mSeq vSeq v₁ v₂ H₁ H₂
      Q' u₁ u₂ cStar hset B hB (by rintro _ ⟨z, _, rfl⟩; exact z.1.property)
    exact (measure_mono (show K ⊆ {z : ↥Q' × unitInterval | (z.1 : Fin n → ℝ) ∈ B} from
          fun z hz => ⟨z, hz, rfl⟩)).trans_lt
      ((bound B hB).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
        ((hC N N.property).trans_lt ENNReal.ofReal_lt_top)))
  have ht : ∀ᵐ x ∂μ, w x < ∞ := Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  have he (φ : C_c(↥Q' × unitInterval, ℝ)) :
      (fun x => (w x).toReal • (φ ∘ G) x) =ᵐ[μ] bandIntegrand Q' A v₁ v₂ cStar H₁ H₂ φ := by
    filter_upwards [hmem, hW] with x hx hwx
    simp only [w, ENNReal.toReal_ofReal hwx.1, smul_eq_mul, Function.comp_apply,
      G, F, bandIntegrand, dite_eq_left hx, W, ratioXi, ratioZeta, mul_comm]
  have := IsFiniteMeasureOnCompacts.smul π
    (c := ENNReal.ofReal (1 / (N : ℝ))) ENNReal.ofReal_ne_top
  refine ⟨ENNReal.ofReal (1 / (N : ℝ)) • π, ⟨inferInstance, ?_, ?_⟩, ?_⟩
  · intro φ
    have hi : Integrable φ π := φ.integrable
    exact ((integrable_withDensity_iff_integrable_smul₀' hw ht).mp
      (hi.comp_aemeasurable hG')).congr (he φ)
  · intro φ
    rw [integral_smul_measure, ENNReal.toReal_ofReal (by positivity), smul_eq_mul]
    unfold π
    rw [integral_map (f := ⇑φ) hG' φ.continuous.aestronglyMeasurable,
      integral_withDensity_eq_integral_toReal_smul₀ hw ht]
    exact congrArg _ (integral_congr_ae (he φ))
  · intro K hK _
    rw [smul_apply, smul_eq_mul, show Λ / (N : ℝ) = 1 / (N : ℝ) * Λ by ring,
      ENNReal.ofReal_mul (by positivity), mul_assoc]
    exact mul_le_mul_right (bound K hK) _

/-- `ratiop#step1`. Band measures exist. For every choice
of them, the energy bound controls their mass and gives vague subsequential compactness. -/
theorem step1
    (hset : IsRatioSetting Q p hp hpn b I hI mSeq vSeq v₁ v₂ H₁ H₂ Q' u₁ u₂ cStar)
    (hAE : IsRecessionDecomposition Q p hp hpn b A E)
    {ν Λ : ℝ} {hν : 0 < ν} {hνΛ : ν < Λ}
    (hA : SatisfiesHomogeneity Q p hp hpn ν Λ hν hνΛ A) :
    (∃ Pi : Set.Ici (1 : ℝ) → Measure (↥Q' × unitInterval),
      ∀ N : Set.Ici (1 : ℝ), IsBandMeasure Q p hp hpn b I hI mSeq vSeq v₁ v₂ H₁ H₂ Q' u₁ u₂
          cStar hset A E hAE
        N N.property (Pi N)) ∧
    ∀ Pi : Set.Ici (1 : ℝ) → Measure (↥Q' × unitInterval),
      (∀ N : Set.Ici (1 : ℝ), IsBandMeasure Q p hp hpn b I hI mSeq vSeq v₁ v₂ H₁ H₂ Q' u₁ u₂
          cStar hset A E hAE
        N N.property (Pi N)) →
      (∀ K : Set (Fin n → ℝ), IsCompact K → K ⊆ (Q' : Set (Fin n → ℝ)) →
        ∃ C : ℝ, ∀ N : Set.Ici (1 : ℝ),
          Pi N {z | (z.1 : Fin n → ℝ) ∈ K} ≤
            ENNReal.ofReal (Λ / N) *
              ∫⁻ x in K ∩ {x | ratioS v₁ v₂ cStar x < 2 * N},
                ENNReal.ofReal (ratioGradSum H₁ H₂ x ^ p) ∧
          ENNReal.ofReal (Λ / N) *
              (∫⁻ x in K ∩ {x | ratioS v₁ v₂ cStar x < 2 * N},
                ENNReal.ofReal (ratioGradSum H₁ H₂ x ^ p)) ≤ ENNReal.ofReal (Λ * C)) ∧
      ∀ s : ℕ → Set.Ici (1 : ℝ), Tendsto s atTop atTop →
        ∃ k : ℕ → ℕ, StrictMono k ∧ ∃ P : Measure (↥Q' × unitInterval),
          IsLocallyFiniteMeasure P ∧ ∀ φ : C_c(↥Q' × unitInterval, ℝ),
            Tendsto (fun j => ∫ z, φ z ∂Pi (s (k j))) atTop (𝓝 (∫ z, φ z ∂P)) := by
  choose π hπ hb using construct hset hAE hA
  refine ⟨⟨π, hπ⟩, ?_⟩
  intro Pi hPi
  have he : Pi = π := by
    funext N
    have hlf := (hPi N).locallyFinite
    have hlf' := (hπ N).locallyFinite
    exact Radon.pos_ext_cc fun φ => ((hPi N).action φ).trans ((hπ N).action φ).symm
  subst Pi
  have hΛ := hν.trans hνΛ
  constructor
  · intro K hK hq
    obtain ⟨C, hC⟩ := lem_setup.band_energy Q p hp hpn b I hI mSeq vSeq v₁ v₂ H₁ H₂
      Q' u₁ u₂ cStar hset K hK hq
    refine ⟨C, fun N => ⟨hb N K hK hq, ?_⟩⟩
    have hN : 0 < (N : ℝ) := zero_lt_one.trans_le N.property
    apply (mul_le_mul_right (hC N N.property) _).trans
    rw [← ENNReal.ofReal_mul (by positivity), show Λ / (N : ℝ) * (C * N) = Λ * C by field_simp]
  · intro s _
    have : ∀ j, IsLocallyFiniteMeasure (π (s j)) := fun j => (hπ _).locallyFinite
    have hcompact (K : Set (↥Q' × unitInterval)) (hK : IsCompact K) :
        ∃ M : NNReal, ∀ j, π (s j) K ≤ (M : ℝ≥0∞) := by
      let B := (fun z : ↥Q' × unitInterval => (z.1 : Fin n → ℝ)) '' K
      have hB : IsCompact B := hK.image (continuous_subtypeVal.comp continuous_fst)
      have hq : B ⊆ (Q' : Set (Fin n → ℝ)) := by rintro _ ⟨z, _, rfl⟩; exact z.1.property
      obtain ⟨C, hC⟩ := lem_setup.band_energy Q p hp hpn b I hI mSeq vSeq v₁ v₂ H₁ H₂
        Q' u₁ u₂ cStar hset B hB hq
      refine ⟨(Λ * C).toNNReal, fun j => ?_⟩
      have hN : 0 < (s j : ℝ) := zero_lt_one.trans_le (s j).property
      apply (measure_mono (show K ⊆ {z : ↥Q' × unitInterval | (z.1 : Fin n → ℝ) ∈ B} from
          fun z hz => ⟨z, hz, rfl⟩)).trans
      apply (hb (s j) B hB hq).trans
      apply (mul_le_mul_right (hC (s j) (s j).property) _).trans
      rw [← ENNReal.ofReal_mul (by positivity), show Λ / (s j : ℝ) * (C * s j) = Λ * C by
        field_simp]
      exact le_rfl
    obtain ⟨k, hk, P, hP, hv⟩ := Radon.K2_exists_subseq_pos (fun j => π (s j)) hcompact
    exact ⟨k, hk, P, inferInstance, hv⟩

end PLaplace.Paper.ratiop

end
