/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import LeanPool.FPPFluctuations.Curvature.Approach.Defs.Encounter
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Weights.IsIIDWeights
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.TimeConstant.IsTimeConstant
import LeanPool.FPPFluctuations.Curvature.Found.Sample.Laws
import LeanPool.FPPFluctuations.Curvature.Identity.Labels.Finw08
import LeanPool.FPPFluctuations.Curvature.Marks.Late.DiscardBounds
import LeanPool.FPPFluctuations.Curvature.Marks.Late.EncounterValue
import LeanPool.FPPFluctuations.Curvature.Marks.Late.Scales
import LeanPool.FPPFluctuations.Curvature.Marks.Late.Sites
import LeanPool.FPPFluctuations.Curvature.Identity.Tel.Measurable
import LeanPool.FPPFluctuations.Curvature.Identity.Attain.SiteMeasurable
import LeanPool.FPPFluctuations.Curvature.Marks.Repair.Asymptotic
import LeanPool.FPPFluctuations.Lattice.Scale

/-! Moments of the total mass on the retained sites (pl:4359–4369). -/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace FPPCurvature

open CurvatureVariance FPPLattice

private theorem mass_sum_le_card {α β : Type*} (S : Finset α) (T : Finset β)
    (e : α → β) (he : Function.Injective e) (f : α → ℝ) {M : ℝ} (hM : 0 ≤ M)
    (hf : ∀ a ∈ S, f a ≤ M) (hmem : ∀ a ∈ S, 0 < f a → e a ∈ T) :
    ∑ a ∈ S, f a ≤ M * T.card := by
  classical
  let S' := S.filter fun a => 0 < f a
  calc
    ∑ a ∈ S, f a ≤ ∑ a ∈ S, if a ∈ S' then M else 0 := by
      apply Finset.sum_le_sum
      intro a ha
      by_cases hp : 0 < f a
      · rw [ite_eq_left (Finset.mem_filter.mpr ⟨ha, hp⟩)]
        exact hf a ha
      · have h : a ∉ S' := fun h => hp (Finset.mem_filter.mp h).2
        rw [ite_eq_right h]
        exact le_of_not_gt hp
    _ = M * S'.card := by
      rw [← Finset.sum_filter]
      have h' : S.filter (fun a => a ∈ S') = S' := by
        ext a
        simp only [Finset.mem_filter]
        exact ⟨And.right, fun h => ⟨(Finset.mem_filter.mp h).1, h⟩⟩
      rw [h', Finset.sum_const, nsmul_eq_mul, mul_comm]
    _ ≤ M * T.card := by
      apply mul_le_mul_of_nonneg_left _ hM
      exact_mod_cast Finset.card_le_card_of_injOn e
        (fun a ha => hmem a (Finset.mem_filter.mp ha).1 (Finset.mem_filter.mp ha).2) he.injOn

private theorem mass_integral_moment_le {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
    [IsFiniteMeasure ν] {f c : Ω → ℝ} {M A : ℝ} (hM : 0 ≤ M)
    (hf : Measurable f) (hc : Integrable c ν) (hc₀ : ∀ ω, 0 ≤ c ω) (j : ℕ)
    (hf₀ : ∀ ω, 0 ≤ f ω) (hAll : ∀ᵐ ω ∂ν, f ω ≤ A)
    (G : Set Ω) (hG : MeasurableSet G) (hGood : ∀ᵐ ω ∂ν, ω ∈ G → f ω ^ j ≤ M * c ω) :
    Integrable (fun ω => f ω ^ j) ν ∧
      ∫ ω, f ω ^ j ∂ν ≤ M * (∫ ω, c ω ∂ν) + A ^ j * ν.real Gᶜ := by
  have hI : Integrable (fun ω => f ω ^ j) ν := by
    refine Integrable.of_bound (hf.pow_const j).aestronglyMeasurable (A ^ j) ?_
    filter_upwards [hAll] with ω hω
    simpa only [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (hf₀ ω) _)] using
      pow_le_pow_left₀ (hf₀ ω) hω j
  refine ⟨hI, ?_⟩
  let err := Gᶜ.indicator (fun _ : Ω => A ^ j)
  have he : Integrable err ν := (integrable_const _).indicator hG.compl
  have hb : ∀ᵐ ω ∂ν, f ω ^ j ≤ M * c ω + err ω := by
    filter_upwards [hAll, hGood] with ω hω hg
    by_cases hw : ω ∈ G
    · simpa only [err, Set.indicator_of_notMem (show ω ∉ Gᶜ from not_not_intro hw), add_zero]
        using hg hw
    · rw [show err ω = A ^ j from Set.indicator_of_mem hw _]
      exact (pow_le_pow_left₀ (hf₀ ω) hω j).trans (le_add_of_nonneg_left (mul_nonneg hM (hc₀ ω)))
  refine (integral_mono_ae hI ((hc.const_mul M).add he) hb).trans_eq ?_
  change ∫ x, M * c x + err x ∂ν = _
  rw [integral_add (hc.const_mul M) he, integral_const_mul]
  simp only [err, integral_indicator hG.compl, setIntegral_const, smul_eq_mul, mul_comm (ν.real Gᶜ)]

private theorem mass_encounter_moment {F : Measure ℝ≥0} [IsProbabilityMeasure F]
    {P : Measure (Config 1)} (hp : MeasurePreserving primaryField (sampleLaw F) P)
    (μ : PtNorm 1) (t : ℝ) (n L : ℕ) (i₀ i₁ : ℤ) (f g : Fin 2 → ℤ → EReal)
    (ps rs : ℝ) (j : ℕ) {M : ℝ} (hM : 0 ≤ M)
    (h : ∫⁻ ω, ((encounterSet μ t n L i₀ i₁ f g ps rs ω).card : ℝ≥0∞) ^ j ∂P ≤
      ENNReal.ofReal M) :
    Integrable (fun ω => ((encounterSet μ t n L i₀ i₁ f g ps rs (primaryField ω)).card : ℝ) ^ j)
      (sampleLaw F) ∧
    ∫ ω, ((encounterSet μ t n L i₀ i₁ f g ps rs (primaryField ω)).card : ℝ) ^ j ∂sampleLaw F ≤ M :=
      by
  classical
  have : IsProbabilityMeasure (sampleLaw F) := by unfold sampleLaw; infer_instance
  let E := encounterSet μ t n L i₀ i₁ f g ps rs
  have hm := late_measurable_encounterSet_card μ t n L i₀ i₁ f g ps rs
  have hmR : Measurable (fun ω => ((E ω).card : ℝ)) := by
    simpa only [ENNReal.toReal_natCast] using hm.ennreal_toReal
  let S := Finset.Icc i₀ i₁ ×ˢ Finset.Icc (-((n : ℤ) ^ 3)) ((n : ℤ) ^ 3)
  have hi : Integrable (fun ω => ((E (primaryField ω)).card : ℝ) ^ j) (sampleLaw F) := by
    refine Integrable.of_bound ((hmR.comp hp.measurable).pow_const j).aestronglyMeasurable
      ((S.card : ℝ) ^ j) (Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact pow_le_pow_left₀ (by positivity) (Nat.cast_le.mpr
      (Finset.card_le_card (Finset.filter_subset _ _))) j
  refine ⟨hi, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall (fun _ => by positivity))
    hi.aestronglyMeasurable]
  apply ENNReal.toReal_le_of_le_ofReal hM
  simp only [ENNReal.ofReal_pow (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
  rw [← hp.map_eq] at h
  exact (lintegral_map (hm.pow_const j) hp.measurable).symm.le.trans h

/-- The statement assumed as `h_siteLambda_pos_mem_encounterSet` in
`siteLambda_sum_moment_le_of_inputs`. -/
private abbrev SiteLambdaPosMemEncounterSetInput : Prop :=
    ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F] (_hU :
      UsefulLaw F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
    (μ : PtNorm 1) (_hμ : IsTimeConstant P μ)
    (h₀ : ℝ) (_hh₀ : 0 < h₀) (_hh₀' : h₀ < 1 / 10000) (B₀ : ℝ) (_hB₀ : 0 < B₀),
        ∃ A₀ : ℝ, 1 ≤ A₀ ∧ ∀ lam₁ υ : ℝ, 0 < lam₁ → lam₁ < 1 / 20 → 0 < υ → υ < lam₁ / 2 →
    ∀ D : ℝ, 0 < D → ∃ C : ℝ, 0 < C ∧ ∃ k₀ : ℕ,
      ∀ k : ℕ, k₀ ≤ k → ∀ t : ℝ, |t| ≤ 1 → ∀ x : ℝ, |x| ≤ 1 → ∀ pr : LayerProblem,
      pr.q = respTilt μ k t x →
      respLayers (h₀ / 100) k ≤ pr.m → pr.m < 2 * respLayers (h₀ / 100) k →
      (∀ J, (pr.grp J).Nonempty) →
      (∀ J, ∀ y ∈ pr.grp J, |(y : ℝ)| ≤ ((k : ℝ) ^ 20) ^ (h₀ / 20000) * scaleW μ ((k : ℝ) ^ 20) t) →
      (∀ y ∈ pr.grp .A, ∀ y' ∈ pr.grp .B,
        ((k : ℝ) ^ 20) ^ (-(h₀ / 20000)) * scaleW μ ((k : ℝ) ^ 20) t ≤ (y' : ℝ) - y) →
      (∀ J, ∀ y ∈ pr.grp J, 0 ≤ pr.price J y) → (∀ J, ∃ y ∈ pr.grp J, pr.price J y = 0) →
      ∃ G : Set RSample, MeasurableSet G ∧
        sampleLaw F Gᶜ ≤ ENNReal.ofReal (C * ((k : ℝ) ^ 20) ^ (-D)) ∧ ∀ ω ∈ G,
        ∀ o : Site, o.1 < pr.m → |((o.2 * (respShift μ k t) : ℤ) : ℝ)| ≤ ((k : ℝ) ^ 20) ^ 3 / 2 →
          2 * ((k ^ 20 : ℕ) : ℝ) ^ (1 - lam₁ + υ) ≤ ((o.1 * k ^ 19 : ℕ) : ℝ) →
          2 * ((k ^ 20 : ℕ) : ℝ) ^ (1 - lam₁ + υ) ≤ (((pr.m - o.1) * k ^ 19 : ℕ) : ℝ) →
          0 < siteLambda μ t (k ^ 19) (respShift μ k t) (k ^ 20) pr (lagWindow μ t B₀ (k ^ 20) (k ^
            19)) ω o →
          ((o.1 : ℤ), o.2) ∈ encounterSet μ t (k ^ 20) (k ^ 19) 0 pr.m (problemInitPrice μ t pr)
            (problemFinalPrice μ t pr) (Real.log ((k ^ 20 : ℕ) : ℝ) ^ A₀)
            (2 * ((k ^ 20 : ℕ) : ℝ) ^ (1 - lam₁ + υ)) (primaryField ω)

/-- The statement assumed as `h_ae_existsUnique_isLexOptimal` in
`siteLambda_sum_moment_le_of_inputs`. -/
private abbrev AeExistsUniqueIsLexOptimalInput : Prop :=
    ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F] (_hU : UsefulLaw
      F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
    (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
        ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → ∀ t : ℝ, |t| ≤ 1 → ∀ x : ℝ, |x| ≤ 1 → ∀ pr : LayerProblem,
      pr.q = respTilt μ k t x → 1 ≤ pr.m → (∀ J, (pr.grp J).Nonempty) →
      ∀ᵐ ω ∂sampleLaw F, ∀ J : Cls,
        (∃! W : FullWalk ((k ^ 19)) pr.m, IsLexOptimal μ t ((k ^ 19)) pr J ω W) ∧
        levelMin μ t ((k ^ 19)) pr J (primaryField ω) ≠ ⊥ ∧
        levelMin μ t ((k ^ 19)) pr J (primaryField ω) ≠ ⊤

/-- The statement assumed as `h_encounterSet_moment_le_of_useful` in
`siteLambda_sum_moment_le_of_inputs`. -/
private abbrev EncounterSetMomentLeOfUsefulInput : Prop :=
    ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (_hU : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
    (μ : PtNorm 1) (_hμ : IsTimeConstant P μ) (lam₁ υ A₀ : ℝ) (_hlam₁ : 0 < lam₁) (_hlam₁' : lam₁ <
      1 / 20)
    (_hυ : 0 < υ) (_hυ' : υ < lam₁ / 2) (_hA₀ : 1 ≤ A₀),
        ∀ j : ℕ, 1 ≤ j → ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k →
      ∀ t : ℝ, |t| ≤ 5 / 4 → ∀ i₀ i₁ : ℤ, i₀ < i₁ →
      ((((i₁ - i₀) * (k ^ 19 : ℕ) : ℤ)) : ℝ) ≤ 3 * ((k ^ 20 : ℕ) : ℝ) ^ (1.01 : ℝ) →
      ∀ f g : Fin 2 → ℤ → EReal,
      (∀ J, ∀ᵐ ω ∂P, layeredValue μ t (k ^ 19) i₀ i₁ (f J) (g J) ω ≠ ⊤ ∧
        layeredValue μ t (k ^ 19) i₀ i₁ (f J) (g J) ω ≠ ⊥) →
      ∫⁻ ω, ((encounterSet μ t (k ^ 20) (k ^ 19) i₀ i₁ f g
          (Real.log ((k ^ 20 : ℕ) : ℝ) ^ A₀) (2 * ((k ^ 20 : ℕ) : ℝ) ^ (1 - lam₁ + υ)) ω).card :
            ℝ≥0∞) ^ j ∂P ≤
        ENNReal.ofReal (C * ((k ^ 20 : ℕ) : ℝ) ^ ε)

/-- The conclusion of `siteLambda_sum_moment_le_of_inputs`. -/
private abbrev SiteLambdaSumMomentLeOfInputsConclusion (F : Measure ℝ≥0) (μ : PtNorm 1)
    (h₀ : ℝ) (B₀ : ℝ) : Prop :=
    ∀ j : ℕ, 1 ≤ j → ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∃ k₀ : ℕ,
      ∀ k : ℕ, k₀ ≤ k → ∀ t : ℝ, |t| ≤ 1 → ∀ x : ℝ, |x| ≤ 1 → ∀ pr : LayerProblem,
      pr.q = respTilt μ k t x →
      respLayers (h₀ / 100) k ≤ pr.m → pr.m < 2 * respLayers (h₀ / 100) k →
      (∀ J, (pr.grp J).Nonempty) →
      (∀ J, ∀ y ∈ pr.grp J, |(y : ℝ)| ≤ ((k : ℝ) ^ 20) ^ (h₀ / 20000) * scaleW μ ((k : ℝ) ^ 20) t) →
      (∀ y ∈ pr.grp .A, ∀ y' ∈ pr.grp .B,
        ((k : ℝ) ^ 20) ^ (-(h₀ / 20000)) * scaleW μ ((k : ℝ) ^ 20) t ≤ (y' : ℝ) - y) →
      (∀ J, ∀ y ∈ pr.grp J, 0 ≤ pr.price J y) → (∀ J, ∃ y ∈ pr.grp J, pr.price J y = 0) →
      Integrable (fun ω => (∑ o ∈ siteSet h₀ (k ^ 20) (k ^ 19) (respShift μ k t) pr.m, siteLambda μ
        t (k ^ 19) (respShift μ k t) (k ^ 20) pr (lagWindow μ t B₀ (k ^ 20) (k ^ 19)) ω o) ^ j)
        (sampleLaw F) ∧
      ∫ ω, (∑ o ∈ siteSet h₀ (k ^ 20) (k ^ 19) (respShift μ k t) pr.m, siteLambda μ t (k ^ 19)
        (respShift μ k t) (k ^ 20) pr (lagWindow μ t B₀ (k ^ 20) (k ^ 19)) ω o) ^ j ∂sampleLaw F ≤
        C * ((k : ℝ) ^ 20) ^ ε

/-- The proof of `siteLambda_sum_moment_le_of_inputs`, stated with names for its long hypotheses
and its conclusion. -/
private theorem siteLambda_sum_moment_le_of_inputs_core
    (h_siteLambda_pos_mem_encounterSet : SiteLambdaPosMemEncounterSetInput)
    (h_ae_existsUnique_isLexOptimal : AeExistsUniqueIsLexOptimalInput)
    (h_encounterSet_moment_le_of_useful : EncounterSetMomentLeOfUsefulInput) (F : Measure ℝ≥0)
    [IsProbabilityMeasure F] (hU : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (hP : IsIIDWeights P F) (μ : PtNorm 1) (hμ : IsTimeConstant P μ) (h₀ : ℝ) (hh₀ : 0 < h₀)
    (hh₀' : h₀ < 1 / 10000) (B₀ : ℝ) (hB₀ : 0 < B₀) :
    SiteLambdaSumMomentLeOfInputsConclusion F μ h₀ B₀ := by
  unfold SiteLambdaSumMomentLeOfInputsConclusion
  classical
  have : IsProbabilityMeasure (sampleLaw F) := by unfold sampleLaw; infer_instance
  let lam := h₀ / 8
  let υ := h₀ / 32
  have hlam : 0 < lam := by dsimp [lam]; positivity
  have hlam' : lam < 1 / 20 := by dsimp [lam]; linarith
  have hυ : 0 < υ := by dsimp [υ]; positivity
  have hυ' : υ < lam / 2 := by dsimp [υ, lam]; linarith
  obtain ⟨ku, hu⟩ := h_ae_existsUnique_isLexOptimal F hU P hP μ hμ
  obtain ⟨kp, hp⟩ := one_add_lagWindow_sq_div_le F hU P hP μ hμ
  obtain ⟨km, hmUpper⟩ := late_respLayers_upper (show 0 < h₀ / 100 by positivity)
  obtain ⟨A₀, hA₀, henc⟩ :=
    h_siteLambda_pos_mem_encounterSet F hU P hP μ hμ h₀ hh₀ hh₀' B₀ hB₀
  intro j hj ε hε
  let η := min (ε / (2 * j)) (1 / 2)
  have hη : 0 < η := lt_min (by positivity) (by norm_num)
  have hηJ : η * j ≤ ε / 2 := by
    have hjR : (0 : ℝ) < j := by exact_mod_cast (show 0 < j by omega)
    have h := mul_le_mul_of_nonneg_right (min_le_left (ε / (2 * (j : ℝ))) (1 / 2)) hjR.le
    change η * j ≤ _ at h
    convert h using 1
    field_simp
  have hη' : η ≤ 1 / 2 := min_le_right _ _
  let D : ℝ := 2 * j + 1
  obtain ⟨Ce, hCe, ke, he⟩ := henc lam υ hlam hlam' hυ hυ' D (by dsimp [D]; positivity)
  obtain ⟨Cc, hCc, kc, hc⟩ := h_encounterSet_moment_le_of_useful F hU P hP μ hμ lam υ A₀
    hlam hlam' hυ hυ' hA₀ j hj (ε / 2) (by positivity)
  obtain ⟨kg, hg⟩ := repair_eventually_pow_nat (p := 20) (by decide)
    (repair_eventually_log_rpow_le (2 * B₀) hη (c := 1) zero_lt_one)
  obtain ⟨kr, hr⟩ := repair_eventually_pow_nat (p := 20) (by decide)
    ((tendsto_rpow_atTop (show 0 < (1 - h₀ / 16) - (1 - lam + υ) by
      dsimp [lam, υ]; linarith)).eventually_ge_atTop (2 : ℝ))
  have hscaleExp : 0 < 1 - (1 - lam + υ) := by
    dsimp [lam, υ]
    linarith
  obtain ⟨ks, hs⟩ := repair_eventually_pow_nat (p := 20) (by decide)
    ((tendsto_rpow_atTop hscaleExp).eventually_ge_atTop (4 : ℝ))
  let k₀ := max 2 (max ku (max kp (max km (max ke (max kc (max kg (max kr ks)))))))
  refine ⟨9 ^ j * Cc + 27 ^ j * Ce, by positivity, k₀, ?_⟩
  intro k hk t ht x hx pr hq hm hm' hgrp hstart hsep hprice hzero
  simp only [k₀, max_le_iff] at hk
  obtain ⟨hk₂, hku, hkp, hkm, hke, hkc, hkg, hkr, hks⟩ := hk
  let ζ := h₀ / 100
  let L := k ^ 19
  let n := (k : ℝ) ^ 20
  let N := (pr.m : ℝ) * L
  let d := respShift μ k t
  let b := lagWindow μ t B₀ (k ^ 20) L
  let R := 2 * n ^ (1 - lam + υ)
  have hk₁ : 1 ≤ k := by omega
  have hL : (1 : ℝ) ≤ L := by
    dsimp [L]
    exact_mod_cast one_le_pow₀ hk₁ (n := 19)
  have hn : 1 ≤ n := one_le_pow₀ (by exact_mod_cast hk₁)
  have hn₀ := zero_lt_one.trans_le hn
  have hζ : 0 ≤ ζ := by dsimp [ζ]; positivity
  have hm₁ : 1 ≤ pr.m := hk₁.trans ((late_respLayers_large hk₁ hζ).trans hm)
  have ht' : |t| ≤ 5 / 4 := ht.trans (by norm_num)
  have hb : 0 ≤ b := by
    dsimp only [b, lagWindow]
    rw [Nat.cast_pow]
    exact mul_nonneg (Real.rpow_nonneg (Real.log_nonneg hn) _)
      (FPPLattice.Provider.scaleR_spec μ (zero_lt_one.trans_le hL) t).1.le
  let M := 9 * n ^ η
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hper : 1 + 4 * b ^ 2 / d ≤ M := by
    refine (hp k hkp t ht' B₀ hB₀.le).trans ?_
    exact mul_le_mul_of_nonneg_left (by simpa only [one_mul] using hg k hkg) (by norm_num)
  have hζmax : 1 + ζ ≤ (1.01 : ℝ) := by dsimp [ζ]; linarith
  have hNup : N ≤ 3 * n ^ (1.01 : ℝ) := by
    have h₁ : N ≤ 2 * (respLayers ζ k : ℝ) * (k : ℝ) ^ 19 := by
      rw [show N = (pr.m : ℝ) * (k : ℝ) ^ 19 by simp only [N, L, Nat.cast_pow]]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hm'.le) (by positivity)
    exact h₁.trans ((hmUpper k hkm).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hn hζmax) (by norm_num)))
  have hNlo : n ≤ N := by
    calc
      n ≤ n ^ (1 + ζ) := by
        exact (Real.rpow_one n).symm.le.trans (Real.rpow_le_rpow_of_exponent_le
          hn (by dsimp [ζ]; linarith))
      _ ≤ (respLayers ζ k : ℝ) * (k : ℝ) ^ 19 := late_respLayers_lower hk₁ ζ
      _ ≤ N := by
        simpa only [N, L, Nat.cast_pow] using mul_le_mul_of_nonneg_right
          (Nat.cast_le.mpr hm) (show 0 ≤ (k : ℝ) ^ 19 by positivity)
  have hRleft : R ≤ n ^ (1 - h₀ / 16) := by
    have h := mul_le_mul_of_nonneg_right (hr k hkr) (Real.rpow_nonneg hn₀.le (1 - lam + υ))
    rwa [← Real.rpow_add hn₀, sub_add_cancel] at h
  have hRright : R ≤ N / 2 := by
    have h := mul_le_mul_of_nonneg_right (hs k hks) (Real.rpow_nonneg hn₀.le (1 - lam + υ))
    rw [← Real.rpow_add hn₀, sub_add_cancel, Real.rpow_one] at h
    dsimp only [R]
    linarith only [h, hNlo]
  let S := siteSet h₀ (k ^ 20) L d pr.m
  let mass := fun ω o => siteLambda μ t L d (k ^ 20) pr b ω o
  let total := fun ω => ∑ o ∈ S, mass ω o
  let E := encounterSet μ t (k ^ 20) L 0 pr.m (problemInitPrice μ t pr)
    (problemFinalPrice μ t pr) (Real.log n ^ A₀) R
  let cnt := fun ω : RSample => ((E (primaryField ω)).card : ℝ) ^ j
  have hlex := hu k hku t ht x hx pr hq hm₁ hgrp
  let hpres := measurePreserving_primaryField F hP
  have hN' : ((((pr.m : ℤ) - 0) * (k ^ 19 : ℕ) : ℤ) : ℝ) ≤ 3 * ((k ^ 20 : ℕ) : ℝ) ^ (1.01 : ℝ) := by
    simpa only [sub_zero, Int.cast_mul, Int.cast_natCast, Int.cast_pow, Nat.cast_pow, N, L,
      n] using hNup
  have hc' := hc k hkc t ht' 0 pr.m (by exact_mod_cast (show 0 < pr.m by omega)) hN'
    (problemInitPrice μ t pr) (problemFinalPrice μ t pr)
    (late_ae_classValue_finite F P hpres μ t L pr hlex)
  have hcnt : Integrable cnt (sampleLaw F) ∧ ∫ ω, cnt ω ∂sampleLaw F ≤ Cc * n ^ (ε / 2) :=
    mass_encounter_moment hpres μ t (k ^ 20) L 0 pr.m (problemInitPrice μ t pr)
      (problemFinalPrice μ t pr) (Real.log n ^ A₀) R j (by positivity)
      (by simpa only [R, n, Nat.cast_pow] using hc')
  obtain ⟨G, hG, htail, hGenc⟩ := he k hke t ht x hx pr hq hm hm' hgrp hstart hsep hprice hzero
  have htime (o : Site) (ho : o ∈ S) : o.1 < pr.m ∧ n ^ (1 - h₀ / 16) ≤ (o.1 : ℝ) * L ∧
      (o.1 : ℝ) * L < N / 2 ∧ |((o.2 * (d : ℤ) : ℤ) : ℝ)| ≤ n ^ 3 / 2 := by
    have h := Finset.mem_filter.mp ho
    exact ⟨Finset.mem_range.mp (Finset.mem_product.mp h.1).1,
      by simpa only [Nat.cast_pow, Int.cast_mul, Int.cast_natCast, n, N] using h.2⟩
  have hnon (ω : RSample) (o : Site) : 0 ≤ mass ω o :=
    late_siteLambda_nonneg μ t L d (k ^ 20) pr b hb ω o
  have hGood : ∀ᵐ ω ∂sampleLaw F, ω ∈ G → total ω ^ j ≤ M ^ j * cnt ω := by
    filter_upwards [hlex] with ω hw hω
    have hsum : total ω ≤ M * (E (primaryField ω)).card := by
      apply mass_sum_le_card S (E (primaryField ω)) (fun o => ((o.1 : ℤ), o.2))
      · intro a a' hh
        exact Prod.ext (Int.natCast_inj.mp (congrArg Prod.fst hh)) (congrArg (Prod.snd : ℤ × ℤ →
          ℤ) hh)
      · exact hM
      · intro o _
        exact (late_siteLambda_le_of_unique μ t L d (k ^ 20) pr b hb ω (hw .A).1 o).trans hper
      · intro o ho hpos
        obtain ⟨hi, hleft, hmid, hheight⟩ := htime o ho
        have hright : N / 2 ≤ (((pr.m - o.1) * L : ℕ) : ℝ) := by
          rw [Nat.cast_mul, Nat.cast_sub hi.le, sub_mul]
          dsimp only [N] at *
          linarith only [hmid]
        simpa only [E, R, n, Nat.cast_pow] using hGenc ω hω o hi hheight
          (by simpa only [R, n, L, Nat.cast_pow, Nat.cast_mul] using hRleft.trans hleft)
          (by simpa only [R, n, Nat.cast_pow] using hRright.trans hright) hpos
    rw [← mul_pow]
    exact pow_le_pow_left₀ (Finset.sum_nonneg fun o _ => hnon ω o) hsum j
  have hAll : ∀ᵐ ω ∂sampleLaw F, total ω ≤ 27 * n ^ 2 := by
    filter_upwards [hlex] with ω hw
    have h := late_sum_siteLambda_le_layers μ t L d (k ^ 20) pr b hb ω (hw .A).1 S
      (Finset.range pr.m) (fun o ho => Finset.mem_range.mpr (htime o ho).1)
    rw [Finset.card_range] at h
    have hmN : (pr.m : ℝ) ≤ N := le_mul_of_one_le_right (by positivity) hL
    refine h.trans ((mul_le_mul_of_nonneg_left hper (by positivity)).trans ?_)
    dsimp only [M]
    calc
      (pr.m : ℝ) * (9 * n ^ η) ≤ (3 * n ^ (1.01 : ℝ)) * (9 * n ^ η) :=
        mul_le_mul_of_nonneg_right (hmN.trans hNup) (by positivity)
      _ = 27 * n ^ (1.01 + η) := by
        rw [mul_mul_mul_comm, ← Real.rpow_add hn₀]
        norm_num
      _ ≤ _ := by
        rw [← Real.rpow_natCast n 2]
        exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hn (by linarith)) (by
          norm_num)
  have hmeas : Measurable total := Finset.measurable_sum _ fun o _ =>
    (measurable_siteX μ t L d (k ^ 20) pr b o).2.add (measurable_siteY μ t L d pr o)
  obtain ⟨hI, hbound⟩ := mass_integral_moment_le (pow_nonneg hM j)
    hmeas hcnt.1 (fun _ => by positivity) j
    (fun ω => Finset.sum_nonneg fun o _ => hnon ω o) hAll G hG hGood
  refine ⟨hI, hbound.trans ?_⟩
  have htail' : (sampleLaw F).real Gᶜ ≤ Ce * n ^ (-D) :=
    ENNReal.toReal_le_of_le_ofReal (by positivity) htail
  have h₁ : M ^ j * (∫ ω, cnt ω ∂sampleLaw F) ≤ (9 ^ j * Cc) * n ^ ε := by
    refine (mul_le_mul_of_nonneg_left hcnt.2 (pow_nonneg hM j)).trans ?_
    dsimp only [M]
    rw [mul_pow, ← Real.rpow_natCast (n ^ η) j, ← Real.rpow_mul hn₀.le,
      mul_mul_mul_comm, ← Real.rpow_add hn₀]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hn (by linarith only [hηJ]))
      (by positivity)
  have h₂ : (27 * n ^ 2) ^ j * (sampleLaw F).real Gᶜ ≤ (27 ^ j * Ce) * n ^ ε := by
    refine (mul_le_mul_of_nonneg_left htail' (by positivity)).trans ?_
    rw [mul_pow, ← Real.rpow_natCast n 2, ← Real.rpow_natCast (n ^ (↑(2 : ℕ) : ℝ)) j,
      ← Real.rpow_mul hn₀.le,
      mul_mul_mul_comm, ← Real.rpow_add hn₀]
    apply mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hn ?_) (by positivity)
    dsimp [D]
    norm_num
    linarith only [hε]
  rw [add_mul]
  exact add_le_add h₁ h₂

/-- **m:mass** (pl:4366–4369), conditional on the published encounter and attainment inputs. -/
theorem siteLambda_sum_moment_le_of_inputs
    (h_siteLambda_pos_mem_encounterSet : ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F] (_hU :
      UsefulLaw F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
    (μ : PtNorm 1) (_hμ : IsTimeConstant P μ)
    (h₀ : ℝ) (_hh₀ : 0 < h₀) (_hh₀' : h₀ < 1 / 10000) (B₀ : ℝ) (_hB₀ : 0 < B₀),
        ∃ A₀ : ℝ, 1 ≤ A₀ ∧ ∀ lam₁ υ : ℝ, 0 < lam₁ → lam₁ < 1 / 20 → 0 < υ → υ < lam₁ / 2 →
    ∀ D : ℝ, 0 < D → ∃ C : ℝ, 0 < C ∧ ∃ k₀ : ℕ,
      ∀ k : ℕ, k₀ ≤ k → ∀ t : ℝ, |t| ≤ 1 → ∀ x : ℝ, |x| ≤ 1 → ∀ pr : LayerProblem,
      pr.q = respTilt μ k t x →
      respLayers (h₀ / 100) k ≤ pr.m → pr.m < 2 * respLayers (h₀ / 100) k →
      (∀ J, (pr.grp J).Nonempty) →
      (∀ J, ∀ y ∈ pr.grp J, |(y : ℝ)| ≤ ((k : ℝ) ^ 20) ^ (h₀ / 20000) * scaleW μ ((k : ℝ) ^ 20) t) →
      (∀ y ∈ pr.grp .A, ∀ y' ∈ pr.grp .B,
        ((k : ℝ) ^ 20) ^ (-(h₀ / 20000)) * scaleW μ ((k : ℝ) ^ 20) t ≤ (y' : ℝ) - y) →
      (∀ J, ∀ y ∈ pr.grp J, 0 ≤ pr.price J y) → (∀ J, ∃ y ∈ pr.grp J, pr.price J y = 0) →
      ∃ G : Set RSample, MeasurableSet G ∧
        sampleLaw F Gᶜ ≤ ENNReal.ofReal (C * ((k : ℝ) ^ 20) ^ (-D)) ∧ ∀ ω ∈ G,
        ∀ o : Site, o.1 < pr.m → |((o.2 * (respShift μ k t) : ℤ) : ℝ)| ≤ ((k : ℝ) ^ 20) ^ 3 / 2 →
          2 * ((k ^ 20 : ℕ) : ℝ) ^ (1 - lam₁ + υ) ≤ ((o.1 * k ^ 19 : ℕ) : ℝ) →
          2 * ((k ^ 20 : ℕ) : ℝ) ^ (1 - lam₁ + υ) ≤ (((pr.m - o.1) * k ^ 19 : ℕ) : ℝ) →
          0 < siteLambda μ t (k ^ 19) (respShift μ k t) (k ^ 20) pr (lagWindow μ t B₀ (k ^ 20) (k ^
            19)) ω o →
          ((o.1 : ℤ), o.2) ∈ encounterSet μ t (k ^ 20) (k ^ 19) 0 pr.m (problemInitPrice μ t pr)
            (problemFinalPrice μ t pr) (Real.log ((k ^ 20 : ℕ) : ℝ) ^ A₀)
            (2 * ((k ^ 20 : ℕ) : ℝ) ^ (1 - lam₁ + υ)) (primaryField ω))
    (h_ae_existsUnique_isLexOptimal : ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F] (_hU : UsefulLaw
      F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
    (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
        ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → ∀ t : ℝ, |t| ≤ 1 → ∀ x : ℝ, |x| ≤ 1 → ∀ pr : LayerProblem,
      pr.q = respTilt μ k t x → 1 ≤ pr.m → (∀ J, (pr.grp J).Nonempty) →
      ∀ᵐ ω ∂sampleLaw F, ∀ J : Cls,
        (∃! W : FullWalk ((k ^ 19)) pr.m, IsLexOptimal μ t ((k ^ 19)) pr J ω W) ∧
        levelMin μ t ((k ^ 19)) pr J (primaryField ω) ≠ ⊥ ∧
        levelMin μ t ((k ^ 19)) pr J (primaryField ω) ≠ ⊤)
    (h_encounterSet_moment_le_of_useful : ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (_hU : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
    (μ : PtNorm 1) (_hμ : IsTimeConstant P μ) (lam₁ υ A₀ : ℝ) (_hlam₁ : 0 < lam₁) (_hlam₁' : lam₁ <
      1 / 20)
    (_hυ : 0 < υ) (_hυ' : υ < lam₁ / 2) (_hA₀ : 1 ≤ A₀),
        ∀ j : ℕ, 1 ≤ j → ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k →
      ∀ t : ℝ, |t| ≤ 5 / 4 → ∀ i₀ i₁ : ℤ, i₀ < i₁ →
      ((((i₁ - i₀) * (k ^ 19 : ℕ) : ℤ)) : ℝ) ≤ 3 * ((k ^ 20 : ℕ) : ℝ) ^ (1.01 : ℝ) →
      ∀ f g : Fin 2 → ℤ → EReal,
      (∀ J, ∀ᵐ ω ∂P, layeredValue μ t (k ^ 19) i₀ i₁ (f J) (g J) ω ≠ ⊤ ∧
        layeredValue μ t (k ^ 19) i₀ i₁ (f J) (g J) ω ≠ ⊥) →
      ∫⁻ ω, ((encounterSet μ t (k ^ 20) (k ^ 19) i₀ i₁ f g
          (Real.log ((k ^ 20 : ℕ) : ℝ) ^ A₀) (2 * ((k ^ 20 : ℕ) : ℝ) ^ (1 - lam₁ + υ)) ω).card :
            ℝ≥0∞) ^ j ∂P ≤
        ENNReal.ofReal (C * ((k ^ 20 : ℕ) : ℝ) ^ ε))
    (F : Measure ℝ≥0) [IsProbabilityMeasure F] (hU : UsefulLaw F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ)
    (h₀ : ℝ) (hh₀ : 0 < h₀) (hh₀' : h₀ < 1 / 10000) (B₀ : ℝ) (hB₀ : 0 < B₀) :
    ∀ j : ℕ, 1 ≤ j → ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∃ k₀ : ℕ,
      ∀ k : ℕ, k₀ ≤ k → ∀ t : ℝ, |t| ≤ 1 → ∀ x : ℝ, |x| ≤ 1 → ∀ pr : LayerProblem,
      pr.q = respTilt μ k t x →
      respLayers (h₀ / 100) k ≤ pr.m → pr.m < 2 * respLayers (h₀ / 100) k →
      (∀ J, (pr.grp J).Nonempty) →
      (∀ J, ∀ y ∈ pr.grp J, |(y : ℝ)| ≤ ((k : ℝ) ^ 20) ^ (h₀ / 20000) * scaleW μ ((k : ℝ) ^ 20) t) →
      (∀ y ∈ pr.grp .A, ∀ y' ∈ pr.grp .B,
        ((k : ℝ) ^ 20) ^ (-(h₀ / 20000)) * scaleW μ ((k : ℝ) ^ 20) t ≤ (y' : ℝ) - y) →
      (∀ J, ∀ y ∈ pr.grp J, 0 ≤ pr.price J y) → (∀ J, ∃ y ∈ pr.grp J, pr.price J y = 0) →
      Integrable (fun ω => (∑ o ∈ siteSet h₀ (k ^ 20) (k ^ 19) (respShift μ k t) pr.m, siteLambda μ
        t (k ^ 19) (respShift μ k t) (k ^ 20) pr (lagWindow μ t B₀ (k ^ 20) (k ^ 19)) ω o) ^ j)
        (sampleLaw F) ∧
      ∫ ω, (∑ o ∈ siteSet h₀ (k ^ 20) (k ^ 19) (respShift μ k t) pr.m, siteLambda μ t (k ^ 19)
        (respShift μ k t) (k ^ 20) pr (lagWindow μ t B₀ (k ^ 20) (k ^ 19)) ω o) ^ j ∂sampleLaw F ≤
        C * ((k : ℝ) ^ 20) ^ ε :=
  siteLambda_sum_moment_le_of_inputs_core h_siteLambda_pos_mem_encounterSet
    h_ae_existsUnique_isLexOptimal h_encounterSet_moment_le_of_useful F hU P hP μ hμ h₀ hh₀ hh₀'
    B₀ hB₀

/-- **i:mass** (pl:3528), the first moment of the retained mass. -/
theorem mass_bound_of_useful_of_inputs
    (h_siteLambda_pos_mem_encounterSet : ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F] (_hU :
      UsefulLaw F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
    (μ : PtNorm 1) (_hμ : IsTimeConstant P μ)
    (h₀ : ℝ) (_hh₀ : 0 < h₀) (_hh₀' : h₀ < 1 / 10000) (B₀ : ℝ) (_hB₀ : 0 < B₀),
        ∃ A₀ : ℝ, 1 ≤ A₀ ∧ ∀ lam₁ υ : ℝ, 0 < lam₁ → lam₁ < 1 / 20 → 0 < υ → υ < lam₁ / 2 →
    ∀ D : ℝ, 0 < D → ∃ C : ℝ, 0 < C ∧ ∃ k₀ : ℕ,
      ∀ k : ℕ, k₀ ≤ k → ∀ t : ℝ, |t| ≤ 1 → ∀ x : ℝ, |x| ≤ 1 → ∀ pr : LayerProblem,
      pr.q = respTilt μ k t x →
      respLayers (h₀ / 100) k ≤ pr.m → pr.m < 2 * respLayers (h₀ / 100) k →
      (∀ J, (pr.grp J).Nonempty) →
      (∀ J, ∀ y ∈ pr.grp J, |(y : ℝ)| ≤ ((k : ℝ) ^ 20) ^ (h₀ / 20000) * scaleW μ ((k : ℝ) ^ 20) t) →
      (∀ y ∈ pr.grp .A, ∀ y' ∈ pr.grp .B,
        ((k : ℝ) ^ 20) ^ (-(h₀ / 20000)) * scaleW μ ((k : ℝ) ^ 20) t ≤ (y' : ℝ) - y) →
      (∀ J, ∀ y ∈ pr.grp J, 0 ≤ pr.price J y) → (∀ J, ∃ y ∈ pr.grp J, pr.price J y = 0) →
      ∃ G : Set RSample, MeasurableSet G ∧
        sampleLaw F Gᶜ ≤ ENNReal.ofReal (C * ((k : ℝ) ^ 20) ^ (-D)) ∧ ∀ ω ∈ G,
        ∀ o : Site, o.1 < pr.m → |((o.2 * (respShift μ k t) : ℤ) : ℝ)| ≤ ((k : ℝ) ^ 20) ^ 3 / 2 →
          2 * ((k ^ 20 : ℕ) : ℝ) ^ (1 - lam₁ + υ) ≤ ((o.1 * k ^ 19 : ℕ) : ℝ) →
          2 * ((k ^ 20 : ℕ) : ℝ) ^ (1 - lam₁ + υ) ≤ (((pr.m - o.1) * k ^ 19 : ℕ) : ℝ) →
          0 < siteLambda μ t (k ^ 19) (respShift μ k t) (k ^ 20) pr (lagWindow μ t B₀ (k ^ 20) (k ^
            19)) ω o →
          ((o.1 : ℤ), o.2) ∈ encounterSet μ t (k ^ 20) (k ^ 19) 0 pr.m (problemInitPrice μ t pr)
            (problemFinalPrice μ t pr) (Real.log ((k ^ 20 : ℕ) : ℝ) ^ A₀)
            (2 * ((k ^ 20 : ℕ) : ℝ) ^ (1 - lam₁ + υ)) (primaryField ω))
    (h_ae_existsUnique_isLexOptimal : ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F] (_hU : UsefulLaw
      F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
    (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
        ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → ∀ t : ℝ, |t| ≤ 1 → ∀ x : ℝ, |x| ≤ 1 → ∀ pr : LayerProblem,
      pr.q = respTilt μ k t x → 1 ≤ pr.m → (∀ J, (pr.grp J).Nonempty) →
      ∀ᵐ ω ∂sampleLaw F, ∀ J : Cls,
        (∃! W : FullWalk ((k ^ 19)) pr.m, IsLexOptimal μ t ((k ^ 19)) pr J ω W) ∧
        levelMin μ t ((k ^ 19)) pr J (primaryField ω) ≠ ⊥ ∧
        levelMin μ t ((k ^ 19)) pr J (primaryField ω) ≠ ⊤)
    (h_encounterSet_moment_le_of_useful : ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (_hU : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
    (μ : PtNorm 1) (_hμ : IsTimeConstant P μ) (lam₁ υ A₀ : ℝ) (_hlam₁ : 0 < lam₁) (_hlam₁' : lam₁ <
      1 / 20)
    (_hυ : 0 < υ) (_hυ' : υ < lam₁ / 2) (_hA₀ : 1 ≤ A₀),
        ∀ j : ℕ, 1 ≤ j → ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k →
      ∀ t : ℝ, |t| ≤ 5 / 4 → ∀ i₀ i₁ : ℤ, i₀ < i₁ →
      ((((i₁ - i₀) * (k ^ 19 : ℕ) : ℤ)) : ℝ) ≤ 3 * ((k ^ 20 : ℕ) : ℝ) ^ (1.01 : ℝ) →
      ∀ f g : Fin 2 → ℤ → EReal,
      (∀ J, ∀ᵐ ω ∂P, layeredValue μ t (k ^ 19) i₀ i₁ (f J) (g J) ω ≠ ⊤ ∧
        layeredValue μ t (k ^ 19) i₀ i₁ (f J) (g J) ω ≠ ⊥) →
      ∫⁻ ω, ((encounterSet μ t (k ^ 20) (k ^ 19) i₀ i₁ f g
          (Real.log ((k ^ 20 : ℕ) : ℝ) ^ A₀) (2 * ((k ^ 20 : ℕ) : ℝ) ^ (1 - lam₁ + υ)) ω).card :
            ℝ≥0∞) ^ j ∂P ≤
        ENNReal.ofReal (C * ((k ^ 20 : ℕ) : ℝ) ^ ε))
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hU : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ) :
    ∃ h₁ : ℝ, 0 < h₁ ∧ ∀ h₀ : ℝ, 0 < h₀ → h₀ < h₁ → ∃ B₁ : ℝ, ∀ B₀ : ℝ, B₁ ≤ B₀ →
      ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → ∀ t : ℝ, |t| ≤ 1 → ∀ x : ℝ,
        |x| ≤ 1 → ∀ pr : LayerProblem,
      pr.q = respTilt μ k t x →
      respLayers (h₀ / 100) k ≤ pr.m → pr.m < 2 * respLayers (h₀ / 100) k →
      (∀ J, (pr.grp J).Nonempty) →
      (∀ J, ∀ y ∈ pr.grp J, |(y : ℝ)| ≤ ((k : ℝ) ^ 20) ^ (h₀ / 20000) * scaleW μ ((k : ℝ) ^ 20) t) →
      (∀ y ∈ pr.grp .A, ∀ y' ∈ pr.grp .B,
        ((k : ℝ) ^ 20) ^ (-(h₀ / 20000)) * scaleW μ ((k : ℝ) ^ 20) t ≤ (y' : ℝ) - y) →
      (∀ J, ∀ y ∈ pr.grp J, 0 ≤ pr.price J y) → (∀ J, ∃ y ∈ pr.grp J, pr.price J y = 0) →
      (∀ o ∈ siteSet h₀ (k ^ 20) (k ^ 19) (respShift μ k t) pr.m,
        Integrable (fun ω => siteLambda μ t (k ^ 19) (respShift μ k t) (k ^ 20) pr (lagWindow μ t
          B₀ (k ^ 20) (k ^ 19)) ω o) (sampleLaw F)) ∧
      ∑ o ∈ siteSet h₀ (k ^ 20) (k ^ 19) (respShift μ k t) pr.m,
          ∫ ω, siteLambda μ t (k ^ 19) (respShift μ k t) (k ^ 20) pr (lagWindow μ t B₀ (k ^ 20) (k
            ^ 19)) ω o ∂sampleLaw F ≤
        C * ((k : ℝ) ^ 20) ^ ε := by
  obtain ⟨ku, hu⟩ := h_ae_existsUnique_isLexOptimal F hU P hP μ hμ
  refine ⟨1 / 10000, by norm_num, fun h₀ hh₀ hh₀' => ⟨1, fun B₀ hB ε hε => ?_⟩⟩
  obtain ⟨C, hC, km, hmom⟩ := siteLambda_sum_moment_le_of_inputs
    h_siteLambda_pos_mem_encounterSet h_ae_existsUnique_isLexOptimal
      h_encounterSet_moment_le_of_useful
    F hU P hP μ hμ h₀ hh₀ hh₀' B₀ (zero_lt_one.trans_le hB) 1 le_rfl ε hε
  refine ⟨C, hC, max 2 (max ku km), ?_⟩
  intro k hk t ht x hx pr hq hm hm' hgrp hstart hsep hprice hzero
  have hk₂ : 2 ≤ k := (le_max_left _ _).trans hk
  have hku := (le_max_left ku km).trans ((le_max_right 2 _).trans hk)
  have hkm := (le_max_right ku km).trans ((le_max_right 2 _).trans hk)
  have hm₁ : 1 ≤ pr.m := (show 1 ≤ k by omega).trans
    ((late_respLayers_large (show 1 ≤ k by omega) (by positivity)).trans hm)
  have hlex := hu k hku t ht x hx pr hq hm₁ hgrp
  have hkR : 1 ≤ (k : ℝ) := by exact_mod_cast (show 1 ≤ k by omega)
  have hL : 0 < ((k ^ 19 : ℕ) : ℝ) := by
    exact_mod_cast (Nat.pow_pos (show 0 < k by omega) (n := 19))
  have hb : 0 ≤ lagWindow μ t B₀ (k ^ 20) (k ^ 19) := by
    rw [lagWindow, Nat.cast_pow]
    exact mul_nonneg (Real.rpow_nonneg (Real.log_nonneg (one_le_pow₀ hkR)) _)
      (FPPLattice.Provider.scaleR_spec μ hL t).1.le
  have hi := late_integrable_siteLambda F μ t (k ^ 19) (respShift μ k t) (k ^ 20) pr _ hb
    (hlex.mono (fun ω hw => (hw .A).1))
  refine ⟨fun o _ => hi o, ?_⟩
  rw [← integral_finsetSum _ (fun o _ => hi o)]
  simpa only [pow_one] using (hmom k hkm t ht x hx pr hq hm hm' hgrp hstart hsep hprice hzero).2

end FPPCurvature
