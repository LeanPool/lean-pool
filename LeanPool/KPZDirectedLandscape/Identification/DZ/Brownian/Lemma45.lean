/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.Identification.DZ.Brownian.Lemma45Large

/-! # [DZ, Lemma 4.5]: conditioned non-crossing of two independent Brownian motions

Dauvergne–Zhang, arXiv:2412.13032, Lemma 4.5. There is `δ > 0` such that for all `D > 1` and
`0 < ε < 1` with `D < ε^{-1/4}`, independent drifted Brownian motions `X, Y` (common diffusion
`v`, drifts in `[-D, D]`) and every `Y`-measurable event `E` with `P[E] > ε^100`,

`P[X(x) < Y(x) + ε for all x ∈ [0, 1] | E] < ε^δ`.

The statement is given in the multiplicative form `P[A ∩ E] < ε^δ P[E]` (which is the conditional
statement since `P[E] > 0`), and in conditional-measure form for measurable `Y`.

Proof: for small `ε` the dyadic estimate `lemma45_dyadic_bound` gives `C κ^m` with
`2^{-(m+1)} < ε ≤ 2^{-m}`, which is below `ε^δ` once `m` is large; for the remaining `ε`, bounded
away from `0`, `lemma45_large_bound` gives a uniform `1 - c`. The paper's stochastic-domination
Claim is not needed: its uses are replaced by the Lyapunov bounds of `DyadicChain`. -/

public section

open MeasureTheory ProbabilityTheory Set Real
open scoped ENNReal NNReal

namespace KPZIdentification.DZ.Brownian

open KPZDirectedLandscape.Brownian

private theorem lemma45_half_rpow_ge {s : ℝ} (hs : 0 ≤ s) : 1 - s ≤ (1 / 2 : ℝ) ^ s := by
  rw [Real.rpow_def_of_pos (by norm_num)]
  have h1 : log (1 / 2 : ℝ) = -log 2 := by rw [one_div, Real.log_inv]
  have h2 : log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith
  have h3 := add_one_le_exp (log (1 / 2 : ℝ) * s)
  rw [h1] at h3 ⊢
  nlinarith

private theorem lemma45_pow_rpow (n : ℕ) (δ : ℝ) :
    ((1 / 2 : ℝ) ^ n) ^ δ = (1 / 2 : ℝ) ^ ((n : ℝ) * δ) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]

/-- Transfer of a product-space bound to independent random paths. -/
private theorem lemma45_transfer {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X Y : Ω → C(ℝ, ℝ)} {μ ν : Measure C(ℝ, ℝ)}
    [IsProbabilityMeasure ν] (hX : HasLaw X μ P) (hY : HasLaw Y ν P) (hind : IndepFun X Y P)
    {M0 : Set C(ℝ, ℝ)} (hM0 : MeasurableSet M0) {A : Set Ω} {T : Set (C(ℝ, ℝ) × C(ℝ, ℝ))}
    (hT : MeasurableSet T) (hAT : ∀ ω ∈ A, (X ω, Y ω) ∈ T) {b : ℝ} (hb : 0 ≤ b)
    (hbound : (μ.prod ν) (T ∩ univ ×ˢ M0) ≤ ENNReal.ofReal b * ν M0) :
    P.real (A ∩ Y ⁻¹' M0) ≤ b * P.real (Y ⁻¹' M0) := by
  have hXm := hX.aemeasurable
  have hYm := hY.aemeasurable
  have hmap : P.map (fun ω => (X ω, Y ω)) = μ.prod ν := by
    rw [(indepFun_iff_map_prod_eq_prod_map_map hXm hYm).1 hind, hX.map_eq, hY.map_eq]
  have hTM : MeasurableSet (T ∩ univ ×ˢ M0) := hT.inter (MeasurableSet.univ.prod hM0)
  have h1 : P ((fun ω => (X ω, Y ω)) ⁻¹' (T ∩ univ ×ˢ M0)) = (μ.prod ν) (T ∩ univ ×ˢ M0) := by
    rw [← hmap, Measure.map_apply_of_aemeasurable (hXm.prodMk hYm) hTM]
  have h2 : P (Y ⁻¹' M0) = ν M0 := by
    rw [← hY.map_eq, Measure.map_apply_of_aemeasurable hYm hM0]
  calc P.real (A ∩ Y ⁻¹' M0) ≤ P.real ((fun ω => (X ω, Y ω)) ⁻¹' (T ∩ univ ×ˢ M0)) :=
        measureReal_mono fun ω hω => ⟨hAT ω hω.1, mem_univ _, hω.2⟩
    _ = ((μ.prod ν) (T ∩ univ ×ˢ M0)).toReal := by rw [measureReal_def, h1]
    _ ≤ (ENNReal.ofReal b * ν M0).toReal :=
        ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top ν M0))
          hbound
    _ = b * P.real (Y ⁻¹' M0) := by
        rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hb, measureReal_def, h2]

/-- **[DZ, Lemma 4.5]**, multiplicative form `P[A ∩ E] < ε^δ P[E]`. -/
theorem dz_lemma_4_5 {v : ℝ≥0} (hv : 0 < v) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (X Y : Ω → C(ℝ, ℝ)) (aX aY D ε : ℝ) (E : Set Ω),
      1 < D → 0 < ε → ε < 1 → D < ε ^ (-(1 / 4 : ℝ)) → |aX| ≤ D → |aY| ≤ D →
      HasLaw X (brownianLaw v aX : Measure C(ℝ, ℝ)) P →
      HasLaw Y (brownianLaw v aY : Measure C(ℝ, ℝ)) P →
      IndepFun X Y P →
      MeasurableSet[MeasurableSpace.comap Y inferInstance] E →
      ε ^ 100 < P.real E →
      P.real ({ω | ∀ x ∈ Icc (0 : ℝ) 1, X ω x < Y ω x + ε} ∩ E) < ε ^ δ * P.real E := by
  obtain ⟨C, κ, hC, hκ0, hκ1, hdy⟩ := lemma45_dyadic_bound hv
  set c0 : ℝ := (1 + κ) / 2 with hc0_def
  have hc0κ : κ < c0 := by rw [hc0_def]; linarith
  have hc0 : 0 < c0 := by linarith
  obtain ⟨m0, hm0⟩ := exists_pow_lt_of_lt_one (show 0 < c0 / (C + 1) by positivity)
    (show κ / c0 < 1 by rw [div_lt_one hc0]; exact hc0κ)
  -- Small `ε`: `C κ^m < c0^(m+1)` for `m ≥ m0`.
  have hsmall : ∀ m : ℕ, m0 ≤ m → C * κ ^ m < c0 ^ (m + 1) := by
    intro m hm
    have h1 : (κ / c0) ^ m ≤ (κ / c0) ^ m0 :=
      pow_le_pow_of_le_one (by positivity) (by rw [div_le_one hc0]; exact hc0κ.le) hm
    have h2 : (C + 1) * (κ / c0) ^ m < c0 := by
      rw [lt_div_iff₀ (by positivity)] at hm0
      nlinarith
    have h3 : κ ^ m = (κ / c0) ^ m * c0 ^ m := by
      rw [div_pow]
      field_simp
    have h4 : 0 ≤ (κ / c0) ^ m := by positivity
    have h5 : 0 < c0 ^ m := by positivity
    rw [h3, pow_succ]
    nlinarith
  -- Bounded-away `ε`.
  obtain ⟨c, hc, hc1, hlarge⟩ := lemma45_large_bound hv (D0 := 2 ^ m0)
    (η := (1 / 2) ^ (100 * m0)) (by positivity) (by positivity)
    (pow_le_one₀ (by norm_num) (by norm_num))
  set δ1 : ℝ := (1 - κ) / 2 with hδ1_def
  set δ2 : ℝ := c / (m0 + 1) with hδ2_def
  have hδ1 : 0 < δ1 := by rw [hδ1_def]; linarith
  have hδ2 : 0 < δ2 := by positivity
  refine ⟨min δ1 δ2, lt_min hδ1 hδ2, ?_⟩
  intro Ω _ P _ X Y aX aY D ε E hD hε hε1 hDε hX hY hXlaw hYlaw hind hE hPE
  obtain ⟨M0, hM0, rfl⟩ := MeasurableSpace.measurableSet_comap.1 hE
  set A : Set Ω := {ω | ∀ x ∈ Icc (0 : ℝ) 1, X ω x < Y ω x + ε} with hA_def
  have hPE0 : 0 < P.real (Y ⁻¹' M0) := lt_of_le_of_lt (by positivity) hPE
  have hεδ : ε ^ δ1 ≤ ε ^ min δ1 δ2 :=
    Real.rpow_le_rpow_of_exponent_ge hε hε1.le (min_le_left _ _)
  have hεδ2 : ε ^ δ2 ≤ ε ^ min δ1 δ2 :=
    Real.rpow_le_rpow_of_exponent_ge hε hε1.le (min_le_right _ _)
  -- The dyadic scale of `ε`.
  obtain ⟨m, hm1, hm2⟩ := exists_nat_pow_near (one_le_one_div hε hε1.le) (by norm_num : (1 : ℝ) < 2)
  have hhalf : ∀ n : ℕ, (1 / 2 : ℝ) ^ n * 2 ^ n = 1 := fun n => by rw [← mul_pow]; norm_num
  have hεm : ε ≤ (1 / 2) ^ m := by
    rw [le_div_iff₀ hε] at hm1
    have := hhalf m
    nlinarith [pow_pos (by norm_num : (0 : ℝ) < 1 / 2) m]
  have hεm' : (1 / 2) ^ (m + 1) < ε := by
    rw [div_lt_iff₀ hε] at hm2
    have := hhalf (m + 1)
    nlinarith [pow_pos (by norm_num : (0 : ℝ) < 1 / 2) (m + 1)]
  have hD4 : D ^ 4 < 1 / ε := by
    have h := pow_lt_pow_left₀ hDε (by linarith) (by norm_num : (4 : ℕ) ≠ 0)
    have e : (ε ^ (-(1 / 4 : ℝ))) ^ (4 : ℕ) = 1 / ε := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hε.le, show (-(1 / 4 : ℝ)) * ((4 : ℕ) : ℝ) = -1 by
        norm_num, Real.rpow_neg_one, one_div]
    rwa [e] at h
  have hD24 : D ^ 2 ≤ D ^ 4 := pow_le_pow_right₀ hD.le (by norm_num)
  have hDD4 : D ≤ D ^ 4 := le_self_pow₀ hD.le (by norm_num)
  have hνeq : (brownianLaw v aY : Measure C(ℝ, ℝ)) M0 = P (Y ⁻¹' M0) := by
    rw [← hYlaw.map_eq, Measure.map_apply_of_aemeasurable hYlaw.aemeasurable hM0]
  have hlow : ∀ η : ℝ, η ≤ ε ^ 100 →
      ENNReal.ofReal η ≤ (brownianLaw v aY : Measure C(ℝ, ℝ)) M0 := by
    intro η hη
    rw [hνeq, ← ENNReal.ofReal_toReal (measure_ne_top P _), ← measureReal_def]
    exact ENNReal.ofReal_le_ofReal (hη.trans hPE.le)
  have hmeas1 : Measurable fun p : C(ℝ, ℝ) × C(ℝ, ℝ) => p.1 := measurable_fst
  rcases le_or_gt m0 m with hm | hm
  · -- Small `ε`: dyadic estimate.
    have hη : (1 / 2 : ℝ) ^ (100 * (m + 1)) ≤ ε ^ 100 := by
      rw [mul_comm, pow_mul]
      exact pow_le_pow_left₀ (by positivity) hεm'.le 100
    have hb := hdy aX aY D ε m M0 hM0 (by linarith) hε hεm
      (by linarith [hm2]) hX hY (hlow _ hη)
    set T : Set (C(ℝ, ℝ) × C(ℝ, ℝ)) := {p | ∀ i ∈ Finset.Icc (m + 1) (2 * m),
      p.1 (dyadicTime i) < p.2 (dyadicTime i) + ε} with hT_def
    have hT : MeasurableSet T := by
      have : T = ⋂ i ∈ Finset.Icc (m + 1) (2 * m),
          {p : C(ℝ, ℝ) × C(ℝ, ℝ) | p.1 (dyadicTime i) < p.2 (dyadicTime i) + ε} := by
        ext p
        simp only [hT_def, mem_ofPred_eq, mem_iInter]
      rw [this]
      exact Finset.measurableSet_biInter _ fun i _ => measurableSet_lt
        ((continuous_eval_const _).measurable.comp measurable_fst)
        (((continuous_eval_const _).measurable.comp measurable_snd).add_const _)
    have hAT : ∀ ω ∈ A, (X ω, Y ω) ∈ T := by
      intro ω hω i _
      refine hω _ ⟨NNReal.coe_nonneg _, ?_⟩
      rw [coe_dyadicTime]
      exact pow_le_one₀ (by norm_num) (by norm_num)
    have htr := lemma45_transfer hXlaw hYlaw hind hM0 hT hAT
      (by have := pow_nonneg hκ0 m; positivity) hb
    have hc0δ : c0 ≤ (1 / 2 : ℝ) ^ δ1 := by
      have := lemma45_half_rpow_ge hδ1.le
      rw [hc0_def, hδ1_def] at *
      linarith
    have hpow : c0 ^ (m + 1) ≤ ε ^ δ1 := by
      calc c0 ^ (m + 1) ≤ ((1 / 2 : ℝ) ^ δ1) ^ (m + 1) := pow_le_pow_left₀ hc0.le hc0δ _
        _ = ((1 / 2 : ℝ) ^ (m + 1)) ^ δ1 := by
            rw [lemma45_pow_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), mul_comm]
        _ ≤ ε ^ δ1 := Real.rpow_le_rpow (by positivity) hεm'.le hδ1.le
    calc P.real (A ∩ Y ⁻¹' M0) ≤ C * κ ^ m * P.real (Y ⁻¹' M0) := htr
      _ < c0 ^ (m + 1) * P.real (Y ⁻¹' M0) := mul_lt_mul_of_pos_right (hsmall m hm) hPE0
      _ ≤ ε ^ min δ1 δ2 * P.real (Y ⁻¹' M0) :=
          mul_le_mul_of_nonneg_right (hpow.trans hεδ) hPE0.le
  · -- Bounded-away `ε`.
    have hε0 : (1 / 2 : ℝ) ^ m0 < ε :=
      lt_of_le_of_lt (pow_le_pow_of_le_one (by norm_num) (by norm_num) hm) hεm'
    have hη : (1 / 2 : ℝ) ^ (100 * m0) ≤ ε ^ 100 := by
      rw [mul_comm, pow_mul]
      exact pow_le_pow_left₀ (by positivity) hε0.le 100
    have hD0 : D ≤ 2 ^ m0 := by
      have : (2 : ℝ) ^ (m + 1) ≤ 2 ^ m0 := pow_le_pow_right₀ (by norm_num) hm
      linarith
    have hb := hlarge aX aY M0 hM0 (hX.trans hD0) (hY.trans hD0) (hlow _ hη)
    have hT : MeasurableSet {p : C(ℝ, ℝ) × C(ℝ, ℝ) | p.1 1 < p.2 1 + 1} :=
      measurableSet_lt ((continuous_eval_const _).measurable.comp measurable_fst)
        (((continuous_eval_const _).measurable.comp measurable_snd).add_const _)
    have hAT : ∀ ω ∈ A, (X ω, Y ω) ∈ {p : C(ℝ, ℝ) × C(ℝ, ℝ) | p.1 1 < p.2 1 + 1} := by
      intro ω hω
      have := hω 1 ⟨zero_le_one, le_rfl⟩
      change X ω 1 < Y ω 1 + 1
      linarith
    have htr := lemma45_transfer hXlaw hYlaw hind hM0 hT hAT (by linarith) hb
    have hpow : 1 - c < ε ^ δ2 := by
      have hm0δ : (m0 : ℝ) * δ2 < c := by
        rw [hδ2_def, mul_div_assoc', div_lt_iff₀ (by positivity)]
        nlinarith
      calc 1 - c < 1 - (m0 : ℝ) * δ2 := by linarith
        _ ≤ (1 / 2 : ℝ) ^ ((m0 : ℝ) * δ2) := lemma45_half_rpow_ge (by positivity)
        _ = ((1 / 2 : ℝ) ^ m0) ^ δ2 := (lemma45_pow_rpow m0 δ2).symm
        _ ≤ ε ^ δ2 := Real.rpow_le_rpow (by positivity) hε0.le hδ2.le
    calc P.real (A ∩ Y ⁻¹' M0) ≤ (1 - c) * P.real (Y ⁻¹' M0) := htr
      _ < ε ^ δ2 * P.real (Y ⁻¹' M0) := mul_lt_mul_of_pos_right hpow hPE0
      _ ≤ ε ^ min δ1 δ2 * P.real (Y ⁻¹' M0) := mul_le_mul_of_nonneg_right hεδ2 hPE0.le

/-- **[DZ, Lemma 4.5]**, conditional form `P[A | E] < ε^δ`, for a measurable `Y`. -/
theorem dz_lemma_4_5_cond {v : ℝ≥0} (hv : 0 < v) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (X Y : Ω → C(ℝ, ℝ)) (aX aY D ε : ℝ) (E : Set Ω),
      1 < D → 0 < ε → ε < 1 → D < ε ^ (-(1 / 4 : ℝ)) → |aX| ≤ D → |aY| ≤ D →
      HasLaw X (brownianLaw v aX : Measure C(ℝ, ℝ)) P →
      HasLaw Y (brownianLaw v aY : Measure C(ℝ, ℝ)) P → Measurable Y →
      IndepFun X Y P →
      MeasurableSet[MeasurableSpace.comap Y inferInstance] E →
      ε ^ 100 < P.real E →
      (P[|E]).real {ω | ∀ x ∈ Icc (0 : ℝ) 1, X ω x < Y ω x + ε} < ε ^ δ := by
  obtain ⟨δ, hδ, h⟩ := dz_lemma_4_5 hv
  refine ⟨δ, hδ, ?_⟩
  intro Ω _ P _ X Y aX aY D ε E hD hε hε1 hDε hX hY hXl hYl hYm hind hE hPE
  have hEm : MeasurableSet E := hYm.comap_le _ hE
  have hb := h P X Y aX aY D ε E hD hε hε1 hDε hX hY hXl hYl hind hE hPE
  have hPE0 : 0 < P.real E := lt_of_le_of_lt (by positivity) hPE
  rw [measureReal_def, cond_apply hEm, ENNReal.toReal_mul, ENNReal.toReal_inv, ← measureReal_def,
    ← measureReal_def, inter_comm, inv_mul_lt_iff₀ hPE0, mul_comm]
  exact hb

end KPZIdentification.DZ.Brownian
