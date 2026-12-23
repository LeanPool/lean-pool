/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Library.Testing.ReachableReplacement.TruncationData.TruncationLimits

/-!
# Sobolev gain and flux tails

A Sobolev gain yields decay of large-value sets. Bounds over dyadic bands
then give uniform flux control on the tails.
-/

public section

open MeasureTheory Filter Topology
open scoped ContDiff

namespace PLaplace.Testing

variable {n : ℕ}

/-! ### A Sobolev gain on `W^{1,p}_0(Ω)` (Gagliardo–Nirenberg–Sobolev) -/

/-- The operator norm of a linear form on `ℝⁿ` (sup norm) is at most `n` times the Euclidean
length of its coordinate vector. -/
theorem RR4_opNorm_le (L : (Fin n → ℝ) →L[ℝ] ℝ) :
    ‖L‖ ≤ n * ‖(EuclideanSpace.equiv (Fin n) ℝ).symm (fun i => L (Pi.single i 1))‖ := by
  set c := (EuclideanSpace.equiv (Fin n) ℝ).symm (fun i => L (Pi.single i 1)) with hcdef
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun h => ?_
  have hc : ∀ i, |L (Pi.single i 1)| ≤ ‖c‖ := fun i =>
    (le_of_eq (Real.norm_eq_abs _).symm).trans (PiLp.norm_apply_le c i)
  have hh : ∀ i, |h i| ≤ ‖h‖ := fun i =>
    (le_of_eq (Real.norm_eq_abs _).symm).trans (norm_le_pi_norm h i)
  have hsum : L h = ∑ i, h i * L (Pi.single i 1) := by
    conv_lhs => rw [pi_eq_sum_univ' h]
    simp [map_sum, map_smul, smul_eq_mul]
  rw [hsum, Real.norm_eq_abs]
  calc |∑ i, h i * L (Pi.single i 1)| ≤ ∑ i, |h i * L (Pi.single i 1)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin n, ‖h‖ * ‖c‖ := Finset.sum_le_sum fun i _ => by
        rw [abs_mul]
        exact mul_le_mul (hh i) (hc i) (abs_nonneg _) (norm_nonneg _)
    _ = n * ‖c‖ * ‖h‖ := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring

/-- Sobolev on tests: there is an exponent `s > p` with `‖φ‖_s ≤ C ‖∇φ‖_p` for every smooth
test `φ` with support in the bounded `Ω` (Mathlib's GNS inequality at an exponent `r ≤ p`,
`r < n`, and Hölder on `Ω`). -/
theorem RR4_sobolev_test {Ω : TopologicalSpace.Opens (Fin n → ℝ)}
    (hΩ : Bornology.IsBounded (Ω : Set (Fin n → ℝ))) (hn : 2 ≤ n) {p : ℝ} (hp : 1 < p)
    (hpn : p ≤ (n : ℝ)) :
    ∃ (s : NNReal) (C : ENNReal), p < s ∧ C ≠ ⊤ ∧ ∀ φ : (Fin n → ℝ) → ℝ, ContDiff ℝ ∞ φ →
      HasCompactSupport φ → tsupport φ ⊆ (Ω : Set (Fin n → ℝ)) →
      eLpNorm φ (s : ENNReal) (volume.restrict (Ω : Set (Fin n → ℝ))) ≤
        C * eLpNorm (RR4_D φ) (ENNReal.ofReal p) (volume.restrict (Ω : Set (Fin n → ℝ))) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hp0 : 0 < p := by linarith
  set A : ℝ := min 1 (p⁻¹ + (2 * (n : ℝ))⁻¹) with hA
  have hpinv : p⁻¹ < 1 := inv_lt_one_of_one_lt₀ hp
  have hA0 : 0 < A := lt_min one_pos (by positivity)
  have hA1 : A ≤ 1 := min_le_left _ _
  have hAp : p⁻¹ ≤ A := le_min hpinv.le (le_add_of_nonneg_right (by positivity))
  have hAn : (n : ℝ)⁻¹ < A := by
    refine lt_min (inv_lt_one_of_one_lt₀ (by linarith)) ?_
    have h2 : (n : ℝ)⁻¹ = (2 * (n : ℝ))⁻¹ + (2 * (n : ℝ))⁻¹ := by field_simp; ring
    have h3 : (2 * (n : ℝ))⁻¹ < p⁻¹ := by
      rw [inv_lt_inv₀ (by positivity) hp0]
      linarith
    linarith
  have hAs : A - (n : ℝ)⁻¹ < p⁻¹ := by
    have : A ≤ p⁻¹ + (2 * (n : ℝ))⁻¹ := min_le_right _ _
    have h3 : (2 * (n : ℝ))⁻¹ < (n : ℝ)⁻¹ := by
      rw [inv_lt_inv₀ (by positivity) hn0]
      linarith
    linarith
  let r : NNReal := ⟨A⁻¹, (inv_pos.2 hA0).le⟩
  let s : NNReal := ⟨(A - (n : ℝ)⁻¹)⁻¹, (inv_pos.2 (by linarith)).le⟩
  have hr : (r : ℝ) = A⁻¹ := rfl
  have hs : (s : ℝ) = (A - (n : ℝ)⁻¹)⁻¹ := rfl
  have hr1 : 1 ≤ r := by
    rw [← NNReal.coe_le_coe, hr, NNReal.coe_one]
    exact one_le_inv₀ hA0 |>.2 hA1
  have hfin : Module.finrank ℝ (Fin n → ℝ) = n := Module.finrank_fin_fun ℝ
  have hrn : r < Module.finrank ℝ (Fin n → ℝ) := by
    rw [hfin, ← NNReal.coe_lt_coe, hr, NNReal.coe_natCast]
    rw [inv_lt_comm₀ hA0 hn0]
    exact hAn
  have hrs : (r : ℝ)⁻¹ - (Module.finrank ℝ (Fin n → ℝ) : ℝ)⁻¹ ≤ (s : ℝ)⁻¹ := by
    rw [hfin, hr, hs, inv_inv, inv_inv]
  have hrp : (r : ℝ) ≤ p := by
    rw [hr]
    exact (inv_le_comm₀ hA0 hp0).2 hAp
  have hps : p < s := by
    rw [hs, lt_inv_comm₀ hp0 (by linarith)]
    exact hAs
  -- the constants
  set Cg := eLpNormLESNormFDerivOfLeConst ℝ (volume : Measure (Fin n → ℝ))
    (Ω : Set (Fin n → ℝ)) r s with hCg
  set V := (volume.restrict (Ω : Set (Fin n → ℝ))) Set.univ with hV
  have hVt : V ≠ ⊤ := by
    rw [hV, Measure.restrict_apply_univ]
    exact hΩ.measure_lt_top.ne
  refine ⟨s, (Cg : ENNReal) * (n : ENNReal) * V ^ (1 / (r : ℝ) - 1 / p), hps, ?_, ?_⟩
  · refine ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top (ENNReal.natCast_ne_top n))
      (ENNReal.rpow_ne_top_of_nonneg ?_ hVt)
    rw [sub_nonneg]
    exact one_div_le_one_div_of_le (by rw [hr]; positivity) hrp
  intro φ hφ hc hsupp
  have hφ1 : ContDiff ℝ 1 φ := hφ.of_le (by simp)
  have hDm : AEStronglyMeasurable (RR4_D φ) (volume.restrict (Ω : Set (Fin n → ℝ))) :=
    (continuous_smoothGradient hφ).aestronglyMeasurable
  have hGNS := eLpNorm_le_eLpNorm_fderiv_of_le (volume : Measure (Fin n → ℝ)) (F := ℝ) hφ1
    ((subset_tsupport φ).trans hsupp) hr1 hrn hrs hΩ
  -- restriction to `Ω`
  have h1 : eLpNorm φ (s : ENNReal) (volume.restrict (Ω : Set (Fin n → ℝ))) ≤
      eLpNorm φ (s : ENNReal) volume := eLpNorm_mono_measure _ Measure.restrict_le_self
  have h2 : eLpNorm (fderiv ℝ φ) (r : ENNReal) volume =
      eLpNorm (fderiv ℝ φ) (r : ENNReal) (volume.restrict (Ω : Set (Fin n → ℝ))) :=
    (eLpNorm_restrict_eq_of_support_subset
      (hφ.continuous_fderiv (by simp)).aestronglyMeasurable
      ((support_fderiv_subset ℝ).trans hsupp)).symm
  -- the operator norm of the derivative and the gradient
  have h3 : eLpNorm (fderiv ℝ φ) (r : ENNReal) (volume.restrict (Ω : Set (Fin n → ℝ))) ≤
      (n : NNReal) • eLpNorm (RR4_D φ) (r : ENNReal) (volume.restrict (Ω : Set (Fin n → ℝ))) := by
    refine eLpNorm_le_nnreal_smul_eLpNorm_of_ae_le_mul
      (hφ.continuous_fderiv (by simp)).aestronglyMeasurable (Eventually.of_forall fun x => ?_) _
    rw [← NNReal.coe_le_coe, NNReal.coe_mul, coe_nnNorm, coe_nnNorm, NNReal.coe_natCast]
    exact RR4_opNorm_le _
  -- Hölder from `r` to `p`
  have h4 := eLpNorm_le_eLpNorm_mul_rpow_measure_univ
    (show (r : ENNReal) ≤ ENNReal.ofReal p by
      rw [← ENNReal.ofReal_coe_nnreal]
      exact ENNReal.ofReal_le_ofReal hrp) hDm
  rw [ENNReal.coe_toReal, ENNReal.toReal_ofReal hp0.le] at h4
  calc eLpNorm φ (s : ENNReal) (volume.restrict (Ω : Set (Fin n → ℝ)))
      ≤ Cg * eLpNorm (fderiv ℝ φ) (r : ENNReal) volume := h1.trans hGNS
    _ ≤ Cg * ((n : NNReal) • eLpNorm (RR4_D φ) (r : ENNReal)
          (volume.restrict (Ω : Set (Fin n → ℝ)))) := by
        rw [h2]
        gcongr
    _ ≤ Cg * ((n : NNReal) • (eLpNorm (RR4_D φ) (ENNReal.ofReal p)
          (volume.restrict (Ω : Set (Fin n → ℝ))) * V ^ (1 / (r : ℝ) - 1 / p))) := by
        gcongr
    _ = (Cg : ENNReal) * (n : ENNReal) * V ^ (1 / (r : ℝ) - 1 / p) *
          eLpNorm (RR4_D φ) (ENNReal.ofReal p) (volume.restrict (Ω : Set (Fin n → ℝ))) := by
        rw [ENNReal.smul_def, smul_eq_mul, ENNReal.coe_natCast]
        ring

/-- Sobolev on `W^{1,p}_0(Ω)`: there is an exponent `s > p` with `‖w‖_s ≤ C ‖Dw‖_p`
(`RR4_sobolev_test` on approximating tests, and Fatou along an a.e. convergent subsequence). -/
theorem RR4_sobolev_zero {Ω : TopologicalSpace.Opens (Fin n → ℝ)}
    (hΩ : Bornology.IsBounded (Ω : Set (Fin n → ℝ))) (hn : 2 ≤ n) {p : ℝ} [Fact (1 ≤ p)]
    (hp : 1 < p) (hpn : p ≤ (n : ℝ)) :
    ∃ (s : NNReal) (C : ENNReal), p < s ∧ C ≠ ⊤ ∧ ∀ w : zeroTraceSubspace Ω p,
      eLpNorm (⇑(w : SobolevSpace Ω p).value) (s : ENNReal)
          (volume.restrict (Ω : Set (Fin n → ℝ))) ≤
        C * eLpNorm (⇑(w : SobolevSpace Ω p).grad) (ENNReal.ofReal p)
          (volume.restrict (Ω : Set (Fin n → ℝ))) := by
  obtain ⟨s, C, hps, hC, hS⟩ := RR4_sobolev_test hΩ hn hp hpn
  refine ⟨s, C, hps, hC, fun w => ?_⟩
  have hw' : (w : SobolevSpace Ω p) ∈ closure (smoothSobolevTests Ω p) := by
    have hw : (w : SobolevSpace Ω p) ∈ ((Submodule.span ℝ (smoothSobolevTests Ω
        p)).topologicalClosure :
        Set (SobolevSpace Ω p)) := w.2
    rw [Submodule.topologicalClosure_coe] at hw
    exact closure_mono span_smoothSobolevTests_subset hw
  obtain ⟨y, hyS, hylim⟩ := mem_closure_iff_seq_limit.1 hw'
  have hy : ∀ m, eLpNorm (⇑(y m).value) (s : ENNReal) (volume.restrict (Ω : Set (Fin n → ℝ))) ≤
      C * eLpNorm (⇑(y m).grad) (ENNReal.ofReal p) (volume.restrict (Ω : Set (Fin n → ℝ))) := by
    intro m
    obtain ⟨φ, hφ, hc, hs, hval, hgrad⟩ := hyS m
    have hvg : ⇑(y m).grad =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] RR4_D φ := by
      filter_upwards [hgrad] with x hx
      exact WithLp.ofLp_injective _ (hx.trans (ofLp_smoothGradient φ x).symm)
    rw [eLpNorm_congr_ae hval, eLpNorm_congr_ae hvg]
    exact hS φ hφ hc hs
  have hcv : Continuous fun y : SobolevSpace Ω p => y.value :=
    ((WithLp.fstL _ ℝ _ _).comp (sobolevSubmodule Ω p).subtypeL).continuous
  have hcg : Continuous fun y : SobolevSpace Ω p => y.grad :=
    ((WithLp.sndL _ ℝ _ _).comp (sobolevSubmodule Ω p).subtypeL).continuous
  have hv := (hcv.tendsto _).comp hylim
  have hg := (hcg.tendsto _).comp hylim
  obtain ⟨ns, hns, hae⟩ := (tendstoInMeasure_of_tendsto_Lp hv).exists_seq_tendsto_ae
  have hF := Lp.eLpNorm_lim_le_liminf_eLpNorm (p := (s : ENNReal))
    (fun i => Lp.aestronglyMeasurable (y (ns i)).value) _
    (Lp.aestronglyMeasurable (w : SobolevSpace Ω p).value) hae
  have hgn : Tendsto (fun m => eLpNorm (⇑(y m).grad) (ENNReal.ofReal p)
      (volume.restrict (Ω : Set (Fin n → ℝ)))) atTop
      (𝓝 (eLpNorm (⇑(w : SobolevSpace Ω p).grad) (ENNReal.ofReal p)
        (volume.restrict (Ω : Set (Fin n → ℝ))))) := by
    have h := (ENNReal.continuous_ofReal.tendsto _).comp ((continuous_norm.tendsto _).comp hg)
    rw [Function.comp_def, Function.comp_def, Lp.norm_def,
      ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _)] at h
    refine h.congr fun m => ?_
    simp only [Function.comp_apply]
    rw [Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _)]
  have hlim := (ENNReal.Tendsto.const_mul (hgn.comp hns.tendsto_atTop) (Or.inr hC)).liminf_eq
  refine hF.trans ?_
  rw [← hlim]
  exact liminf_le_liminf (Eventually.of_forall fun i => hy (ns i))

/-- The modulus of a truncation at a point where the argument exceeds the height. -/
theorem RR4_abs_trunc_of_le {k : ℝ} (hk : 0 < k) {t : ℝ} (ht : k ≤ |t|) :
    |trunc k hk t| = k := by
  unfold trunc
  rcases le_abs'.1 ht with h | h
  · rw [min_eq_left (by linarith), max_eq_left h, abs_neg, abs_of_pos hk]
  · rw [min_eq_right h, max_eq_right (by linarith), abs_of_pos hk]

/-- Level-set decay from the Sobolev gain (DMM, Remark 2.4): if `∫ |D T_m v j|^p ≤ E m` for
`m ≥ 1`, then `|{|v j| ≥ m}| ≤ D m^{-α}` with an exponent `α > p - 1`. -/
theorem RR4_level_decay {Ω : TopologicalSpace.Opens (Fin n → ℝ)}
    (hΩ : Bornology.IsBounded (Ω : Set (Fin n → ℝ))) (hn : 2 ≤ n) {p : ℝ} [Fact (1 ≤ p)]
    (hp : 1 < p) (hpn : p ≤ (n : ℝ)) (v : ℕ → zeroTraceSubspace Ω p) {E : ℝ} (hE : 0 ≤ E)
    (hen : ∀ j (m : ℝ) (hm : 0 < m) (Z : SobolevSpace Ω p),
      IsTruncationOf m hm (v j : SobolevSpace Ω p) Z → 1 ≤ m →
        ∫ x in (Ω : Set (Fin n → ℝ)), ‖Z.grad x‖ ^ p ≤ E * m) :
    ∃ α D : ℝ, p - 1 < α ∧ 0 ≤ D ∧ ∀ j (m : ℝ), 1 ≤ m →
      (volume.restrict (Ω : Set (Fin n → ℝ))).real
        {x | m ≤ |(v j : SobolevSpace Ω p).value x|} ≤ D * m ^ (-α) := by
  have : IsFiniteMeasure (volume.restrict (Ω : Set (Fin n → ℝ))) :=
    isFiniteMeasure_restrict.2 hΩ.measure_lt_top.ne
  have hp0 : 0 < p := by linarith
  obtain ⟨s, C, hps, hC, hS⟩ := RR4_sobolev_zero hΩ hn hp hpn
  have hs0 : (0 : ℝ) < s := hp0.trans hps
  refine ⟨s - s / p, C.toReal ^ (s : ℝ) * E ^ ((s : ℝ) / p), ?_, by positivity, ?_⟩
  · have : (s : ℝ) - s / p = s * (p - 1) / p := by field_simp
    rw [this, lt_div_iff₀ hp0]
    nlinarith
  intro j m hm
  have hm0 : 0 < m := by linarith
  obtain ⟨z, hz⟩ := (exists_truncation m hm0 (v j : SobolevSpace Ω p)).exists
  let Z : zeroTraceSubspace Ω p := ⟨z, RR4_truncW_mem_zero m hm0 (v j).2 hz⟩
  have hgrad : ∫ x in (Ω : Set (Fin n → ℝ)), ‖z.grad x‖ ^ p ≤ E * m := hen j m hm0 z hz hm
  have hnorm : ‖z.grad‖ ≤ (E * m) ^ (1 / p) := by
    rw [integral_Lp_norm_rpow] at hgrad
    calc ‖z.grad‖ = (‖z.grad‖ ^ p) ^ (1 / p) := by
          rw [← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel hp0.ne', Real.rpow_one]
      _ ≤ (E * m) ^ (1 / p) := Real.rpow_le_rpow (by positivity) hgrad (by positivity)
  -- Chebyshev for `T_m v j` in `Lˢ`
  have hcheb := mul_meas_ge_le_pow_eLpNorm' (volume.restrict (Ω : Set (Fin n → ℝ)))
    (p := (s : ENNReal)) (by simpa using hs0.ne') ENNReal.coe_ne_top (f := ⇑z.value)
    (ENNReal.ofReal m)
  rw [ENNReal.coe_toReal] at hcheb
  have hsub : {x | m ≤ |(v j : SobolevSpace Ω p).value x|} ≤ᵐ[volume.restrict
      (Ω : Set (Fin n → ℝ))] {x | ENNReal.ofReal m ≤ ‖z.value x‖ₑ} := by
    filter_upwards [hz.1] with x hx hxm
    change ENNReal.ofReal m ≤ ‖z.value x‖ₑ
    rw [hx, Real.eNorm_eq_ofReal_abs, RR4_abs_trunc_of_le hm0 hxm]
  have hS' : eLpNorm (⇑z.value) (s : ENNReal) (volume.restrict (Ω : Set (Fin n → ℝ))) ≤
      C * ENNReal.ofReal ‖z.grad‖ := by
    have h := hS Z
    rwa [← ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top z.grad), ← Lp.norm_def] at h
  have hmono : ENNReal.ofReal m ^ (s : ℝ) * (volume.restrict (Ω : Set (Fin n → ℝ)))
      {x | m ≤ |(v j : SobolevSpace Ω p).value x|} ≤ ENNReal.ofReal m ^ (s : ℝ) *
      (volume.restrict (Ω : Set (Fin n → ℝ))) {x | ENNReal.ofReal m ≤ ‖z.value x‖ₑ} :=
    mul_le_mul' le_rfl (measure_mono_ae hsub)
  have hmeas := hmono.trans (hcheb.trans (ENNReal.rpow_le_rpow hS' hs0.le))
  have hRt : (C * ENNReal.ofReal ‖z.grad‖) ^ (s : ℝ) ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg hs0.le (ENNReal.mul_ne_top hC ENNReal.ofReal_ne_top)
  have hreal := ENNReal.toReal_mono hRt hmeas
  rw [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ENNReal.toReal_ofReal hm0.le,
    ← ENNReal.toReal_rpow, ENNReal.toReal_mul, ENNReal.toReal_ofReal (norm_nonneg _),
    ← measureReal_def] at hreal
  have hmpos : 0 < m ^ (s : ℝ) := Real.rpow_pos_of_pos hm0 _
  have hb : (C.toReal * ‖z.grad‖) ^ (s : ℝ) ≤ C.toReal ^ (s : ℝ) * (E * m) ^ ((s : ℝ) / p) := by
    rw [Real.mul_rpow ENNReal.toReal_nonneg (norm_nonneg _)]
    gcongr
    calc ‖z.grad‖ ^ (s : ℝ) ≤ ((E * m) ^ (1 / p)) ^ (s : ℝ) :=
          Real.rpow_le_rpow (norm_nonneg _) hnorm hs0.le
      _ = (E * m) ^ ((s : ℝ) / p) := by
          rw [← Real.rpow_mul (by positivity)]
          ring_nf
  rw [Real.mul_rpow hE hm0.le] at hb
  have key : m ^ (s : ℝ) * (volume.restrict (Ω : Set (Fin n → ℝ))).real
      {x | m ≤ |(v j : SobolevSpace Ω p).value x|} ≤
      m ^ (s : ℝ) * (C.toReal ^ (s : ℝ) * E ^ ((s : ℝ) / p) * m ^ (-((s : ℝ) - s / p))) := by
    refine hreal.trans (hb.trans (le_of_eq ?_))
    rw [show -((s : ℝ) - s / p) = (s : ℝ) / p - s by ring, Real.rpow_sub hm0]
    field_simp
  exact le_of_mul_le_mul_left key hmpos

/-- `t^{p-1} ≤ t^p / λ + λ^{p-1}` for `t ≥ 0`, `λ > 0`, `p > 1`. -/
theorem RR4_rpow_split {p t lam : ℝ} (hp : 1 < p) (ht : 0 ≤ t) (hl : 0 < lam) :
    t ^ (p - 1) ≤ lam⁻¹ * t ^ p + lam ^ (p - 1) := by
  have hp1 : 0 < p - 1 := by linarith
  rcases le_or_gt t lam with h | h
  · have h1 : t ^ (p - 1) ≤ lam ^ (p - 1) := Real.rpow_le_rpow ht h hp1.le
    have h2 : 0 ≤ lam⁻¹ * t ^ p := by positivity
    linarith
  · have ht0 : 0 < t := hl.trans h
    have e : t ^ p = t ^ (p - 1) * t := by
      rw [← Real.rpow_add_one ht0.ne']
      ring_nf
    have h1 : t ^ (p - 1) ≤ lam⁻¹ * t ^ p := by
      rw [e, ← mul_assoc, mul_comm lam⁻¹, mul_assoc]
      have : 1 ≤ lam⁻¹ * t := by
        rw [inv_mul_eq_div, le_div_iff₀ hl]
        linarith
      nlinarith [Real.rpow_pos_of_pos ht0 (p - 1)]
    have h2 : 0 ≤ lam ^ (p - 1) := by positivity
    linarith

/-- One dyadic band of the tail: on `{c ≤ |v j| < 2c}`, `c ≥ 1`,
`∫ |D v j|^{p-1} ≤ c^{-β} E (2c) + c^{β(p-1)} D c^{-α}` (`RR4_rpow_split` with `λ = c^β`, the
energy of `T_{2c} v j` and the level-set decay). -/
theorem RR4_band {Ω : TopologicalSpace.Opens (Fin n → ℝ)}
    (hΩ : Bornology.IsBounded (Ω : Set (Fin n → ℝ))) {p : ℝ} [Fact (1 ≤ p)] (hp : 1 < p)
    (w : zeroTraceSubspace Ω p) {E α D β c : ℝ} (hc : 1 ≤ c)
    (hen : ∀ (m : ℝ) (hm : 0 < m) (Z : SobolevSpace Ω p),
      IsTruncationOf m hm (w : SobolevSpace Ω p) Z → 1 ≤ m →
        ∫ x in (Ω : Set (Fin n → ℝ)), ‖Z.grad x‖ ^ p ≤ E * m)
    (hlev : (volume.restrict (Ω : Set (Fin n → ℝ))).real
        {x | c ≤ |(w : SobolevSpace Ω p).value x|} ≤ D * c ^ (-α)) :
    ∫⁻ x in {x | c ≤ |(w : SobolevSpace Ω p).value x| ∧ |(w : SobolevSpace Ω p).value x| < 2 * c},
        ENNReal.ofReal (‖(w : SobolevSpace Ω p).grad x‖ ^ (p - 1))
          ∂(volume.restrict (Ω : Set (Fin n → ℝ))) ≤
      ENNReal.ofReal (c ^ (-β) * (E * (2 * c)) + c ^ (β * (p - 1)) * (D * c ^ (-α))) := by
  have : IsFiniteMeasure (volume.restrict (Ω : Set (Fin n → ℝ))) :=
    isFiniteMeasure_restrict.2 hΩ.measure_lt_top.ne
  have hc0 : 0 < c := by linarith
  have h2c : 0 < 2 * c := by linarith
  have hlam : 0 < c ^ β := Real.rpow_pos_of_pos hc0 _
  obtain ⟨z, hz⟩ := (exists_truncation (2 * c) h2c (w : SobolevSpace Ω p)).exists
  have hE := hen (2 * c) h2c z hz (by linarith)
  set S := {x | c ≤ |(w : SobolevSpace Ω p).value x| ∧ |(w : SobolevSpace Ω p).value x| < 2 * c}
    with hSdef
  have hwm : AEMeasurable (fun x => |(w : SobolevSpace Ω p).value x|)
      (volume.restrict (Ω : Set (Fin n → ℝ))) :=
    continuous_abs.measurable.comp_aemeasurable (Lp.aestronglyMeasurable _).aemeasurable
  have hSm : NullMeasurableSet S (volume.restrict (Ω : Set (Fin n → ℝ))) :=
    show NullMeasurableSet ({x | c ≤ |(w : SobolevSpace Ω p).value x|} ∩
      {x | |(w : SobolevSpace Ω p).value x| < 2 * c}) _ from
    (nullMeasurableSet_le aemeasurable_const hwm).inter (nullMeasurableSet_lt hwm
        aemeasurable_const)
  -- pointwise split on the band
  have hpt : ∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))).restrict S,
      ENNReal.ofReal (‖(w : SobolevSpace Ω p).grad x‖ ^ (p - 1)) ≤
        ENNReal.ofReal (c ^ (-β) * ‖z.grad x‖ ^ p) + ENNReal.ofReal (c ^ (β * (p - 1))) := by
    refine (ae_restrict_iff'₀ hSm).2 ?_
    filter_upwards [hz.2] with x hx hxS
    have hxS' : |(w : SobolevSpace Ω p).value x| < 2 * c := hxS.2
    rw [hx, ite_eq_left_of_eq_true _ _ (eq_true hxS'),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have := RR4_rpow_split hp (norm_nonneg ((w : SobolevSpace Ω p).grad x)) hlam
    rwa [← Real.rpow_neg hc0.le, ← Real.rpow_mul hc0.le] at this
  have hzi : Integrable (fun x => c ^ (-β) * ‖z.grad x‖ ^ p)
      (volume.restrict (Ω : Set (Fin n → ℝ))) := (integrable_norm_rpow z.grad).const_mul _
  have h1 : ∫⁻ x, ENNReal.ofReal (c ^ (-β) * ‖z.grad x‖ ^ p)
      ∂(volume.restrict (Ω : Set (Fin n → ℝ))) ≤ ENNReal.ofReal (c ^ (-β) * (E * (2 * c))) := by
    rw [← ofReal_integral_eq_lintegral_ofReal hzi (Eventually.of_forall fun x => by positivity),
      integral_const_mul]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hE (by positivity))
  have h2 : (volume.restrict (Ω : Set (Fin n → ℝ))) S ≤ ENNReal.ofReal (D * c ^ (-α)) := by
    refine (measure_mono (show S ⊆ {x | c ≤ |(w : SobolevSpace Ω p).value x|} from
      fun x hx => hx.1)).trans ?_
    rw [← ofReal_measureReal (measure_ne_top _ _)]
    exact ENNReal.ofReal_le_ofReal hlev
  calc ∫⁻ x in S, ENNReal.ofReal (‖(w : SobolevSpace Ω p).grad x‖ ^ (p - 1))
        ∂(volume.restrict (Ω : Set (Fin n → ℝ)))
      ≤ ∫⁻ x in S, (ENNReal.ofReal (c ^ (-β) * ‖z.grad x‖ ^ p) +
          ENNReal.ofReal (c ^ (β * (p - 1)))) ∂(volume.restrict (Ω : Set (Fin n → ℝ))) :=
        lintegral_mono_ae hpt
    _ = ∫⁻ x in S, ENNReal.ofReal (c ^ (-β) * ‖z.grad x‖ ^ p)
          ∂(volume.restrict (Ω : Set (Fin n → ℝ))) +
        ENNReal.ofReal (c ^ (β * (p - 1))) * (volume.restrict (Ω : Set (Fin n → ℝ))) S := by
        rw [lintegral_add_right _ measurable_const, setLIntegral_const]
    _ ≤ ENNReal.ofReal (c ^ (-β) * (E * (2 * c))) +
        ENNReal.ofReal (c ^ (β * (p - 1))) * ENNReal.ofReal (D * c ^ (-α)) := by
        gcongr
        exact (setLIntegral_le_lintegral _ _).trans h1
    _ = _ := by
        have hD0 : 0 ≤ D * c ^ (-α) := measureReal_nonneg.trans hlev
        have hE0 : 0 ≤ E * (2 * c) := (integral_nonneg fun x => by positivity).trans hE
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add
          (mul_nonneg (by positivity) hE0) (mul_nonneg (by positivity) hD0)]

/-- Every `t ≥ m > 0` lies in a dyadic band `[m 2^i, m 2^{i+1})`. -/
theorem RR4_exists_band {m t : ℝ} (hm : 0 < m) (ht : m ≤ t) :
    ∃ i : ℕ, m * 2 ^ i ≤ t ∧ t < 2 * (m * 2 ^ i) := by
  have hex : ∃ N : ℕ, t < m * 2 ^ (N + 1) := by
    obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt (t / m) (by norm_num : (1 : ℝ) < 2)
    refine ⟨N, ?_⟩
    rw [div_lt_iff₀ hm] at hN
    calc t < 2 ^ N * m := hN
      _ ≤ m * 2 ^ (N + 1) := by rw [pow_succ]; nlinarith [pow_pos (two_pos : (0 : ℝ) < 2) N]
  classical
  refine ⟨Nat.find hex, ?_, ?_⟩
  · rcases Nat.eq_zero_or_pos (Nat.find hex) with h | h
    · rw [h, pow_zero, mul_one]
      exact ht
    · have h' := Nat.find_min hex (Nat.sub_lt h one_pos)
      have e : Nat.find hex - 1 + 1 = Nat.find hex := by omega
      rw [not_lt, e] at h'
      exact h'
  · have := Nat.find_spec hex
    rw [pow_succ] at this
    linarith

/-- Tail bound (Boccardo–Gallouët type; DMM, Remark 2.4): under the truncation energy bound and
the level-set decay with exponent `α > p - 1`,
`∫_{|v j| ≥ m} |D v j|^{p-1} ≤ B m^{-γ} T` uniformly in `j`, for some `γ > 0` and a finite
constant `T` (sum over dyadic bands, `RR4_band`). -/
theorem RR4_tail {Ω : TopologicalSpace.Opens (Fin n → ℝ)}
    (hΩ : Bornology.IsBounded (Ω : Set (Fin n → ℝ))) {p : ℝ} [Fact (1 ≤ p)] (hp : 1 < p)
    (v : ℕ → zeroTraceSubspace Ω p) {E α D : ℝ} (hα : p - 1 < α)
    (hen : ∀ j (m : ℝ) (hm : 0 < m) (Z : SobolevSpace Ω p),
      IsTruncationOf m hm (v j : SobolevSpace Ω p) Z → 1 ≤ m →
        ∫ x in (Ω : Set (Fin n → ℝ)), ‖Z.grad x‖ ^ p ≤ E * m)
    (hlev : ∀ j (m : ℝ), 1 ≤ m → (volume.restrict (Ω : Set (Fin n → ℝ))).real
      {x | m ≤ |(v j : SobolevSpace Ω p).value x|} ≤ D * m ^ (-α)) :
    ∃ (B γ : ℝ) (T : ENNReal), 0 < γ ∧ T ≠ ⊤ ∧ ∀ j (m : ℝ), 1 ≤ m →
      ∫⁻ x in {x | m ≤ |(v j : SobolevSpace Ω p).value x|},
          ENNReal.ofReal (‖(v j : SobolevSpace Ω p).grad x‖ ^ (p - 1))
          ∂(volume.restrict (Ω : Set (Fin n → ℝ))) ≤ ENNReal.ofReal (B * m ^ (-γ)) * T := by
  have hp1 : 0 < p - 1 := by linarith
  set β : ℝ := (1 + α / (p - 1)) / 2 with hβ
  have hαp : 1 < α / (p - 1) := by rw [lt_div_iff₀ hp1]; linarith
  have hβ1 : 1 < β := by rw [hβ]; linarith
  have hβα : β * (p - 1) < α := by
    have : β < α / (p - 1) := by rw [hβ]; linarith
    rwa [lt_div_iff₀ hp1] at this
  set γ : ℝ := min (β - 1) (α - β * (p - 1)) with hγ
  have hγ0 : 0 < γ := lt_min (by linarith) (by linarith)
  set r : ENNReal := ENNReal.ofReal ((2 : ℝ) ^ (-γ)) with hr
  have hr1 : r < 1 := by
    rw [hr, ENNReal.ofReal_lt_one]
    exact Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  refine ⟨2 * |E| + |D|, γ, ∑' i : ℕ, r ^ i, hγ0, by
    rw [ENNReal.tsum_geometric]
    exact ENNReal.inv_ne_top.2 (tsub_pos_of_lt hr1).ne', fun j m hm => ?_⟩
  have hm0 : 0 < m := by linarith
  -- the bands
  have hsub : {x | m ≤ |(v j : SobolevSpace Ω p).value x|} ⊆ ⋃ i : ℕ,
      {x | m * 2 ^ i ≤ |(v j : SobolevSpace Ω p).value x| ∧
        |(v j : SobolevSpace Ω p).value x| < 2 * (m * 2 ^ i)} := by
    intro x hx
    exact Set.mem_iUnion.2 (RR4_exists_band hm0 hx)
  refine (lintegral_mono_set hsub).trans ((lintegral_iUnion_le _ _).trans ?_)
  rw [← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun i => ?_
  have hc : 1 ≤ m * 2 ^ i := one_le_mul_of_one_le_of_one_le hm (one_le_pow₀ (by norm_num))
  have hc0 : 0 < m * 2 ^ i := by linarith
  refine (RR4_band hΩ hp (v j) (β := β) hc (fun m' hm' Z hZ h1 => hen j m' hm' Z hZ h1)
    (hlev j _ hc)).trans ?_
  rw [hr, ← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  set c := m * 2 ^ i with hcdef
  have e1 : c ^ (-β) * (E * (2 * c)) = 2 * E * c ^ (1 - β) := by
    rw [Real.rpow_sub hc0, Real.rpow_one, Real.rpow_neg hc0.le]
    field_simp
  have e2 : c ^ (β * (p - 1)) * (D * c ^ (-α)) = D * c ^ (β * (p - 1) - α) := by
    rw [Real.rpow_sub hc0, Real.rpow_neg hc0.le]
    field_simp
  have b1 : c ^ (1 - β) ≤ c ^ (-γ) :=
    Real.rpow_le_rpow_of_exponent_le hc (by have := min_le_left (β - 1) (α - β * (p - 1)); linarith)
  have b2 : c ^ (β * (p - 1) - α) ≤ c ^ (-γ) :=
    Real.rpow_le_rpow_of_exponent_le hc (by have := min_le_right (β - 1) (α - β * (p - 1));
        linarith)
  have hcγ : c ^ (-γ) = m ^ (-γ) * ((2 : ℝ) ^ (-γ)) ^ i := by
    rw [hcdef, Real.mul_rpow hm0.le (by positivity), ← Real.rpow_natCast, ← Real.rpow_natCast,
      ← Real.rpow_mul (by norm_num), ← Real.rpow_mul (by norm_num), mul_comm (i : ℝ)]
  have hpos1 : 0 ≤ c ^ (1 - β) := by positivity
  have hpos2 : 0 ≤ c ^ (β * (p - 1) - α) := by positivity
  rw [e1, e2]
  calc 2 * E * c ^ (1 - β) + D * c ^ (β * (p - 1) - α)
      ≤ 2 * |E| * c ^ (-γ) + |D| * c ^ (-γ) := by
        have h1 : 2 * E * c ^ (1 - β) ≤ 2 * |E| * c ^ (-γ) := by
          have := mul_le_mul (le_abs_self E) b1 hpos1 (abs_nonneg E)
          linarith
        have h2 : D * c ^ (β * (p - 1) - α) ≤ |D| * c ^ (-γ) :=
          mul_le_mul (le_abs_self D) b2 hpos2 (abs_nonneg D)
        linarith
    _ = (2 * |E| + |D|) * m ^ (-γ) * ((2 : ℝ) ^ (-γ)) ^ i := by rw [hcγ]; ring

/-- Uniformly small flux tails: for every `ε > 0` there is `K` with
`∫_{|v j| ≥ k} |a(x, D v j)| ≤ ε` for all `k ≥ K` and all `j` (`RR4_level_decay`, `RR4_tail`,
the growth bound, and absolute continuity of `∫ a₁`). -/
theorem RR4_flux_tail {Ω : TopologicalSpace.Opens (Fin n → ℝ)}
    (hΩ : Bornology.IsBounded (Ω : Set (Fin n → ℝ))) (hn : 2 ≤ n) {p : ℝ} [Fact (1 ≤ p)]
    (hp : 1 < p) (hpn : p ≤ (n : ℝ))
    {a : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)} {c₁ : ℝ} (hc₁ : 0 < c₁) {a₁ : (Fin n → ℝ) → ℝ}
    (ha₁ : MemLp a₁ (ENNReal.ofReal (p / (p - 1))) (volume.restrict (Ω : Set (Fin n → ℝ))))
    (hgrow : ∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))), 0 ≤ a₁ x ∧
      ∀ ξ : Fin n → ℝ, len (a x ξ) ≤ c₁ * len ξ ^ (p - 1) + a₁ x)
    (v : ℕ → zeroTraceSubspace Ω p) {E : ℝ}
    (hen : ∀ j (m : ℝ) (hm : 0 < m) (Z : SobolevSpace Ω p),
      IsTruncationOf m hm (v j : SobolevSpace Ω p) Z → 1 ≤ m →
        ∫ x in (Ω : Set (Fin n → ℝ)), ‖Z.grad x‖ ^ p ≤ E * m) :
    ∀ ε > 0, ∃ K : ℝ, 1 ≤ K ∧ ∀ k, K ≤ k → ∀ j,
      ∫⁻ x in {x | k ≤ |(v j : SobolevSpace Ω p).value x|},
          ENNReal.ofReal (len (a x (WithLp.ofLp ((v j : SobolevSpace Ω p).grad x))))
          ∂(volume.restrict (Ω : Set (Fin n → ℝ))) ≤ ENNReal.ofReal ε := by
  have : IsFiniteMeasure (volume.restrict (Ω : Set (Fin n → ℝ))) :=
    isFiniteMeasure_restrict.2 hΩ.measure_lt_top.ne
  have hp1 : 0 < p - 1 := by linarith
  have hE : 0 ≤ E := by
    obtain ⟨z, hz⟩ := (exists_truncation 1 one_pos (v 0 : SobolevSpace Ω p)).exists
    have h := hen 0 1 one_pos z hz le_rfl
    rw [mul_one] at h
    exact (integral_nonneg fun x => by positivity).trans h
  obtain ⟨α, D, hα, hD, hlev⟩ := RR4_level_decay hΩ hn hp hpn v hE hen
  obtain ⟨B, γ, T, hγ, hT, htail⟩ := RR4_tail hΩ hp v hα hen hlev
  intro ε hε
  -- the `a₁` part: absolute continuity
  have ha₁i : Integrable a₁ (volume.restrict (Ω : Set (Fin n → ℝ))) :=
    ha₁.integrable (by rw [ENNReal.one_le_ofReal, le_div_iff₀ hp1]; linarith)
  obtain ⟨δ, hδ, hδε⟩ := exists_pos_setLIntegral_lt_of_measure_lt
    (f := fun x => ENNReal.ofReal (a₁ x)) ha₁i.lintegral_lt_top.ne
    (ENNReal.ofReal_pos.2 (half_pos hε)).ne'
  -- the choice of `K`
  have hlim1 : Tendsto (fun k : ℝ => ENNReal.ofReal (B * k ^ (-γ)) * (ENNReal.ofReal c₁ * T))
      atTop (𝓝 0) := by
    have h := ENNReal.tendsto_ofReal ((tendsto_rpow_neg_atTop hγ).const_mul B)
    rw [mul_zero, ENNReal.ofReal_zero] at h
    have h2 := ENNReal.Tendsto.mul_const (b := ENNReal.ofReal c₁ * T) h
      (Or.inr (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hT))
    rwa [zero_mul] at h2
  have hlim2 : Tendsto (fun k : ℝ => ENNReal.ofReal (D * k ^ (-α))) atTop (𝓝 0) := by
    have h := ENNReal.tendsto_ofReal ((tendsto_rpow_neg_atTop (by linarith : 0 < α)).const_mul D)
    rwa [mul_zero, ENNReal.ofReal_zero] at h
  obtain ⟨K, hK⟩ := eventually_atTop.1 ((hlim1.eventually (gt_mem_nhds
    (ENNReal.ofReal_pos.2 (half_pos hε)))).and ((hlim2.eventually (gt_mem_nhds hδ)).and
      (eventually_ge_atTop 1)))
  refine ⟨max K 1, le_max_right _ _, fun k hk j => ?_⟩
  obtain ⟨h1, h2, h3⟩ := hK k ((le_max_left _ _).trans hk)
  set S := {x | k ≤ |(v j : SobolevSpace Ω p).value x|} with hS
  have hμS : (volume.restrict (Ω : Set (Fin n → ℝ))) S < δ := by
    rw [← ofReal_measureReal (measure_ne_top _ _)]
    exact lt_of_le_of_lt (ENNReal.ofReal_le_ofReal (hlev j k h3)) h2
  have hpt : ∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))),
      ENNReal.ofReal (len (a x (WithLp.ofLp ((v j : SobolevSpace Ω p).grad x)))) ≤
        ENNReal.ofReal c₁ * ENNReal.ofReal (‖(v j : SobolevSpace Ω p).grad x‖ ^ (p - 1)) +
          ENNReal.ofReal (a₁ x) := by
    filter_upwards [hgrow] with x hx
    rw [← ENNReal.ofReal_mul hc₁.le, ← ENNReal.ofReal_add (by positivity) hx.1, norm_ofLp_eq_len]
    exact ENNReal.ofReal_le_ofReal (hx.2 _)
  have hm1 : AEMeasurable (fun x => ENNReal.ofReal c₁ *
      ENNReal.ofReal (‖(v j : SobolevSpace Ω p).grad x‖ ^ (p - 1)))
      ((volume.restrict (Ω : Set (Fin n → ℝ))).restrict S) :=
    (((Lp.aestronglyMeasurable _).norm.aemeasurable.pow_const _).ennreal_ofReal.const_mul
      _).restrict
  calc ∫⁻ x in S, ENNReal.ofReal (len (a x (WithLp.ofLp ((v j : SobolevSpace Ω p).grad x))))
        ∂(volume.restrict (Ω : Set (Fin n → ℝ)))
      ≤ ∫⁻ x in S, (ENNReal.ofReal c₁ *
          ENNReal.ofReal (‖(v j : SobolevSpace Ω p).grad x‖ ^ (p - 1)) + ENNReal.ofReal (a₁ x))
          ∂(volume.restrict (Ω : Set (Fin n → ℝ))) := lintegral_mono_ae (ae_restrict_of_ae hpt)
    _ = ENNReal.ofReal c₁ * ∫⁻ x in S,
          ENNReal.ofReal (‖(v j : SobolevSpace Ω p).grad x‖ ^ (p - 1))
          ∂(volume.restrict (Ω : Set (Fin n → ℝ))) +
        ∫⁻ x in S, ENNReal.ofReal (a₁ x) ∂(volume.restrict (Ω : Set (Fin n → ℝ))) := by
        rw [lintegral_add_left' hm1, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ ≤ ENNReal.ofReal c₁ * (ENNReal.ofReal (B * k ^ (-γ)) * T) + ENNReal.ofReal (ε / 2) := by
        gcongr
        · exact htail j k h3
        · exact (hδε S hμS).le
    _ ≤ ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2) := by
        gcongr
        calc ENNReal.ofReal c₁ * (ENNReal.ofReal (B * k ^ (-γ)) * T)
            = ENNReal.ofReal (B * k ^ (-γ)) * (ENNReal.ofReal c₁ * T) := by ring
          _ ≤ _ := h1.le
    _ = ENNReal.ofReal ε := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_halves]

end PLaplace.Testing
