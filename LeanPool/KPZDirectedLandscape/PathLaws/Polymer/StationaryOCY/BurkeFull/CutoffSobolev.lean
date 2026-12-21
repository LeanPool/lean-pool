/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.Polymer.StationaryOCY.BurkeFull.Noise
public import LeanPool.KPZDirectedLandscape.GaussianAnalysis.Exponential.CylindricalSobolev

/-! # Cutoff sobolev -/

@[expose] public section

/-!
# Gaussian Sobolev rules for cutoff partitions

The integration, logarithm and centering steps in Z, `lem:mollified-ibp`,
and pinned ZH-E6, applied on the finite cutoff domain.
-/

open MeasureTheory ProbabilityTheory GaussianAnalysis Filter Set
open scoped Topology ENNReal NNReal

namespace PathLaws.StationaryOCY.BF.LocalSobolev

/-- Multiplication by a deterministic constant preserves the Gaussian Sobolev
graph; pinned ZH-E6 §7.5, (15)–(17). -/
theorem sobolev_const_mul {H Ω : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [MeasurableSpace Ω]
    (P : Measure Ω) (W : H → Ω → ℝ) (hW : IsIsonormalProcess P W)
    {f : Ω → ℝ} {D : Ω → H} (hf : GaussianSobolev.has_malliavin_derivative P W f D) (c : ℝ) :
    GaussianSobolev.has_malliavin_derivative P W (fun s => c * f s) (fun s => c • D s) := by
  have ht := GaussianSobolev.has_derivative_linear P W hW (fun _ : Fin 1 => f)
    (fun _ => D) (fun _ => hf) (c • (ContinuousLinearMap.proj 0 : (Fin 1 → ℝ) →L[ℝ] ℝ))
  simpa only [smul_apply, ContinuousLinearMap.proj_apply,
    Fin.sum_univ_one, Pi.single_eq_same, smul_eq_mul, mul_one] using ht

/-- An integrable exponential family has the displayed logarithmic Gaussian
derivative, with a deterministic loading bound; pinned ZH-E6 (15). -/
theorem normalized_log_mixture_sobolev {H Ω T : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [MeasurableSpace Ω] [MeasurableSpace T]
    (P : Measure Ω) (W : H → Ω → ℝ) (hW : IsIsonormalProcess P W)
    (ν : Measure T) [IsFiniteMeasure ν] (β K : ℝ) (hβ : 0 < β) (hK : 0 ≤ K)
    (e : T → Ω → ℝ) (k : T → H) (κ : T → ℝ)
    (hκ : Measurable κ) (hκb : ∀ t, 0 ≤ κ t ∧ κ t ≤ 1)
    (hk : AEStronglyMeasurable k ν) (hkb : ∀ᵐ t ∂ν, ‖k t‖ ≤ K)
    (he : ∀ᵐ t ∂ν, GaussianSobolev.has_malliavin_derivative P W (e t) (fun s => (β * e t s) • k t))
    (hem : AEStronglyMeasurable (fun z : T × Ω => e z.1 z.2) (ν.prod P))
    (hen : ∀ t s, 0 ≤ e t s)
    (hei : ∀ s, Integrable (fun t => κ t * e t s) ν)
    (Z : Ω → ℝ) (hZ : ∀ s, Z s = ∫ t, κ t * e t s ∂ν) (hZpos : ∀ s, 0 < Z s)
    (G : Ω → ℝ) (hG : MemLp G 2 P)
    (heb : ∀ᵐ z ∂ν.prod P, e z.1 z.2 ≤ G z.2)
    (hl : MemLp (fun s => Real.log (Z s)) 2 P) :
    let A := fun s => (Z s)⁻¹ • ∫ t, (κ t * e t s) • k t ∂ν
    GaussianSobolev.has_malliavin_derivative P W (fun s => β⁻¹ * Real.log (Z s)) A ∧
      (∀ s, Integrable (fun t => (κ t * e t s) • k t) ν ∧ ‖A s‖ ≤ K) := by
  have : IsProbabilityMeasure P := hW.2.1.isProbabilityMeasure
  let A := fun s => (Z s)⁻¹ • ∫ t, (κ t * e t s) • k t ∂ν
  let dZ := fun s => ∫ t, (β * (κ t * e t s)) • k t ∂ν
  have hw : AEStronglyMeasurable (fun z : T × Ω => κ z.1 * e z.1 z.2) (ν.prod P) :=
    (hκ.comp measurable_fst).aestronglyMeasurable.mul hem
  have hD : AEStronglyMeasurable (fun z : T × Ω => (β * (κ z.1 * e z.1 z.2)) • k z.1) (ν.prod P) :=
    (hw.const_mul β).smul hk.comp_fst
  have hzsob : GaussianSobolev.has_malliavin_derivative P W Z dZ := by
    have hs : ∀ᵐ t ∂ν, GaussianSobolev.has_malliavin_derivative P W
        (fun s => κ t * e t s) (fun s => (β * (κ t * e t s)) • k t) := by
      filter_upwards [he] with t ht
      have hh := sobolev_const_mul P W hW ht (κ t)
      convert hh using 1
      funext s
      rw [smul_smul]
      congr 1
      ring
    have hbound : ∀ᵐ z ∂ν.prod P, |κ z.1 * e z.1 z.2| + ‖(β * (κ z.1 * e z.1 z.2)) • k z.1‖ ≤
        (1 + β * K) * G z.2 := by
      have hkbp : ∀ᵐ z : T × Ω ∂ν.prod P, ‖k z.1‖ ≤ K := Measure.quasiMeasurePreserving_fst.ae hkb
      filter_upwards [heb, hkbp] with z hez hkz
      have hw0 := mul_nonneg (hκb z.1).1 (hen z.1 z.2)
      have hwe : κ z.1 * e z.1 z.2 ≤ e z.1 z.2 := mul_le_of_le_one_left (hen _ _) (hκb _).2
      rw [abs_of_nonneg hw0, norm_smul, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hβ.le hw0)]
      have hn := mul_le_mul_of_nonneg_left hkz (mul_nonneg hβ.le hw0)
      have hc := mul_le_mul_of_nonneg_left (hwe.trans hez) (by positivity : 0 ≤ 1 + β * K)
      nlinarith only [hn, hc]
    have hh := (GaussianSobolev.integral_provider P W hW ν
      (fun t s => κ t * e t s) (fun t s => (β * (κ t * e t s)) • k t)
      hs hw hD (fun s => (1 + β * K) * G s) (hG.const_mul _) hbound).2
    exact GaussianSobolev.has_derivative_congr hh (Eventually.of_forall fun s => (hZ s).symm)
      EventuallyEq.rfl
  have ha (s : Ω) : Integrable (fun t => (κ t * e t s) • k t) ν ∧ ‖A s‖ ≤ K := by
    have hwi := hei s
    have hki : Integrable (fun t => (κ t * e t s) • k t) ν :=
      hwi.smul_of_top_left (memLp_top_of_bound hk K hkb)
    have hb : ‖∫ t, (κ t * e t s) • k t ∂ν‖ ≤ K * Z s := by
      apply (norm_integral_le_integral_norm _).trans
      rw [hZ, ← integral_const_mul]
      apply integral_mono_ae hki.norm (hwi.const_mul K)
      filter_upwards [hkb] with t ht
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hκb t).1 (hen t s))]
      exact (mul_le_mul_of_nonneg_left ht (mul_nonneg (hκb t).1 (hen t s))).trans_eq (mul_comm _ _)
    refine ⟨hki, ?_⟩
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (hZpos s))]
    exact (mul_le_mul_of_nonneg_left hb (inv_pos.mpr (hZpos s)).le).trans_eq (by field_simp [(hZpos
      s).ne'])
  have hdZ (s : Ω) : dZ s = β • ∫ t, (κ t * e t s) • k t ∂ν := by
    simp only [dZ, mul_smul, integral_smul]
  have hlogD : MemLp (fun s => (Z s)⁻¹ • dZ s) 2 P := by
    apply (memLp_const (β * K) : MemLp (fun _ : Ω => β * K) 2 P).mono'
      (hzsob.1.aemeasurable.inv.aestronglyMeasurable.smul hzsob.2.1.aestronglyMeasurable)
    apply Eventually.of_forall
    intro s
    change ‖(Z s)⁻¹ • dZ s‖ ≤ β * K
    rw [hdZ, smul_comm]
    change ‖β • A s‖ ≤ β * K
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hβ]
    exact mul_le_mul_of_nonneg_left (ha s).2 hβ.le
  have hlog := GaussianSobolev.logarithm_provider P W hW Z dZ hzsob
    (Eventually.of_forall hZpos) hl hlogD
  have hf := sobolev_const_mul P W hW hlog β⁻¹
  refine ⟨GaussianSobolev.has_derivative_congr hf EventuallyEq.rfl ?_, ha⟩
  apply Eventually.of_forall
  intro s
  dsimp only
  rw [hdZ, smul_comm β⁻¹ (Z s)⁻¹, smul_smul β⁻¹ β, inv_mul_cancel₀ hβ.ne', one_smul]

/-- Subtracting two Gaussian Sobolev functions subtracts their derivatives;
pinned ZH-E6 (16). -/
theorem sobolev_sub {H Ω : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [MeasurableSpace Ω]
    (P : Measure Ω) (W : H → Ω → ℝ) (hW : IsIsonormalProcess P W)
    {f g : Ω → ℝ} {Df Dg : Ω → H}
    (hf : GaussianSobolev.has_malliavin_derivative P W f Df)
    (hg : GaussianSobolev.has_malliavin_derivative P W g Dg) :
    GaussianSobolev.has_malliavin_derivative P W (fun s => f s - g s) (fun s => Df s - Dg s) := by
  have ht := GaussianSobolev.has_derivative_linear P W hW ![f, g] ![Df, Dg]
    (fun j => by
      fin_cases j
      · exact hf
      · exact hg)
    ((ContinuousLinearMap.proj 0 : (Fin 2 → ℝ) →L[ℝ] ℝ) - ContinuousLinearMap.proj 1)
  have ht' : GaussianSobolev.has_malliavin_derivative P W (fun s => f s - g s)
      (fun s => Df s + -Dg s) := by
    simpa only [sub_apply, ContinuousLinearMap.proj_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Fin.sum_univ_two, Pi.single_eq_same,
      Pi.single_eq_of_ne (show (0 : Fin 2) ≠ 1 by decide),
      Pi.single_eq_of_ne (show (1 : Fin 2) ≠ 0 by decide),
      sub_zero, zero_sub, one_smul, neg_one_smul] using ht
  simpa only [sub_eq_add_neg] using ht'

/-- Exponentiating the centered energy gives the normalized density derivative;
pinned ZH-E6 (16), with its deterministic loading bound. -/
theorem normalized_density_sobolev {H Ω : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [MeasurableSpace Ω]
    (P : Measure Ω) (W : H → Ω → ℝ) (hW : IsIsonormalProcess P W)
    (β c K : ℝ) (hβ : 0 < β) (k : H)
    {H₀ F₀ : Ω → ℝ} {A : Ω → H}
    (hH : GaussianSobolev.has_malliavin_derivative P W H₀ (fun _ => k))
    (hF : GaussianSobolev.has_malliavin_derivative P W F₀ A)
    (hk : ‖k‖ ≤ K) (hA : ∀ᵐ s ∂P, ‖A s‖ ≤ K)
    (he : MemLp (fun s => Real.exp (β * (H₀ s - F₀ s))) 2 P) :
    GaussianSobolev.has_malliavin_derivative P W
      (fun s => c * Real.exp (β * (H₀ s - F₀ s)))
      (fun s => (β * (c * Real.exp (β * (H₀ s - F₀ s)))) • (k - A s)) := by
  -- The logarithmic normalizer centers the energy derivative before exponentiation.
  have hY := sobolev_const_mul P W hW (sobolev_sub P W hW hH hF) β
  have hDY : MemLp (fun s => Real.exp (β * (H₀ s - F₀ s)) • (β • (k - A s))) 2 P := by
    apply (he.const_mul (β * (2 * K))).mono'
      (he.aestronglyMeasurable.smul (hY.2.1.aestronglyMeasurable))
    filter_upwards [hA] with s hs
    change ‖Real.exp (β * (H₀ s - F₀ s)) • (β • (k - A s))‖ ≤
      β * (2 * K) * Real.exp (β * (H₀ s - F₀ s))
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), norm_smul,
      Real.norm_eq_abs, abs_of_pos hβ]
    calc
      _ ≤ Real.exp (β * (H₀ s - F₀ s)) * (β * (2 * K)) := by
        gcongr
        exact (norm_sub_le _ _).trans (by linarith only [hk, hs])
      _ = _ := by ring
  have hh := GaussianSobolev.exponential_provider P W hW _ _ hY he hDY
  have hc := sobolev_const_mul P W hW hh c
  apply GaussianSobolev.has_derivative_congr hc EventuallyEq.rfl
  apply Eventually.of_forall
  intro s
  dsimp only
  simp only [smul_smul]
  congr 1
  ring


/-- The finite Brownian polynomial envelope used in the cutoff estimates;
R, `B_poly`. -/
noncomputable abbrev envelope {β : PositiveReal} {n : ℕ} (M : PolyModel β n) : ℝ :=
  (polynomialBrownianEnvelope ⟨3 / 4, by norm_num, by norm_num⟩ M.val.val).toReal

private theorem measurable_envelope {β : PositiveReal} {n : ℕ} :
    Measurable (fun M : PolyModel β n => envelope M) := by
  have hpaths (i : Fin (n + 1)) : Measurable (fun M : PolyModel β n => M.val.val i) :=
    (measurable_pi_apply i).comp (measurable_subtype_coe.comp measurable_subtype_coe)
  exact (measurable_polynomialBrownianEnvelope_provider
    ⟨3 / 4, by norm_num, by norm_num⟩
    (fun i (M : PolyModel β n) => M.val.val i) hpaths).ennreal_toReal

/-- The polynomial envelope has every linear exponential moment;
R, `B_poly`, in the localization of Z, `lem:mollified-ibp`. -/
theorem integrable_exp_envelope {β : PositiveReal} {n : ℕ}
    (P : Measure (PolyModel β n)) [IsProbabilityMeasure P]
    (hB : ∀ i, IsTwoSidedBrownianReal (fun M => M.val.val i) P)
    (a : ℝ) : Integrable (fun M => Real.exp (a * envelope M)) P := by
  let θ : BrownianGrowthExponent := ⟨3 / 4, by norm_num, by norm_num⟩
  obtain ⟨c, hc, C, hC, ht⟩ := polynomial_brownian_envelope_tail_provider θ n
  obtain ⟨_, _, htail⟩ := ht (PolyModel β n) P (fun i M => M.val.val i) hB
  have hm : Measurable (fun M : PolyModel β n => envelope M) := measurable_envelope
  apply PathLaws.integrable_exp_of_gaussian_upper_tail P _ hm.aemeasurable
    (fun _ => ENNReal.toReal_nonneg) c C hc hC _ a
  intro t ht1
  apply (measure_mono ?_).trans (htail t ht1)
  intro M hM
  exact ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg (zero_le_one.trans ht1)).2 hM).trans_le
    ENNReal.ofReal_toReal_le

/-- All polynomial factors times linear exponentials belong to the required
second-moment space; R, `B_poly`, Z, `lem:mollified-ibp`. -/
theorem envelope_memLp_two {β : PositiveReal} {n : ℕ}
    (P : Measure (PolyModel β n)) [IsProbabilityMeasure P]
    (hB : ∀ i, IsTwoSidedBrownianReal (fun M => M.val.val i) P)
    (r : ℕ) (c : ℝ) :
    MemLp (fun M => (1 + envelope M) ^ r * Real.exp (c * envelope M)) 2 P := by
  have hm : Measurable (fun M : PolyModel β n => envelope M) := measurable_envelope
  have he (a : ℝ) : Integrable (fun M => Real.exp (a * (1 + envelope M))) P := by
    have h := (integrable_exp_envelope P hB a).const_mul (Real.exp a)
    convert h using 1
    funext M
    rw [mul_add, mul_one, Real.exp_add]
  have hi := ProbabilityTheory.integrable_pow_mul_exp_of_integrable_exp_mul
    (X := fun M : PolyModel β n => 1 + envelope M) (v := 2 * c) (t := 1)
    one_ne_zero (he _) (he _) (2 * r)
  apply (memLp_two_iff_integrable_sq
    (((measurable_const.add hm).pow_const r).mul (hm.const_mul c).exp).aestronglyMeasurable).mpr
  convert hi.const_mul (Real.exp (-(2 * c))) using 1
  funext M
  change ((1 + envelope M) ^ r * Real.exp (c * envelope M)) ^ 2 = _
  rw [mul_pow, ← Real.exp_nat_mul, ← pow_mul, Nat.mul_comm r 2,
    mul_left_comm (Real.exp (-(2 * c))), ← Real.exp_add]
  congr 2
  ring

/-- Bounded starting points and bounded terminal jumps bound the smoothed
Hamiltonian linearly in the envelope; R, `H_grow`, Z, `lem:mollified-ibp`. -/
theorem compact_energy_bound {β : PositiveReal} {n : ℕ}
    (φ : RealMollifier) (ε : Scale) (A : ℝ≥0) (T : ℝ) (hT : 0 ≤ T)
    (k : Fin (n + 1)) :
    ∃ C : ℝ, 0 < C ∧ ∀ (M : PolyModel β n) (u : Icc (-(A : ℝ)) A)
      (γ : JumpTimes (n - k.val)), γ ∈ closedSimplex (n - k.val) →
      jump γ (Fin.last (n - k.val)) ≤ T →
      |H (smoothedModel M φ ε).val u.val k γ| ≤ C * envelope M := by
  obtain ⟨C₀, hC₀, hb⟩ := mollification_polynomial_bound (n := n) φ.toFun (mollifier_domain φ)
  obtain ⟨C₁, hC₁, hh⟩ := H_polynomial_bound k A A.coe_nonneg
  refine ⟨C₁ * C₀ * (1 + T ^ (3 / 4 : ℝ)), by positivity, fun M u γ hγ ht => ?_⟩
  have hbd i t : |(smoothedModel M φ ε).val i t| ≤
      C₀ * envelope M * (1 + |t| ^ (3 / 4 : ℝ)) :=
    (hb M.val.val (envelope M) ENNReal.toReal_nonneg (polynomial_bound M)
      ⟨ε.val, ε.property.1.le⟩ ε.property.2 i t).2
  have h := hh (smoothedModel M φ ε).val (C₀ * envelope M)
    (mul_nonneg hC₀.le ENNReal.toReal_nonneg) hbd u.val (abs_le.mpr u.property) γ hγ
  have hp := Real.rpow_le_rpow (jump_bounds hγ _).1 ht (by norm_num : (0 : ℝ) ≤ 3 / 4)
  calc
    _ ≤ C₁ * (C₀ * envelope M) * (1 + jump γ (Fin.last (n - k.val)) ^ (3 / 4 : ℝ)) := h
    _ ≤ C₁ * (C₀ * envelope M) * (1 + T ^ (3 / 4 : ℝ)) :=
      mul_le_mul_of_nonneg_left (add_le_add le_rfl hp)
        (mul_nonneg hC₁.le (mul_nonneg hC₀.le (ENNReal.toReal_nonneg)))
    _ = _ := by ring

/-- The short-terminal plateau gives a linear-exponential lower bound for
every cutoff partition; R, `LP_logZRL`, Z, `lem:mollified-ibp`. -/
theorem cutoff_partition_lower {β : PositiveReal} {n : ℕ}
    (φ : RealMollifier) (ε : Scale) (A : ℝ≥0)
    (χ : ℝ → ℝ) (hχ : StationaryOneLevel.is_cutoff_profile χ)
    (k : Fin (n + 1)) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ (M : PolyModel β n) (L : StationaryOneLevel.CutoffScale A)
        (u : Icc (-(A : ℝ)) A),
        c * Real.exp (-C * envelope M) ≤ (Z_L M φ ε A χ hχ L u k).val := by
  let μ := reference β (n - k.val)
  let U := {γ : JumpTimes (n - k.val) | jump γ (Fin.last (n - k.val)) < 1}
  have hj : Continuous (fun γ : JumpTimes (n - k.val) => jump γ (Fin.last (n - k.val))) := by
    unfold jump
    split
    · exact continuous_const
    · exact continuous_apply _
  have hU : MeasurableSet U := measurableSet_lt hj.measurable measurable_const
  have hμU : 0 < μ.real U := ENNReal.toReal_pos
    (reference_subunit_pos β (n - k.val)).ne' (measure_ne_top μ U)
  obtain ⟨C, hC, hbound⟩ := compact_energy_bound (β := β) φ ε A 1 zero_le_one k
  refine ⟨normalization β (n - k.val) * μ.real U, β.val * C,
    mul_pos (inv_pos.mpr (pow_pos β.property _)) hμU,
    mul_pos β.property hC, fun M L u => ?_⟩
  have hi := (cutoff_integral_domain (smoothedModel M φ ε) A χ hχ L u k).1
  have hn (γ) : 0 ≤ cutoffWeight (smoothedModel M φ ε) A χ L u k γ :=
    mul_nonneg (hχ.2.2.1 _).1 (Real.exp_nonneg _)
  have hlower : μ.real U * Real.exp (-(β.val * C) * envelope M) ≤
      ∫ γ, cutoffWeight (smoothedModel M φ ε) A χ L u k γ ∂μ := by
    calc
      _ = ∫ _γ in U, Real.exp (-(β.val * C) * envelope M) ∂μ := by
        rw [integral_const, measureReal_restrict_apply_univ, smul_eq_mul]
      _ ≤ ∫ γ in U, cutoffWeight (smoothedModel M φ ε) A χ L u k γ ∂μ := by
        apply integral_mono_ae (integrable_const _) hi.integrableOn
        filter_upwards [(ae_restrict_of_ae (reference_ae_closedSimplex β (n - k.val))),
          ae_restrict_mem hU] with γ hγ ht
        have hpos := (jump_bounds hγ (Fin.last (n - k.val))).1
        rw [cutoffWeight, cutoff_short_plateau A χ hχ L u _ hpos ht.le, one_mul]
        apply Real.exp_le_exp.mpr
        have hb := (abs_le.mp (hbound M u γ hγ ht.le)).1
        nlinarith only [mul_le_mul_of_nonneg_left hb β.property.le]
      _ ≤ _ := setIntegral_le_integral hi (Eventually.of_forall hn)
  change normalization β (n - k.val) * μ.real U * _ ≤
    normalization β (n - k.val) * _
  calc
    _ = normalization β (n - k.val) *
        (μ.real U * Real.exp (-(β.val * C) * envelope M)) := mul_assoc _ _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left hlower
      (show 0 ≤ normalization β (n - k.val) from inv_nonneg.mpr (pow_nonneg β.property.le _))

/-- The absolute terminal cutoff vanishes beyond its finite terminal window;
pinned ZH-E6, the localization in Z, `lem:mollified-ibp`. -/
theorem cutoff_support {β : PositiveReal} {n : ℕ}
    (M : Model β n) (A : ℝ≥0) (χ : ℝ → ℝ)
    (hχ : StationaryOneLevel.is_cutoff_profile χ)
    (L : StationaryOneLevel.CutoffScale A) (u : Icc (-(A : ℝ)) A)
    (k : Fin (n + 1)) (γ : JumpTimes (n - k.val))
    (ht : 2 * L.val + A < jump γ (Fin.last (n - k.val))) :
    cutoffWeight M A χ L u k γ = 0 := by
  have hL : 0 < L.val := lt_trans (by positivity : (0 : ℝ) < A + 1) L.property
  have hlarge : 2 * L.val ≤ u.val + jump γ (Fin.last (n - k.val)) := by
    linarith only [u.property.1, ht]
  unfold cutoffWeight
  have hz : StationaryOneLevel.scaledCutoff χ L (u.val + jump γ (Fin.last (n - k.val))) = 0 := by
    apply hχ.2.2.2.2.1
    rw [abs_of_nonneg (div_nonneg (by linarith only [hlarge, hL]) hL.le), le_div_iff₀ hL]
    exact hlarge
  rw [hz, zero_mul]

/-- The cutoff weight is jointly continuous in the model and the replica;
Z, `lem:mollified-ibp`, before signed Fubini. -/
theorem cutoff_weight_joint_continuous {β : PositiveReal} {n : ℕ}
    (φ : RealMollifier) (ε : Scale) (A : ℝ≥0) (χ : ℝ → ℝ)
    (hχ : StationaryOneLevel.is_cutoff_profile χ)
    (L : StationaryOneLevel.CutoffScale A) (u : Icc (-(A : ℝ)) A)
    (k : Fin (n + 1)) :
    Continuous (fun z : PolyModel β n × JumpTimes (n - k.val) =>
      cutoffWeight (smoothedModel z.1 φ ε) A χ L u k z.2) := by
  have hsm : Continuous (fun M : PolyModel β n => (smoothedModel M φ ε).val) :=
    (continuous_mollifiedEnvironment_input φ.toFun (mollifier_domain φ)
      ⟨ε.val, ε.property.1.le⟩).comp (continuous_subtype_val.comp continuous_subtype_val)
  have hH : Continuous (fun z : PolyModel β n × JumpTimes (n - k.val) =>
      H (smoothedModel z.1 φ ε).val u.val k z.2) := (continuous_H_joint k).comp
    (((hsm.comp continuous_fst).prodMk continuous_const).prodMk continuous_snd)
  have hc : Continuous (fun z : PolyModel β n × JumpTimes (n - k.val) =>
      χ ((u.val + jump z.2 (Fin.last (n - k.val))) / L.val)) := hχ.1.continuous.comp
    ((continuous_const.add ((LocalNoise.continuous_jump _).comp continuous_snd)).div_const L.val)
  exact hc.mul (Real.continuous_exp.comp (hH.const_mul β.val))

/-- The positive cutoff partition and its logarithm are measurable on the
model space; Z, `lem:mollified-ibp`. -/
theorem cutoff_partition_measurable {β : PositiveReal} {n : ℕ}
    (φ : RealMollifier) (ε : Scale) (A : ℝ≥0) (χ : ℝ → ℝ)
    (hχ : StationaryOneLevel.is_cutoff_profile χ)
    (L : StationaryOneLevel.CutoffScale A) (u : Icc (-(A : ℝ)) A)
    (k : Fin (n + 1)) :
    Measurable (fun M : PolyModel β n => (Z_L M φ ε A χ hχ L u k).val) ∧
      Measurable (fun M : PolyModel β n => F_L M φ ε A χ hχ L u k) := by
  have hz : Measurable (fun M : PolyModel β n => (Z_L M φ ε A χ hχ L u k).val) :=
    (cutoff_weight_joint_continuous φ ε A χ hχ L u
      k).stronglyMeasurable.integral_prod_right.measurable.const_mul
      (normalization β (n - k.val))
  exact ⟨hz, hz.log.const_mul β.val⁻¹⟩

/-- The compact energy loading has a deterministic Hilbert-space bound;
Z, `eq:bulk-Malliavin-derivative`, `eq:terminal-Malliavin-derivative`. -/
theorem compact_loading_bound {n : ℕ} (φ : RealMollifier) (ε : Scale)
    (A : ℝ≥0) (T : ℝ) (k : Fin (n + 1))
    (u : Icc (-(A : ℝ)) A) (γ : JumpTimes (n - k.val))
    (hγ : γ ∈ closedSimplex (n - k.val))
    (ht : jump γ (Fin.last (n - k.val)) ≤ T) :
    ‖LocalNoise.loading (φ.intervalTest ⟨ε.val, ε.property.1⟩) u.val k γ‖ ≤
      (2 * (n - k.val : ℕ) + 1) * ((A : ℝ) + T + 1) := by
  apply LocalNoise.loading_norm_le
  intro j
  have hj := jump_bounds hγ j
  have hsq := (φ.intervalTest_properties_provider ⟨ε.val, ε.property.1⟩).2.2.1
    (u.val + jump γ j)
  have harg : |u.val + jump γ j| ≤ (A : ℝ) + T :=
    (abs_add_le _ _).trans (by
      rw [abs_of_nonneg hj.1]
      exact add_le_add (abs_le.mpr u.property) (hj.2.trans ht))
  have hn := norm_nonneg (φ.intervalTest ⟨ε.val, ε.property.1⟩ (u.val + jump γ j))
  nlinarith only [hsq, harg, hn, sq_nonneg (‖φ.intervalTest ⟨ε.val, ε.property.1⟩ (u.val + jump γ
    j)‖ - 1),
    A.coe_nonneg]

/-- The finite terminal window and the short-jump plateau bound the logarithm
of the cutoff partition by a linear envelope, giving its second moment;
R, `LP_logZRL`, Z, `lem:mollified-ibp`. -/
theorem cutoff_log_bound {β : PositiveReal} {n : ℕ}
    (φ : RealMollifier) (ε : Scale) (A : ℝ≥0) (χ : ℝ → ℝ)
    (hχ : StationaryOneLevel.is_cutoff_profile χ)
    (L : StationaryOneLevel.CutoffScale A) (u : Icc (-(A : ℝ)) A)
    (k : Fin (n + 1)) :
    ∃ D : ℝ, 0 < D ∧ ∀ M : PolyModel β n,
      |Real.log (Z_L M φ ε A χ hχ L u k).val| ≤ D * (1 + envelope M) := by
  let μ := reference β (n - k.val)
  let a := normalization β (n - k.val)
  have ha : 0 < a := inv_pos.mpr (pow_pos β.property _)
  have hL : 0 < L.val := lt_trans (by positivity : (0 : ℝ) < A + 1) L.property
  let T : ℝ := 2 * L.val + A
  have hT : 0 ≤ T := by dsimp only [T]; positivity
  obtain ⟨C, hC, hH⟩ := compact_energy_bound (β := β) φ ε A T hT k
  obtain ⟨c, C₁, hc, hC₁, hlo⟩ := cutoff_partition_lower (β := β) φ ε A χ hχ k
  let b := a * (μ.real univ + 1)
  have hb : 0 < b := mul_pos ha (add_pos_of_nonneg_of_pos ENNReal.toReal_nonneg zero_lt_one)
  have hupper (M : PolyModel β n) :
      (Z_L M φ ε A χ hχ L u k).val ≤ b * Real.exp ((β.val * C) * envelope M) := by
    have hi := (cutoff_integral_domain (smoothedModel M φ ε) A χ hχ L u k).1
    have hi' : (∫ γ, cutoffWeight (smoothedModel M φ ε) A χ L u k γ ∂μ) ≤
        μ.real univ * Real.exp ((β.val * C) * envelope M) := by
      calc
        _ ≤ ∫ _γ : JumpTimes (n - k.val), Real.exp ((β.val * C) * envelope M) ∂μ := by
          apply integral_mono_ae hi (integrable_const _)
          filter_upwards [reference_ae_closedSimplex β (n - k.val)] with γ hγ
          by_cases ht : jump γ (Fin.last (n - k.val)) ≤ T
          · have hχb := (hχ.2.2.1
              ((u.val + jump γ (Fin.last (n - k.val))) / L.val)).2
            have hh := (le_abs_self _).trans (hH M u γ hγ ht)
            have he : weight β (smoothedModel M φ ε).val u.val k γ ≤
                Real.exp ((β.val * C) * envelope M) := by
              apply Real.exp_le_exp.mpr
              exact (mul_le_mul_of_nonneg_left hh β.property.le).trans_eq (by ring)
            exact (mul_le_of_le_one_left (Real.exp_nonneg _) hχb).trans he
          · rw [cutoff_support _ A χ hχ L u k γ (lt_of_not_ge ht)]
            exact (Real.exp_pos _).le
        _ = _ := by rw [integral_const, smul_eq_mul]
    calc
      _ = a * ∫ γ, cutoffWeight (smoothedModel M φ ε) A χ L u k γ ∂μ := rfl
      _ ≤ a * (μ.real univ * Real.exp ((β.val * C) * envelope M)) :=
        mul_le_mul_of_nonneg_left hi' ha.le
      _ ≤ b * Real.exp ((β.val * C) * envelope M) := by
        dsimp only [b]
        nlinarith only [mul_nonneg ha.le (Real.exp_pos ((β.val * C) * envelope M)).le]
  let D := |Real.log c| + |Real.log b| + C₁ + β.val * C + 1
  have hD : 0 < D := add_pos_of_nonneg_of_pos
    (add_nonneg (add_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _)) hC₁.le)
      (mul_nonneg β.property.le hC.le)) zero_lt_one
  refine ⟨D, hD, fun M => ?_⟩
  have hz := (Z_L M φ ε A χ hχ L u k).property
  have hl := Real.log_le_log (mul_pos hc (Real.exp_pos _)) (hlo M L u)
  have hu := Real.log_le_log hz (hupper M)
  rw [Real.log_mul hc.ne' (Real.exp_pos _).ne', Real.log_exp] at hl
  rw [Real.log_mul hb.ne' (Real.exp_pos _).ne', Real.log_exp] at hu
  have hE : 0 ≤ envelope M := ENNReal.toReal_nonneg
  have hbound : |Real.log (Z_L M φ ε A χ hχ L u k).val| ≤
      |Real.log c| + |Real.log b| + (C₁ + β.val * C) * envelope M := by
    apply abs_le.mpr
    constructor <;> linarith only [hl, hu, neg_abs_le (Real.log c), le_abs_self (Real.log b),
      abs_nonneg (Real.log c), abs_nonneg (Real.log b),
      mul_nonneg hC₁.le hE, mul_nonneg (mul_nonneg β.property.le hC.le) hE]
  apply hbound.trans
  dsimp only [D]
  nlinarith only [hE,
    mul_nonneg (add_nonneg (abs_nonneg (Real.log c)) (abs_nonneg (Real.log b))) hE,
    hC₁, mul_pos β.property hC]

/-- The cutoff logarithm belongs to the Gaussian second-moment domain;
R, `LP_logZRL`, Z, `lem:mollified-ibp`. -/
theorem cutoff_log_memLp_two {β : PositiveReal} {n : ℕ}
    (P : Measure (PolyModel β n)) [IsProbabilityMeasure P]
    (hB : ∀ i, IsTwoSidedBrownianReal (fun M => M.val.val i) P)
    (φ : RealMollifier) (ε : Scale) (A : ℝ≥0) (χ : ℝ → ℝ)
    (hχ : StationaryOneLevel.is_cutoff_profile χ)
    (L : StationaryOneLevel.CutoffScale A) (u : Icc (-(A : ℝ)) A)
    (k : Fin (n + 1)) :
    MemLp (fun M => Real.log (Z_L M φ ε A χ hχ L u k).val) 2 P := by
  obtain ⟨D, _, hb⟩ := cutoff_log_bound φ ε A χ hχ L u k
  have he : MemLp (fun M : PolyModel β n => 1 + envelope M) 2 P := by
    simpa only [pow_one, zero_mul, Real.exp_zero, mul_one] using envelope_memLp_two P hB 1 0
  apply (he.const_mul D).mono'
    ((cutoff_partition_measurable φ ε A χ hχ L u k).1.log.aestronglyMeasurable)
  exact Eventually.of_forall fun M => by
    rw [Real.norm_eq_abs]
    exact hb M

/-- Integration against the normalized cutoff law is integration of its
reference density, with vector-valued insertions; Z, `eq:Q` and
`lem:mollified-ibp`. -/
theorem cutoff_law_integral_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {β : PositiveReal} {n : ℕ}
    (M : Model β n) (A : ℝ≥0) (χ : ℝ → ℝ)
    (hχ : StationaryOneLevel.is_cutoff_profile χ)
    (L : StationaryOneLevel.CutoffScale A) (u : Icc (-(A : ℝ)) A)
    (k : Fin (n + 1)) (f : JumpTimes (n - k.val) → E)
    (hf : Integrable (fun γ => cutoffWeight M A χ L u k γ • f γ)
      (reference β (n - k.val))) :
    Integrable f (cutoffQ M A χ hχ L u k) ∧
      (∫ γ, f γ ∂cutoffQ M A χ hχ L u k) =
        (normalization β (n - k.val) / (cutoffPartition M A χ hχ L u k).val) •
          ∫ γ, cutoffWeight M A χ L u k γ • f γ ∂reference β (n - k.val) := by
  have hn := (cutoff_probability M A χ hχ L u k).1
  have hm : Measurable (cutoffDensity M A χ hχ L u k) :=
    (((cutoff_weight_continuous M A χ hχ L u k).measurable.const_mul
      (normalization β (n - k.val))).div_const _)
  have he (γ) : cutoffDensity M A χ hχ L u k γ • f γ =
      (normalization β (n - k.val) / (cutoffPartition M A χ hχ L u k).val) •
        (cutoffWeight M A χ L u k γ • f γ) := by
    rw [smul_smul]
    congr 1
    unfold cutoffDensity
    ring
  have hi : Integrable f (cutoffQ M A χ hχ L u k) := by
    change Integrable f ((reference β (n - k.val)).withDensity _)
    rw [integrable_withDensity_iff_integrable_smul₀' hm.aemeasurable.ennreal_ofReal
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    simpa only [ENNReal.toReal_ofReal (hn _), he] using hf.fun_smul
      (normalization β (n - k.val) / (cutoffPartition M A χ hχ L u k).val)
  refine ⟨hi, ?_⟩
  change (∫ γ, f γ ∂(reference β (n - k.val)).withDensity _) = _
  rw [integral_withDensity_eq_integral_toReal_smul₀ hm.aemeasurable.ennreal_ofReal
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (hn _), he, integral_smul]

/-- Polynomial test growth and the localized exponential density bound justify
the unbounded product in the Gaussian Sobolev graph; pinned ZH-E6 (17). -/
theorem localized_test_density_product_sobolev {β : PositiveReal} {N : ℕ}
    (P : Measure (PolyModel β N)) [IsProbabilityMeasure P]
    (W : LocalNoise.Noise N → PolyModel β N → ℝ) (hW : IsIsonormalProcess P W)
    {f ρ : PolyModel β N → ℝ} {Df Dρ : PolyModel β N → LocalNoise.Noise N}
    (hf : GaussianSobolev.has_malliavin_derivative P W f Df)
    (hρ : GaussianSobolev.has_malliavin_derivative P W ρ Dρ)
    (C R b c : ℝ) (n : ℕ) (hR : 0 ≤ R) (hb : 0 ≤ b)
    (hmoment : MemLp (fun M => (1 + envelope M) ^ n * Real.exp (c * envelope M)) 2 P)
    (hfb : ∀ M, |f M| + ‖Df M‖ ≤ C * (1 + envelope M) ^ n)
    (hρb : ∀ M, 0 ≤ ρ M ∧ ρ M ≤ R * Real.exp (c * envelope M) ∧ ‖Dρ M‖ ≤ b * ρ M) :
    GaussianSobolev.has_malliavin_derivative P W (fun M => f M * ρ M)
      (fun M => ρ M • Df M + f M • Dρ M) ∧
    ∀ M, |f M * ρ M| + ‖ρ M • Df M + f M • Dρ M‖ ≤
      ((1 + b) * R * C) * ((1 + envelope M) ^ n * Real.exp (c * envelope M)) := by
  let G := fun M : PolyModel β N =>
    ((1 + b) * R * C) * ((1 + envelope M) ^ n * Real.exp (c * envelope M))
  have hG : MemLp G 2 P := hmoment.const_mul _
  have hbound (M : PolyModel β N) :
      |f M * ρ M| + (|ρ M| * ‖Df M‖ + |f M| * ‖Dρ M‖) ≤ G M := by
    rw [abs_mul, abs_of_nonneg (hρb M).1]
    have hE : 0 ≤ (1 + envelope M) ^ n :=
      pow_nonneg (add_nonneg zero_le_one ENNReal.toReal_nonneg) _
    calc
      _ ≤ |f M| * ρ M + (ρ M * ‖Df M‖ + |f M| * (b * ρ M)) := by
        gcongr
        exact (hρb M).2.2
      _ = ρ M * (|f M| + ‖Df M‖) + b * ρ M * |f M| := by ring
      _ ≤ ρ M * (|f M| + ‖Df M‖) + b * ρ M * (|f M| + ‖Df M‖) := by
        exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
          (le_add_of_nonneg_right (norm_nonneg _)) (mul_nonneg hb (hρb M).1))
      _ = (1 + b) * ρ M * (|f M| + ‖Df M‖) := by ring
      _ ≤ (1 + b) * (R * Real.exp (c * envelope M)) * (C * (1 + envelope M) ^ n) :=
        mul_le_mul (mul_le_mul_of_nonneg_left (hρb M).2.1 (by positivity)) (hfb M)
          (by positivity) (by positivity)
      _ = G M := by dsimp only [G]; ring
  have hp : MemLp (fun M => f M * ρ M) 2 P := by
    apply hG.mono' (hf.1.aestronglyMeasurable.mul hρ.1.aestronglyMeasurable)
    exact Eventually.of_forall fun M => by
      rw [Real.norm_eq_abs]
      exact (le_add_of_nonneg_right (by positivity)).trans (hbound M)
  have hDp : MemLp (fun M => |ρ M| * ‖Df M‖ + |f M| * ‖Dρ M‖) 2 P := by
    apply hG.mono' ((hρ.1.aestronglyMeasurable.norm.mul hf.2.1.aestronglyMeasurable.norm).add
      (hf.1.aestronglyMeasurable.norm.mul hρ.2.1.aestronglyMeasurable.norm))
    exact Eventually.of_forall fun M => by
      change ‖|ρ M| * ‖Df M‖ + |f M| * ‖Dρ M‖‖ ≤ G M
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      exact (le_add_of_nonneg_left (abs_nonneg (f M * ρ M))).trans (hbound M)
  refine ⟨GaussianSobolev.product_provider P W hW f ρ Df Dρ hf hρ hp hDp, fun M => ?_⟩
  apply le_trans (add_le_add_right (norm_add_le _ _) _)
  simpa only [norm_smul, Real.norm_eq_abs] using hbound M


end PathLaws.StationaryOCY.BF.LocalSobolev
