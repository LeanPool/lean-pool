/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.Polymer.StationaryOCY.BurkeFull.CutoffSobolev

/-! # Density sobolev -/

@[expose] public section

/-!
# Products with the normalized cutoff density

Z, `lem:mollified-ibp`, and pinned ZH-E6: centering the energy
derivative and proving the absolute product majorant before Gaussian duality.
-/

open MeasureTheory ProbabilityTheory GaussianAnalysis Filter Set
open scoped Topology ENNReal NNReal

namespace PathLaws.StationaryOCY.BF.LocalDensity

open LocalSobolev

/-- The Hamiltonian has its segment loading as Gaussian derivative;
Z, `eq:bulk-Malliavin-derivative`, `eq:terminal-Malliavin-derivative`. -/
theorem hamiltonian_sobolev {β : PositiveReal} {n : ℕ}
    (P : Measure (PolyModel β n)) (W : LocalNoise.Noise n → PolyModel β n → ℝ)
    (hW : IsIsonormalProcess P W) (φ : RealMollifier) (ε : Scale)
    (hEnv : ∀ i t, W (PiLp.single 2 i (φ.intervalTest ⟨ε.val, ε.property.1⟩ t)) =ᵐ[P]
      fun M => (smoothedModel M φ ε).val i t)
    (x : ℝ) (k : Fin (n + 1)) (γ : JumpTimes (n - k.val)) :
    GaussianSobolev.has_malliavin_derivative P W
      (fun M => H (smoothedModel M φ ε).val x k γ)
      (fun _ => LocalNoise.loading (φ.intervalTest ⟨ε.val, ε.property.1⟩) x k γ) := by
  have he := LocalNoise.loading_coordinate P W hW (φ.intervalTest ⟨ε.val, ε.property.1⟩)
    (fun i t M => (smoothedModel M φ ε).val i t) hEnv x k γ
  exact GaussianSobolev.has_derivative_congr
    (GaussianSobolev.isonormal_coordinate_provider P W hW _) he EventuallyEq.rfl

/-- The finite-cutoff free energy is in the Gaussian Sobolev graph, with its
normalized energy loading as derivative; Z, `lem:mollified-ibp` and the two
Malliavin derivative formulas. -/
theorem cutoff_free_energy_sobolev {β : PositiveReal} {n : ℕ}
    (P : Measure (PolyModel β n)) [IsProbabilityMeasure P]
    (hB : ∀ i, IsTwoSidedBrownianReal (fun M => M.val.val i) P)
    (W : LocalNoise.Noise n → PolyModel β n → ℝ) (hW : IsIsonormalProcess P W)
    (φ : RealMollifier) (ε : Scale)
    (hEnv : ∀ i t, W (PiLp.single 2 i (φ.intervalTest ⟨ε.val, ε.property.1⟩ t)) =ᵐ[P]
      fun M => (smoothedModel M φ ε).val i t)
    (A : ℝ≥0) (χ : ℝ → ℝ) (hχ : StationaryOneLevel.is_cutoff_profile χ)
    (L : StationaryOneLevel.CutoffScale A) (u : Icc (-(A : ℝ)) A)
    (k : Fin (n + 1)) :
    let ν := (reference β (n - k.val)).restrict
      {γ | jump γ (Fin.last (n - k.val)) ≤ 2 * L.val + A}
    let w := fun M γ => normalization β (n - k.val) *
      cutoffWeight (smoothedModel M φ ε) A χ L u k γ
    let e := LocalNoise.loading (φ.intervalTest ⟨ε.val, ε.property.1⟩) u.val k
    ∃ K : ℝ, 0 < K ∧ ∃ D : PolyModel β n → LocalNoise.Noise n,
      GaussianSobolev.has_malliavin_derivative P W (fun M => F_L M φ ε A χ hχ L u k) D ∧
      (∀ M, ‖D M‖ ≤ K) ∧ ∀ M,
        Integrable (fun γ => w M γ • e γ) ν ∧
        D M = (Z_L M φ ε A χ hχ L u k).val⁻¹ • ∫ γ, w M γ • e γ ∂ν := by
  let T : ℝ := 2 * L.val + A
  let V := {γ : JumpTimes (n - k.val) | jump γ (Fin.last (n - k.val)) ≤ T}
  let ν := (reference β (n - k.val)).restrict V
  let a := normalization β (n - k.val)
  have ha : 0 < a := inv_pos.mpr (pow_pos β.property _)
  let H₀ := fun γ (M : PolyModel β n) => H (smoothedModel M φ ε).val u.val k γ
  let e := fun γ M => a * Real.exp (β.val * H₀ γ M)
  let g := LocalNoise.loading (φ.intervalTest ⟨ε.val, ε.property.1⟩) u.val k
  let κ := fun γ : JumpTimes (n - k.val) =>
    StationaryOneLevel.scaledCutoff χ L (u.val + jump γ (Fin.last (n - k.val)))
  let Z₀ := fun M : PolyModel β n => (Z_L M φ ε A χ hχ L u k).val
  have hL : 0 < L.val := lt_trans (by positivity : (0 : ℝ) < A + 1) L.property
  have hT : 0 ≤ T := by dsimp only [T]; positivity
  let K : ℝ := (2 * (n - k.val : ℕ) + 1) * ((A : ℝ) + T + 1)
  have hK : 0 < K := by dsimp only [K]; positivity
  have hV : MeasurableSet V := measurableSet_le (LocalNoise.continuous_jump _).measurable
    measurable_const
  have hgood : ∀ᵐ γ ∂ν, γ ∈ closedSimplex (n - k.val) ∧ γ ∈ V :=
    (ae_restrict_of_ae (reference_ae_closedSimplex β (n - k.val))).and (ae_restrict_mem hV)
  have hg : Continuous g := LocalNoise.loading_continuous
    (φ.intervalTest_properties_provider ⟨ε.val, ε.property.1⟩).1.continuous u.val k
  have hgb : ∀ᵐ γ ∂ν, ‖g γ‖ ≤ K := hgood.mono fun γ hγ =>
    compact_loading_bound φ ε A T k u γ hγ.1 hγ.2
  obtain ⟨C, hC, hH⟩ := compact_energy_bound (β := β) φ ε A T hT k
  let G := fun M : PolyModel β n => a * Real.exp ((β.val * C) * envelope M)
  have hG : MemLp G 2 P := by
    simpa only [pow_zero, one_mul] using (envelope_memLp_two P hB 0 (β.val * C)).const_mul a
  have heb (γ : JumpTimes (n - k.val)) (hγ : γ ∈ closedSimplex (n - k.val) ∧ γ ∈ V)
      (M : PolyModel β n) : e γ M ≤ G M := by
    apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) ha.le
    have h := (le_abs_self _).trans (hH M u γ hγ.1 hγ.2)
    exact (mul_le_mul_of_nonneg_left h β.property.le).trans_eq (by ring)
  have he : ∀ᵐ γ ∂ν, GaussianSobolev.has_malliavin_derivative P W (e γ)
      (fun M => (β.val * e γ M) • g γ) := by
    filter_upwards [hgood] with γ hγ
    have hH₀ := hamiltonian_sobolev P W hW φ ε hEnv u.val k γ
    have hβH := sobolev_const_mul P W hW hH₀ β.val
    have hExp : MemLp (fun M => Real.exp (β.val * H₀ γ M)) 2 P := by
      apply (hG.const_mul a⁻¹).mono'
        (Real.continuous_exp.comp_aestronglyMeasurable hβH.1.aestronglyMeasurable)
      apply Eventually.of_forall
      intro M
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      have hh := heb γ hγ M
      exact (le_inv_mul_iff₀ ha).mpr hh
    have hD : MemLp (fun M => Real.exp (β.val * H₀ γ M) • (β.val • g γ)) 2 P :=
      hExp.smul (r := 2) (memLp_const (β.val • g γ) (p := ∞))
    have hs := sobolev_const_mul P W hW
      (GaussianSobolev.exponential_provider P W hW _ _ hβH hExp hD) a
    apply GaussianSobolev.has_derivative_congr hs EventuallyEq.rfl
    exact Eventually.of_forall fun M => by
      dsimp only [e]
      simp only [smul_smul]
      congr 1
      ring
  have hsm : Continuous (fun M : PolyModel β n => (smoothedModel M φ ε).val) :=
    (continuous_mollifiedEnvironment_input φ.toFun (mollifier_domain φ)
      ⟨ε.val, ε.property.1.le⟩).comp (continuous_subtype_val.comp continuous_subtype_val)
  have hHmeas : Continuous (fun z : JumpTimes (n - k.val) × PolyModel β n => H₀ z.1 z.2) :=
    (continuous_H_joint k).comp
      (((hsm.comp continuous_snd).prodMk (continuous_const (y := u.val))).prodMk continuous_fst)
  have hem : AEStronglyMeasurable (fun z : JumpTimes (n - k.val) × PolyModel β n => e z.1 z.2)
      (ν.prod P) := ((Real.continuous_exp.comp (hHmeas.const_mul β.val)).const_mul
        a).aestronglyMeasurable
  have hκ : Measurable κ := hχ.1.continuous.measurable.comp
    ((measurable_const.add (LocalNoise.continuous_jump _).measurable).div_const L.val)
  have hκb (γ) : 0 ≤ κ γ ∧ κ γ ≤ 1 := hχ.2.2.1 _
  have hw (γ) (M) : κ γ * e γ M =
      a * cutoffWeight (smoothedModel M φ ε) A χ L u k γ := by
    dsimp only [κ, e, H₀, cutoffWeight, weight]
    ring
  have hei (M : PolyModel β n) : Integrable (fun γ => κ γ * e γ M) ν := by
    simp_rw [hw]
    exact ((cutoff_integral_domain (smoothedModel M φ ε) A χ hχ L u k).1.const_mul a).integrableOn
  have hZ (M : PolyModel β n) : Z₀ M = ∫ γ, κ γ * e γ M ∂ν := by
    simp_rw [hw]
    rw [integral_const_mul]
    apply congrArg (a * ·)
    symm
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro γ hγ
    exact cutoff_support _ A χ hχ L u k γ (lt_of_not_ge hγ)
  have hbound : ∀ᵐ z : JumpTimes (n - k.val) × PolyModel β n ∂ν.prod P, e z.1 z.2 ≤ G z.2 :=
    (Measure.quasiMeasurePreserving_fst.ae hgood).mono fun z hz => heb z.1 hz z.2
  obtain ⟨hF, hD⟩ := normalized_log_mixture_sobolev P W hW ν β.val K β.property hK.le e g κ
    hκ hκb hg.aestronglyMeasurable hgb he hem (fun γ M => mul_nonneg ha.le (Real.exp_nonneg _))
    hei Z₀ hZ (fun M => (Z_L M φ ε A χ hχ L u k).property) G hG hbound
    (cutoff_log_memLp_two P hB φ ε A χ hχ L u k)
  refine ⟨K, hK, _, hF, fun M => (hD M).2, fun M => ?_⟩
  constructor
  · simpa only [hw] using (hD M).1
  · simp_rw [hw]
    rfl

/-- The cutoff Sobolev derivative is the quenched mean of the energy
loading; Z, `eq:bulk-Malliavin-derivative`, `eq:terminal-Malliavin-derivative`. -/
theorem cutoff_free_energy_gradient {β : PositiveReal} {n : ℕ}
    (P : Measure (PolyModel β n)) [IsProbabilityMeasure P]
    (hB : ∀ i, IsTwoSidedBrownianReal (fun M => M.val.val i) P)
    (W : LocalNoise.Noise n → PolyModel β n → ℝ) (hW : IsIsonormalProcess P W)
    (φ : RealMollifier) (ε : Scale)
    (hEnv : ∀ i t, W (PiLp.single 2 i (φ.intervalTest ⟨ε.val, ε.property.1⟩ t)) =ᵐ[P]
      fun M => (smoothedModel M φ ε).val i t)
    (A : ℝ≥0) (χ : ℝ → ℝ) (hχ : StationaryOneLevel.is_cutoff_profile χ)
    (L : StationaryOneLevel.CutoffScale A) (u : Icc (-(A : ℝ)) A)
    (k : Fin (n + 1)) :
    let g := LocalNoise.loading (φ.intervalTest ⟨ε.val, ε.property.1⟩) u.val k
    ∃ K : ℝ, 0 < K ∧ ∃ D : PolyModel β n → LocalNoise.Noise n,
      GaussianSobolev.has_malliavin_derivative P W (fun M => F_L M φ ε A χ hχ L u k) D ∧
      (∀ M, ‖D M‖ ≤ K) ∧ ∀ M,
        Integrable g (Q_L M φ ε A χ hχ L u k) ∧
        D M = ∫ γ, g γ ∂Q_L M φ ε A χ hχ L u k := by
  let g := LocalNoise.loading (φ.intervalTest ⟨ε.val, ε.property.1⟩) u.val k
  obtain ⟨K, hK, D, hD, hDb, hi⟩ := cutoff_free_energy_sobolev P hB W hW φ ε hEnv A χ hχ L u k
  refine ⟨K, hK, D, hD, hDb, fun M => ?_⟩
  let V := {γ : JumpTimes (n - k.val) | jump γ (Fin.last (n - k.val)) ≤ 2 * L.val + A}
  have hV : MeasurableSet V := measurableSet_le (LocalNoise.continuous_jump _).measurable
    measurable_const
  let a := normalization β (n - k.val)
  let w := cutoffWeight (smoothedModel M φ ε) A χ L u k
  have ha : a ≠ 0 := inv_ne_zero (pow_ne_zero _ β.property.ne')
  have hz (γ : JumpTimes (n - k.val)) (hγ : γ ∉ V) : w γ = 0 :=
    cutoff_support _ A χ hχ L u k γ (lt_of_not_ge hγ)
  have hind : V.indicator (fun γ => (a * w γ) • g γ) = fun γ => (a * w γ) • g γ := by
    funext γ
    by_cases hγ : γ ∈ V
    · exact indicator_of_mem hγ _
    · rw [indicator_of_notMem hγ, hz γ hγ, mul_zero, zero_smul]
  have hi' : Integrable (fun γ => (a * w γ) • g γ) (reference β (n - k.val)) := by
    rw [← hind]
    exact (integrable_indicator_iff hV).mpr (hi M).1
  have hwi : Integrable (fun γ => w γ • g γ) (reference β (n - k.val)) := by
    apply (integrable_fun_smul_iff ha _).mp
    simpa only [mul_smul] using hi'
  have hlaw := cutoff_law_integral_smul (smoothedModel M φ ε) A χ hχ L u k g hwi
  refine ⟨hlaw.1, ?_⟩
  calc
    D M = (Z_L M φ ε A χ hχ L u k).val⁻¹ •
        ∫ γ in V, (a * w γ) • g γ ∂reference β (n - k.val) := (hi M).2
    _ = (Z_L M φ ε A χ hχ L u k).val⁻¹ •
        ∫ γ, (a * w γ) • g γ ∂reference β (n - k.val) := by
      rw [setIntegral_eq_integral_of_forall_compl_eq_zero
        (fun γ hγ => by rw [hz γ hγ, mul_zero, zero_smul])]
    _ = (a / (Z_L M φ ε A χ hχ L u k).val) •
        ∫ γ, w γ • g γ ∂reference β (n - k.val) := by
      have hs : (∫ γ, (a * w γ) • g γ ∂reference β (n - k.val)) =
          a • ∫ γ, w γ • g γ ∂reference β (n - k.val) := by
        simp_rw [mul_smul]
        exact integral_smul a _
      rw [hs, smul_smul]
      apply congrArg (fun r : ℝ => r • ∫ γ, w γ • g γ ∂reference β (n - k.val))
      rw [div_eq_mul_inv, mul_comm a]
    _ = ∫ γ, g γ ∂Q_L M φ ε A χ hχ L u k := hlaw.2.symm

/-- The multilevel chain rule holds on the common cutoff domain, with a
polynomial bound on the test and its derivative;
Z, `eq:multilevel-chain-rule`, `lem:mollified-ibp`. -/
theorem cutoff_test_sobolev {β : PositiveReal} {n m : ℕ}
    (P : Measure (PolyModel β n)) [IsProbabilityMeasure P]
    (hB : ∀ i, IsTwoSidedBrownianReal (fun M => M.val.val i) P)
    (W : LocalNoise.Noise n → PolyModel β n → ℝ) (hW : IsIsonormalProcess P W)
    (φ : RealMollifier) (ε : Scale)
    (hEnv : ∀ i t, W (PiLp.single 2 i (φ.intervalTest ⟨ε.val, ε.property.1⟩ t)) =ᵐ[P]
      fun M => (smoothedModel M φ ε).val i t)
    (A : ℝ≥0) (χ : ℝ → ℝ) (hχ : StationaryOneLevel.is_cutoff_profile χ)
    (L : StationaryOneLevel.CutoffScale A) (y : Fin m → Icc (-(A : ℝ)) A)
    (k : Fin m → Fin (n + 1)) (f : BoundedGradientTest m) :
    ∃ D : Fin m → PolyModel β n → LocalNoise.Noise n,
      (∀ j, GaussianSobolev.has_malliavin_derivative P W
        (fun M => F_L M φ ε A χ hχ L (y j) (k j)) (D j)) ∧
      (∀ j M, Integrable
        (LocalNoise.loading (φ.intervalTest ⟨ε.val, ε.property.1⟩) (y j).val (k j))
        (Q_L M φ ε A χ hχ L (y j) (k j)) ∧
        D j M = ∫ γ, LocalNoise.loading (φ.intervalTest ⟨ε.val, ε.property.1⟩) (y j).val (k j) γ
          ∂Q_L M φ ε A χ hχ L (y j) (k j)) ∧
      GaussianSobolev.has_malliavin_derivative P W
        (fun M => f.val (Fvec_L M φ ε A χ hχ L y k))
        (fun M => ∑ j, testPartial f j (Fvec_L M φ ε A χ hχ L y k) • D j M) ∧
      ∃ C : ℝ, 0 < C ∧ ∀ M,
        |f.val (Fvec_L M φ ε A χ hχ L y k)| +
          ‖∑ j, testPartial f j (Fvec_L M φ ε A χ hχ L y k) • D j M‖ ≤ C * (1 + envelope M) := by
  classical
  choose K hK D hD hDb hGrad using fun j =>
    cutoff_free_energy_gradient P hB W hW φ ε hEnv A χ hχ L (y j) (k j)
  have hchain := GaussianSobolev.chain_provider P W hW
    (fun j M => F_L M φ ε A χ hχ L (y j) (k j)) D hD f
  obtain ⟨B₀, hB₀⟩ := f.property.2
  let B : ℝ≥0 := ⟨max B₀ 0, le_max_right _ _⟩
  have hfder (v : Fin m → ℝ) : ‖fderiv ℝ f.val v‖ ≤ B := (hB₀ v).trans (le_max_left _ _)
  have hpart (j : Fin m) (v : Fin m → ℝ) : |testPartial f j v| ≤ B := by
    calc
      _ ≤ ‖fderiv ℝ f.val v‖ * ‖(Pi.single j (1 : ℝ) : Fin m → ℝ)‖ :=
        ContinuousLinearMap.le_opNorm _ _
      _ ≤ B := by simpa only [Pi.norm_single, norm_one, mul_one] using hfder v
  let CD : ℝ := B * ∑ j, K j
  have hCD : 0 ≤ CD := mul_nonneg B.coe_nonneg (Finset.sum_nonneg fun j _ => (hK j).le)
  have hd (M : PolyModel β n) :
      ‖∑ j, testPartial f j (Fvec_L M φ ε A χ hχ L y k) • D j M‖ ≤ CD := by
    apply (norm_sum_le _ _).trans
    dsimp only [CD]
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j _
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul (hpart j _) (hDb j M) (norm_nonneg _) B.coe_nonneg
  choose b hb hlog using fun j => cutoff_log_bound φ ε A χ hχ L (y j) (k j)
  let C₁ := (∑ j, β.val⁻¹ * b j) + 1
  have hC₁ : 0 < C₁ := add_pos_of_nonneg_of_pos
    (Finset.sum_nonneg fun j _ => mul_nonneg (inv_pos.mpr β.property).le (hb j).le) zero_lt_one
  have hF (j : Fin m) (M : PolyModel β n) :
      |F_L M φ ε A χ hχ L (y j) (k j)| ≤ C₁ * (1 + envelope M) := by
    have he : 0 ≤ 1 + envelope M := add_nonneg zero_le_one ENNReal.toReal_nonneg
    have hc : β.val⁻¹ * b j ≤ C₁ :=
      (Finset.single_le_sum (fun i _ => mul_nonneg (inv_pos.mpr β.property).le (hb i).le)
        (Finset.mem_univ j)).trans (le_add_of_nonneg_right zero_le_one)
    rw [F_L, abs_mul, abs_of_pos (inv_pos.mpr β.property)]
    exact (mul_le_mul_of_nonneg_left (hlog j M) (inv_pos.mpr β.property).le).trans
      (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hc he)
  have hLip : LipschitzWith B f.val := lipschitzWith_of_nnNorm_fderiv_le
    (f.property.1.differentiable one_ne_zero) (fun v => by exact_mod_cast hfder v)
  let C := B * C₁ + |f.val 0| + CD + 1
  have hC : 0 < C := by dsimp only [C]; positivity
  refine ⟨D, hD, hGrad, hchain, C, hC, fun M => ?_⟩
  have hv : ‖Fvec_L M φ ε A χ hχ L y k‖ ≤ C₁ * (1 + envelope M) :=
    (pi_norm_le_iff_of_nonneg (mul_nonneg hC₁.le (by positivity))).mpr fun j => by
      simpa only [Real.norm_eq_abs, Fvec_L] using hF j M
  have ht := hLip.norm_sub_le (Fvec_L M φ ε A χ hχ L y k) 0
  have hn := norm_sub_norm_le (f.val (Fvec_L M φ ε A χ hχ L y k)) (f.val 0)
  simp only [sub_zero, Real.norm_eq_abs] at ht hn
  have he : 0 ≤ envelope M := ENNReal.toReal_nonneg
  have hm := mul_le_mul_of_nonneg_left hv B.coe_nonneg
  have hc := mul_nonneg (add_nonneg (abs_nonneg (f.val 0)) hCD) he
  dsimp only [C]
  nlinarith only [ht, hn, hm, hd M, hc, he]

/-- The normalized cutoff density is the centered Hamiltonian exponential;
Z, the density in `eq:bulk-cancellation`, `eq:terminal-cancellation`. -/
theorem cutoff_density_exponential {β : PositiveReal} {n : ℕ}
    (M : PolyModel β n) (φ : RealMollifier) (ε : Scale)
    (A : ℝ≥0) (χ : ℝ → ℝ) (hχ : StationaryOneLevel.is_cutoff_profile χ)
    (L : StationaryOneLevel.CutoffScale A) (u : Icc (-(A : ℝ)) A)
    (k : Fin (n + 1)) (γ : JumpTimes (n - k.val)) :
    cutoffDensity (smoothedModel M φ ε) A χ hχ L u k γ =
      (normalization β (n - k.val) *
        StationaryOneLevel.scaledCutoff χ L (u.val + jump γ (Fin.last (n - k.val)))) *
          Real.exp (β.val * (H (smoothedModel M φ ε).val u.val k γ - F_L M φ ε A χ hχ L u k)) := by
  have hz := (Z_L M φ ε A χ hχ L u k).property
  unfold F_L
  rw [mul_sub, ← mul_assoc β.val β.val⁻¹, mul_inv_cancel₀ β.property.ne', one_mul,
    Real.exp_sub, Real.exp_log hz]
  unfold cutoffDensity cutoffWeight weight Z_L
  ring

/-- The centered Hamiltonian exponential has a common linear-exponential
envelope on the finite terminal window; R, `LP_logZRL`, Z, `lem:mollified-ibp`. -/
theorem centered_exponential_bound {β : PositiveReal} {n : ℕ}
    (φ : RealMollifier) (ε : Scale) (A : ℝ≥0) (χ : ℝ → ℝ)
    (hχ : StationaryOneLevel.is_cutoff_profile χ)
    (L : StationaryOneLevel.CutoffScale A) (u : Icc (-(A : ℝ)) A)
    (k : Fin (n + 1)) :
    ∃ R c : ℝ, 0 < R ∧ 0 < c ∧
      ∀ (M : PolyModel β n) (γ : JumpTimes (n - k.val)), γ ∈ closedSimplex (n - k.val) →
        jump γ (Fin.last (n - k.val)) ≤ 2 * L.val + A →
        Real.exp (β.val * (H (smoothedModel M φ ε).val u.val k γ - F_L M φ ε A χ hχ L u k)) ≤
          R * Real.exp (c * envelope M) := by
  have hL : 0 < L.val := lt_trans (by positivity : (0 : ℝ) < A + 1) L.property
  have hT : 0 ≤ 2 * L.val + (A : ℝ) := by positivity
  obtain ⟨C, hC, hH⟩ := compact_energy_bound (β := β) φ ε A (2 * L.val + A) hT k
  obtain ⟨a, b, ha, hb, hZ⟩ := cutoff_partition_lower (β := β) φ ε A χ hχ k
  refine ⟨Real.exp (-Real.log a), β.val * C + b, Real.exp_pos _,
    add_pos (mul_pos β.property hC) hb, fun M γ hγ ht => ?_⟩
  have hl := Real.log_le_log (mul_pos ha (Real.exp_pos _)) (hZ M L u)
  rw [Real.log_mul ha.ne' (Real.exp_pos _).ne', Real.log_exp] at hl
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  unfold F_L
  rw [mul_sub, ← mul_assoc β.val β.val⁻¹, mul_inv_cancel₀ β.property.ne', one_mul]
  have hh := mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hH M u γ hγ ht)) β.property.le
  linarith only [hl, hh]

/-- The normalized density has its centered energy derivative in the
Sobolev graph, with a common exponential bound;
Z, `eq:bulk-cancellation`, `eq:terminal-cancellation`, `lem:mollified-ibp`. -/
theorem cutoff_density_sobolev {β : PositiveReal} {n : ℕ}
    (P : Measure (PolyModel β n)) [IsProbabilityMeasure P]
    (hB : ∀ i, IsTwoSidedBrownianReal (fun M => M.val.val i) P)
    (W : LocalNoise.Noise n → PolyModel β n → ℝ) (hW : IsIsonormalProcess P W)
    (φ : RealMollifier) (ε : Scale)
    (hEnv : ∀ i t, W (PiLp.single 2 i (φ.intervalTest ⟨ε.val, ε.property.1⟩ t)) =ᵐ[P]
      fun M => (smoothedModel M φ ε).val i t)
    (A : ℝ≥0) (χ : ℝ → ℝ) (hχ : StationaryOneLevel.is_cutoff_profile χ)
    (L : StationaryOneLevel.CutoffScale A) (u : Icc (-(A : ℝ)) A)
    (k : Fin (n + 1)) (D : PolyModel β n → LocalNoise.Noise n)
    (hF : GaussianSobolev.has_malliavin_derivative P W (fun M => F_L M φ ε A χ hχ L u k) D)
    (K : ℝ) (hK : 0 < K) (hDb : ∀ M, ‖D M‖ ≤ K) :
    let ν := (reference β (n - k.val)).restrict
      {γ | jump γ (Fin.last (n - k.val)) ≤ 2 * L.val + A}
    let g := LocalNoise.loading (φ.intervalTest ⟨ε.val, ε.property.1⟩) u.val k
    let ρ := fun γ M => cutoffDensity (smoothedModel M φ ε) A χ hχ L u k γ
    ∃ R b c : ℝ, 0 < R ∧ 0 ≤ b ∧ 0 < c ∧ ∀ᵐ γ ∂ν,
      GaussianSobolev.has_malliavin_derivative P W (ρ γ)
        (fun M => (β.val * ρ γ M) • (g γ - D M)) ∧
      ∀ M, 0 ≤ ρ γ M ∧ ρ γ M ≤ R * Real.exp (c * envelope M) ∧
        ‖(β.val * ρ γ M) • (g γ - D M)‖ ≤ b * ρ γ M := by
  let T : ℝ := 2 * L.val + A
  let Ks : ℝ := (2 * (n - k.val : ℕ) + 1) * ((A : ℝ) + T + 1)
  have hL : 0 < L.val := lt_trans (by positivity : (0 : ℝ) < A + 1) L.property
  have hKs : 0 < Ks := by dsimp only [Ks, T]; positivity
  let a := normalization β (n - k.val)
  have ha : 0 < a := inv_pos.mpr (pow_pos β.property _)
  obtain ⟨R, c, hR, hc, hb⟩ := centered_exponential_bound (β := β) φ ε A χ hχ L u k
  have hG : MemLp (fun M : PolyModel β n => R * Real.exp (c * envelope M)) 2 P := by
    simpa only [pow_zero, one_mul] using (envelope_memLp_two P hB 0 c).const_mul R
  refine ⟨a * R, β.val * (Ks + K), c, mul_pos ha hR,
    mul_nonneg β.property.le (add_pos hKs hK).le, hc, ?_⟩
  have hV : MeasurableSet {γ : JumpTimes (n - k.val) | jump γ (Fin.last (n - k.val)) ≤ T} :=
    measurableSet_le (LocalNoise.continuous_jump _).measurable measurable_const
  filter_upwards [ae_restrict_of_ae (reference_ae_closedSimplex β (n - k.val)), ae_restrict_mem hV]
    with γ hγ ht
  let g := LocalNoise.loading (φ.intervalTest ⟨ε.val, ε.property.1⟩) u.val k γ
  let ρ := fun M : PolyModel β n => cutoffDensity (smoothedModel M φ ε) A χ hχ L u k γ
  have hg : ‖g‖ ≤ Ks := compact_loading_bound φ ε A T k u γ hγ ht
  have hH := hamiltonian_sobolev P W hW φ ε hEnv u.val k γ
  have hY := sobolev_const_mul P W hW (sobolev_sub P W hW hH hF) β.val
  have he : MemLp (fun M => Real.exp
      (β.val * (H (smoothedModel M φ ε).val u.val k γ - F_L M φ ε A χ hχ L u k))) 2 P :=
    hG.mono' (Real.continuous_exp.comp_aestronglyMeasurable hY.1.aestronglyMeasurable)
      (Eventually.of_forall fun M => by
        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        exact hb M γ hγ ht)
  have hs := normalized_density_sobolev P W hW β.val
    (a * StationaryOneLevel.scaledCutoff χ L (u.val + jump γ (Fin.last (n - k.val))))
    (max ‖g‖ K) β.property g hH hF (le_max_left _ _)
    (Eventually.of_forall fun M => (hDb M).trans (le_max_right _ _)) he
  have heq (M : PolyModel β n) := (cutoff_density_exponential M φ ε A χ hχ L u k γ).symm
  refine ⟨GaussianSobolev.has_derivative_congr hs (Eventually.of_forall heq)
    (Eventually.of_forall fun M => by dsimp only; rw [heq M]), fun M => ?_⟩
  have hn : 0 ≤ ρ M := (cutoff_probability (smoothedModel M φ ε) A χ hχ L u k).1 γ
  refine ⟨hn, ?_, ?_⟩
  · rw [cutoff_density_exponential]
    have hκ := hχ.2.2.1 ((u.val + jump γ (Fin.last (n - k.val))) / L.val)
    exact (mul_le_mul (mul_le_of_le_one_right ha.le hκ.2) (hb M γ hγ ht)
      (Real.exp_nonneg _) ha.le).trans_eq (by ring)
  · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg β.property.le hn)]
    have hd := (norm_sub_le g (D M)).trans (add_le_add hg (hDb M))
    exact (mul_le_mul_of_nonneg_left hd (mul_nonneg β.property.le hn)).trans_eq (by ring)

/-- The actual common-cutoff test times the normalized density lies in the
Gaussian integration-by-parts domain, with one endpoint-independent
second-moment majorant; Z, `lem:mollified-ibp`. -/
theorem cutoff_product_sobolev {β : PositiveReal} {n m : ℕ}
    (P : Measure (PolyModel β n)) [IsProbabilityMeasure P]
    (hB : ∀ i, IsTwoSidedBrownianReal (fun M => M.val.val i) P)
    (W : LocalNoise.Noise n → PolyModel β n → ℝ) (hW : IsIsonormalProcess P W)
    (φ : RealMollifier) (ε : Scale)
    (hEnv : ∀ i t, W (PiLp.single 2 i (φ.intervalTest ⟨ε.val, ε.property.1⟩ t)) =ᵐ[P]
      fun M => (smoothedModel M φ ε).val i t)
    (A : ℝ≥0) (χ : ℝ → ℝ) (hχ : StationaryOneLevel.is_cutoff_profile χ)
    (L : StationaryOneLevel.CutoffScale A) (y : Fin m → Icc (-(A : ℝ)) A)
    (k : Fin m → Fin (n + 1)) (f : BoundedGradientTest m) (x : Icc (-(A : ℝ)) A) :
    let ν := (reference β n).restrict {γ | jump γ (Fin.last n) ≤ 2 * L.val + A}
    let T := fun M => f.val (Fvec_L M φ ε A χ hχ L y k)
    let g := LocalNoise.loading (φ.intervalTest ⟨ε.val, ε.property.1⟩) x.val 0
    let ρ := fun γ M => cutoffDensity (smoothedModel M φ ε) A χ hχ L x 0 γ
    ∃ D : Fin m → PolyModel β n → LocalNoise.Noise n,
      ∃ Dx : PolyModel β n → LocalNoise.Noise n,
      (∀ j, GaussianSobolev.has_malliavin_derivative P W
        (fun M => F_L M φ ε A χ hχ L (y j) (k j)) (D j)) ∧
      (∀ j M, Integrable (LocalNoise.loading (φ.intervalTest ⟨ε.val, ε.property.1⟩) (y j).val (k j))
        (Q_L M φ ε A χ hχ L (y j) (k j)) ∧
        D j M = ∫ η, LocalNoise.loading (φ.intervalTest ⟨ε.val, ε.property.1⟩) (y j).val (k j) η
          ∂Q_L M φ ε A χ hχ L (y j) (k j)) ∧
      GaussianSobolev.has_malliavin_derivative P W (fun M => F_L M φ ε A χ hχ L x 0) Dx ∧
      (∀ M, Integrable g (Q_L M φ ε A χ hχ L x 0) ∧
        Dx M = ∫ γ, g γ ∂Q_L M φ ε A χ hχ L x 0) ∧
      ∃ G : PolyModel β n → ℝ, MemLp G 2 P ∧ ∀ᵐ γ ∂ν,
        let DG := fun M => ρ γ M • (∑ j, testPartial f j (Fvec_L M φ ε A χ hχ L y k) • D j M) +
          T M • ((β.val * ρ γ M) • (g γ - Dx M))
        GaussianSobolev.has_malliavin_derivative P W (fun M => T M * ρ γ M) DG ∧
          ∀ M, |T M * ρ γ M| + ‖DG M‖ ≤ G M := by
  obtain ⟨D, hD, hGrad, hT, C, hC, hTb⟩ := cutoff_test_sobolev P hB W hW φ ε hEnv A χ hχ L y k f
  obtain ⟨Kx, hKx, Dx, hDx, hDxb, hDxGrad⟩ :=
    cutoff_free_energy_gradient P hB W hW φ ε hEnv A χ hχ L x 0
  obtain ⟨R, b, c, hR, hb, hc, hρ⟩ := cutoff_density_sobolev P hB W hW φ ε hEnv A χ hχ L x 0 Dx hDx
    Kx hKx hDxb
  let G := fun M : PolyModel β n => ((1 + b) * R * C) *
    ((1 + envelope M) ^ 1 * Real.exp (c * envelope M))
  refine ⟨D, Dx, hD, hGrad, hDx, hDxGrad, G, (envelope_memLp_two P hB 1 c).const_mul _, ?_⟩
  filter_upwards [hρ] with γ hργ
  exact localized_test_density_product_sobolev P W hW hT hργ.1 C R b c 1 hR.le hb
    (envelope_memLp_two P hB 1 c) (by simpa only [pow_one] using hTb) hργ.2

/-- The continuous spatial insertion is integrable under every cutoff
quenched law, including exceptional environments; Z, `lem:mollified-ibp`. -/
theorem cutoff_velocity_integrable {β : PositiveReal} {n : ℕ}
    (M : PolyModel β n) (φ : RealMollifier) (ε : Scale)
    (A : ℝ≥0) (χ : ℝ → ℝ) (hχ : StationaryOneLevel.is_cutoff_profile χ)
    (L : StationaryOneLevel.CutoffScale A) (x : Icc (-(A : ℝ)) A) :
    Integrable (velocityε M φ ε x.val 0) (Q_L M φ ε A χ hχ L x 0) := by
  classical
  let T : ℝ := 2 * L.val + A
  have hcont (i : Fin (n + 1)) : Continuous (noiseε M φ ε i) :=
    (LocalNoise.noise_continuous φ ε i).comp (continuous_const.prodMk continuous_id)
  choose R hR using fun i => (isCompact_Icc (a := x.val) (b := x.val +
    T)).exists_bound_of_continuousOn (hcont i).continuousOn
  let C₀ := (∑ i, |R i|) + 1
  have hC₀ : 0 < C₀ := add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun i _ => abs_nonneg _)
    zero_lt_one
  have hb (i : Fin (n + 1)) (t : ℝ) (ht : t ∈ Icc x.val (x.val + T)) : |noiseε M φ ε i t| ≤ C₀ :=
    (hR i t ht).trans ((le_abs_self _).trans
      ((Finset.single_le_sum (fun j _ => abs_nonneg (R j)) (Finset.mem_univ i)).trans
        (le_add_of_nonneg_right zero_le_one)))
  let C : ℝ := (2 * (n : ℝ) + 1) * C₀
  have hv (γ : JumpTimes n) (hγ : γ ∈ closedSimplex n)
      (ht : jump γ (Fin.last n) ≤ T) : |velocityε M φ ε x.val 0 γ| ≤ C := by
    have hn (i : Fin (n + 1)) (j : Fin (n + 1)) : |noiseε M φ ε i (x.val + jump γ j)| ≤ C₀ :=
      hb i _ ⟨by linarith only [(jump_bounds hγ j).1],
        by linarith only [(jump_bounds hγ j).2, ht]⟩
    rw [LocalNoise.velocity_formula M φ ε x.val (0 : Fin (n + 1)) γ]
    simp only [Fin.val_zero, Nat.sub_zero, Nat.zero_add]
    apply (abs_add_le _ _).trans
    have hs : |∑ j : Fin n, (noiseε M φ ε ⟨j.val, by omega⟩ (x.val + jump γ j.succ) -
        noiseε M φ ε ⟨j.val, by omega⟩ (x.val + jump γ j.castSucc))| ≤ (n : ℝ) * (2 * C₀) := by
      apply (Finset.abs_sum_le_sum_abs _ _).trans
      calc
        _ ≤ ∑ _j : Fin n, (2 * C₀) := Finset.sum_le_sum fun j _ =>
          (abs_sub _ _).trans (by
            have hleft := hn ⟨j.val, by omega⟩ j.succ
            have hright := hn ⟨j.val, by omega⟩ j.castSucc
            linarith only [hleft, hright])
        _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact (add_le_add (hn _ _) hs).trans_eq (by dsimp only [C]; ring)
  let w : JumpTimes n → ℝ := cutoffWeight (smoothedModel M φ ε) A χ L x (0 : Fin (n + 1))
  have hiw : Integrable w (reference β n) := (cutoff_integral_domain (smoothedModel M φ ε) A χ hχ L
    x 0).1
  have hvm : Continuous (fun γ : JumpTimes n => velocityε M φ ε x.val 0 γ) :=
    (LocalNoise.velocity_continuous φ ε x.val 0).comp (continuous_const.prodMk continuous_id)
  have hi : Integrable (fun γ => w γ * velocityε M φ ε x.val 0 γ) (reference β n) := by
    have hm : AEStronglyMeasurable (fun γ : JumpTimes n => w γ * velocityε M φ ε x.val 0 γ)
      (reference β n) := by
      simpa only [Pi.mul_def, w, Fin.val_zero, Nat.sub_zero] using!
        ((cutoff_weight_continuous _ A χ hχ L x 0).mul hvm).aestronglyMeasurable
    apply (hiw.const_mul C).mono' hm
    filter_upwards [reference_ae_closedSimplex β n] with γ hγ
    change ‖w γ * velocityε M φ ε x.val 0 γ‖ ≤ C * w γ
    by_cases ht : jump γ (Fin.last n) ≤ T
    · have hw : 0 ≤ w γ := mul_nonneg (hχ.2.2.1 _).1 (Real.exp_nonneg _)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hw]
      exact (mul_le_mul_of_nonneg_left (hv γ hγ ht) hw).trans_eq (mul_comm _ _)
    · have hz : w γ = 0 := cutoff_support _ A χ hχ L x 0 γ (lt_of_not_ge ht)
      rw [hz, zero_mul, mul_zero, norm_zero]
  exact (cutoff_law_integral_smul (smoothedModel M φ ε) A χ hχ L x 0 _
    (by simpa only [smul_eq_mul, w, Fin.val_zero, Nat.sub_zero] using! hi)).1

/-- The normalized cutoff density is jointly measurable in the model and
the replica; Z, `lem:mollified-ibp`, before signed Fubini. -/
theorem cutoff_density_measurable {β : PositiveReal} {n : ℕ}
    (φ : RealMollifier) (ε : Scale) (A : ℝ≥0) (χ : ℝ → ℝ)
    (hχ : StationaryOneLevel.is_cutoff_profile χ)
    (L : StationaryOneLevel.CutoffScale A) (x : Icc (-(A : ℝ)) A) (k : Fin (n + 1)) :
    Measurable (fun z : PolyModel β n × JumpTimes (n - k.val) =>
      cutoffDensity (smoothedModel z.1 φ ε) A χ hχ L x k z.2) := by
  exact (((cutoff_weight_joint_continuous φ ε A χ hχ L x k).measurable.const_mul
    (normalization β (n - k.val))).div
      ((cutoff_partition_measurable φ ε A χ hχ L x k).1.comp measurable_fst))

private theorem integral_density_restrict {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (ρ f : Ω → ℝ) (V : Set Ω)
    (hm : Measurable ρ) (hn : ∀ a, 0 ≤ ρ a) (hz : ∀ a ∉ V, ρ a = 0)
    (hf : Integrable f (μ.withDensity (fun a => ENNReal.ofReal (ρ a)))) :
    IntegrableOn (fun a => ρ a * f a) V μ ∧
      (∫ a, f a ∂μ.withDensity (fun a => ENNReal.ofReal (ρ a))) =
        ∫ a in V, ρ a * f a ∂μ := by
  have hi : Integrable (fun a => ρ a * f a) μ := by
    rw [integrable_withDensity_iff_integrable_smul₀' hm.aemeasurable.ennreal_ofReal
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)] at hf
    simpa only [ENNReal.toReal_ofReal (hn _), smul_eq_mul] using hf
  refine ⟨hi.integrableOn, ?_⟩
  rw [integral_withDensity_eq_integral_toReal_smul₀ hm.aemeasurable.ennreal_ofReal
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (hn _), smul_eq_mul]
  symm
  exact setIntegral_eq_integral_of_forall_compl_eq_zero fun a ha => by rw [hz a ha, zero_mul]

/-- A cutoff quenched integral is its normalized reference integral on the
finite terminal window; Z, `eq:Q`, `lem:mollified-ibp`. -/
theorem cutoff_integral_density {β : PositiveReal} {n : ℕ}
    (M : PolyModel β n) (φ : RealMollifier) (ε : Scale)
    (A : ℝ≥0) (χ : ℝ → ℝ) (hχ : StationaryOneLevel.is_cutoff_profile χ)
    (L : StationaryOneLevel.CutoffScale A) (x : Icc (-(A : ℝ)) A)
    (k : Fin (n + 1)) (f : JumpTimes (n - k.val) → ℝ) (hf : Integrable f (Q_L M φ ε A χ hχ L x k)) :
    IntegrableOn (fun γ => cutoffDensity (smoothedModel M φ ε) A χ hχ L x k γ * f γ)
      {γ | jump γ (Fin.last (n - k.val)) ≤ 2 * L.val + A} (reference β (n - k.val)) ∧
    (∫ γ, f γ ∂Q_L M φ ε A χ hχ L x k) =
      ∫ γ in {γ | jump γ (Fin.last (n - k.val)) ≤ 2 * L.val + A},
        cutoffDensity (smoothedModel M φ ε) A χ hχ L x k γ * f γ ∂reference β (n - k.val) := by
  have hn := (cutoff_probability (smoothedModel M φ ε) A χ hχ L x k).1
  have hp : Measurable (fun γ : JumpTimes (n - k.val) => (M, γ)) :=
    measurable_const.prodMk measurable_id
  have hm := (cutoff_density_measurable (β := β) (n := n) φ ε A χ hχ L x k).comp hp
  apply integral_density_restrict _ _ f _ hm hn _ hf
  intro γ hγ
  change cutoffDensity (smoothedModel M φ ε) A χ hχ L x k γ = 0
  rw [cutoffDensity, cutoff_support _ A χ hχ L x k γ (lt_of_not_ge hγ), mul_zero, zero_div]

end PathLaws.StationaryOCY.BF.LocalDensity
