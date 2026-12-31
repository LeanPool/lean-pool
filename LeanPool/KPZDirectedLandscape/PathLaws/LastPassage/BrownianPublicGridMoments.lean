/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianPublicTwoTimeTail
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.MeasureTheory.Integral.Layercake
public import Mathlib.MeasureTheory.Function.LpSeminorm.SMul

/-! # Brownian public grid moments -/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace PathLaws.DL

/-- Layer cake for the stretched-exponential tail appearing in
`brownian_public_two_time_increment_tail`: every positive power is integrable,
and its nonnegative integral is bounded uniformly by the integrated tail. -/
theorem stretched_exponential_moment_bound
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (X : Ω → ℝ) (hX : AEMeasurable X μ) (hX0 : ∀ ω, 0 ≤ X ω)
    (K c p : ℝ) (hK : 0 ≤ K) (hc : 0 < c) (hp : 0 < p)
    (htail : ∀ m : ℝ, 0 < m → μ {ω | m < X ω} ≤
      ENNReal.ofReal (K * Real.exp (-c * m ^ ((3 : ℝ) / 4)))) :
    Integrable (fun ω => X ω ^ p) μ ∧
      IntegrableOn (fun a : ℝ => K * Real.exp (-c * a ^ (((3 : ℝ) / 4) / p))) (Ioi 0) ∧
      (∫⁻ ω, ENNReal.ofReal (X ω ^ p) ∂μ) ≤
        ∫⁻ a in Ioi (0 : ℝ), ENNReal.ofReal
          (K * Real.exp (-c * a ^ (((3 : ℝ) / 4) / p))) := by
  have hpmeas : AEMeasurable (fun ω => X ω ^ p) μ := hX.pow_const p
  -- The explicit tail majorant is integrable on positive levels.
  have hg : IntegrableOn (fun a : ℝ => K * Real.exp (-c * a ^ (((3 : ℝ) / 4) / p))) (Ioi 0) := by
    have h := (integrableOn_rpow_mul_exp_neg_mul_rpow
      (p := ((3 : ℝ) / 4) / p) (s := 0)
      (by norm_num) (div_pos (by norm_num) hp) hc).const_mul K
    simpa only [IntegrableOn, Real.rpow_zero, one_mul] using h
  -- Apply layer cake to the power and compare its strict level sets.
  have hbound : (∫⁻ ω, ENNReal.ofReal (X ω ^ p) ∂μ) ≤
      ∫⁻ a in Ioi (0 : ℝ), ENNReal.ofReal
        (K * Real.exp (-c * a ^ (((3 : ℝ) / 4) / p))) := by
    rw [lintegral_eq_lintegral_meas_lt μ
      (Filter.Eventually.of_forall fun ω => Real.rpow_nonneg (hX0 ω) p) hpmeas]
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with a ha
    have ha' : 0 < a := ha
    have hroot : 0 < a ^ p⁻¹ := Real.rpow_pos_of_pos ha' _
    have hset : {ω | a < X ω ^ p} ⊆ {ω | a ^ p⁻¹ < X ω} := by
      intro ω hω
      apply (Real.rpow_lt_rpow_iff hroot.le (hX0 ω) hp).mp
      rwa [Real.rpow_inv_rpow ha'.le hp.ne']
    have he : (a ^ p⁻¹) ^ ((3 : ℝ) / 4) = a ^ (((3 : ℝ) / 4) / p) := by
      rw [← Real.rpow_mul ha'.le]
      congr 1
      ring
    simpa only [he] using (measure_mono hset).trans (htail (a ^ p⁻¹) hroot)
  -- Finiteness follows from integrability of the majorant.
  refine ⟨⟨hpmeas.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal
    (Filter.Eventually.of_forall fun ω => Real.rpow_nonneg (hX0 ω) p)).2 ?_⟩, hg, hbound⟩
  exact lt_of_le_of_lt hbound ((hasFiniteIntegral_iff_ofReal
    (Filter.Eventually.of_forall fun a => mul_nonneg hK (Real.exp_nonneg _))).1 hg.2)

/-- The real-valued probability tail in `brownian_public_two_time_increment_tail`
converts to the extended-nonnegative tail required by layer cake. -/
theorem stretched_exponential_moment_bound_of_real_tail
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : Ω → ℝ) (hX : AEMeasurable X μ) (hX0 : ∀ ω, 0 ≤ X ω)
    (K c p : ℝ) (hK : 0 ≤ K) (hc : 0 < c) (hp : 0 < p)
    (htail : ∀ m : ℝ, 0 < m → μ.real {ω | m < X ω} ≤
      K * Real.exp (-c * m ^ ((3 : ℝ) / 4))) :
    Integrable (fun ω => X ω ^ p) μ ∧
      IntegrableOn (fun a : ℝ => K * Real.exp (-c * a ^ (((3 : ℝ) / 4) / p))) (Ioi 0) ∧
      (∫⁻ ω, ENNReal.ofReal (X ω ^ p) ∂μ) ≤
        ∫⁻ a in Ioi (0 : ℝ), ENNReal.ofReal
          (K * Real.exp (-c * a ^ (((3 : ℝ) / 4) / p))) := by
  -- Finite probability mass identifies each real tail with its ENNReal value.
  apply stretched_exponential_moment_bound μ X hX hX0 K c p hK hc hp
  intro m hm
  rw [← ofReal_measureReal (measure_ne_top μ _)]
  exact ENNReal.ofReal_le_ofReal (htail m hm)


/-- The normalized stretched-exponential estimate in
`brownian_public_two_time_increment_tail` controls every positive-order
extended Lp seminorm by a finite constant depending only on the tail. -/
theorem stretched_exponential_eLpNorm_bound
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : Ω → ℝ) (hX : AEMeasurable X μ) (hX0 : ∀ ω, 0 ≤ X ω)
    (K c p : ℝ) (hK : 0 ≤ K) (hc : 0 < c) (hp : 0 < p)
    (htail : ∀ m : ℝ, 0 < m → μ.real {ω | m < X ω} ≤
      K * Real.exp (-c * m ^ ((3 : ℝ) / 4))) :
    let A := ∫⁻ a in Ioi (0 : ℝ), ENNReal.ofReal
      (K * Real.exp (-c * a ^ (((3 : ℝ) / 4) / p)))
    A ^ (1 / p) < ∞ ∧ MemLp X (ENNReal.ofReal p) μ ∧
      eLpNorm X (ENNReal.ofReal p) μ ≤ A ^ (1 / p) := by
  obtain ⟨_, hg, hbound⟩ :=
    stretched_exponential_moment_bound_of_real_tail μ X hX hX0 K c p hK hc hp htail
  -- The integrated tail and its positive root are finite.
  have hA : (∫⁻ a in Ioi (0 : ℝ), ENNReal.ofReal
      (K * Real.exp (-c * a ^ (((3 : ℝ) / 4) / p)))) < ∞ :=
    (hasFiniteIntegral_iff_ofReal
      (Filter.Eventually.of_forall fun a => mul_nonneg hK (Real.exp_nonneg _))).1 hg.2
  have hAroot := ENNReal.rpow_lt_top_of_nonneg (one_div_nonneg.mpr hp.le) hA.ne
  -- The definition of the seminorm is the root of the power integral.
  have heq : eLpNorm X (ENNReal.ofReal p) μ =
      (∫⁻ ω, ENNReal.ofReal (X ω ^ p) ∂μ) ^ (1 / p) := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ne_of_gt (ENNReal.ofReal_pos.mpr hp))
      ENNReal.ofReal_ne_top hX.aestronglyMeasurable, ENNReal.toReal_ofReal hp.le]
    congr 1
    apply lintegral_congr
    intro ω
    rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hX0 ω),
      ENNReal.ofReal_rpow_of_nonneg (hX0 ω) hp.le]
  have hnorm : eLpNorm X (ENNReal.ofReal p) μ ≤
      (∫⁻ a in Ioi (0 : ℝ), ENNReal.ofReal
        (K * Real.exp (-c * a ^ (((3 : ℝ) / 4) / p)))) ^ (1 / p) := by
    rw [heq]
    exact ENNReal.rpow_le_rpow hbound (one_div_nonneg.mpr hp.le)
  exact ⟨hAroot, (memLp_iff_eLpNorm_of_pos (ENNReal.ofReal_pos.mpr hp)).2
    (hnorm.trans_lt hAroot), hnorm⟩


/-- Scaling the normalized estimate from `stretched_exponential_eLpNorm_bound`
gives a uniform seminorm bound for any nonnegative scale, including zero. -/
theorem stretched_exponential_scaled_eLpNorm_bound
    (K c p : ℝ) (hK : 0 ≤ K) (hc : 0 < c) (hp : 0 < p) :
    ∃ C : ℝ≥0∞, C < ∞ ∧ ∀ {Ω : Type*} [MeasurableSpace Ω]
      (μ : Measure Ω) [IsProbabilityMeasure μ] (X : Ω → ℝ)
      (_hX : AEMeasurable X μ) (r : ℝ) (_hr : 0 ≤ r)
      (_hzero : r = 0 → ∀ᵐ ω ∂μ, X ω = 0)
      (_htail : ∀ m : ℝ, 0 < m → μ.real {ω | m * r < |X ω|} ≤
        K * Real.exp (-c * m ^ ((3 : ℝ) / 4))),
      MemLp X (ENNReal.ofReal p) μ ∧
        eLpNorm X (ENNReal.ofReal p) μ ≤ C * ENNReal.ofReal r := by
  let A := ∫⁻ a in Ioi (0 : ℝ), ENNReal.ofReal
    (K * Real.exp (-c * a ^ (((3 : ℝ) / 4) / p)))
  have hg : IntegrableOn (fun a : ℝ => K * Real.exp (-c * a ^ (((3 : ℝ) / 4) / p))) (Ioi 0) := by
    have h := (integrableOn_rpow_mul_exp_neg_mul_rpow
      (p := ((3 : ℝ) / 4) / p) (s := 0)
      (by norm_num) (div_pos (by norm_num) hp) hc).const_mul K
    simpa only [IntegrableOn, Real.rpow_zero, one_mul] using h
  have hA : A < ∞ := (hasFiniteIntegral_iff_ofReal
    (Filter.Eventually.of_forall fun a => mul_nonneg hK (Real.exp_nonneg _))).1 hg.2
  refine ⟨A ^ (1 / p), ENNReal.rpow_lt_top_of_nonneg (one_div_nonneg.mpr hp.le) hA.ne, ?_⟩
  intro Ω _ μ _ X hX r hr hzero htail
  rcases hr.eq_or_lt with hr0 | hr0
  · -- At zero scale the increment vanishes almost surely.
    have he : X =ᵐ[μ] (fun _ => (0 : ℝ)) := hzero hr0.symm
    have hn : eLpNorm X (ENNReal.ofReal p) μ = 0 := by
      rw [eLpNorm_congr_ae he]
      simp
    refine ⟨?_, ?_⟩
    · exact (memLp_congr_ae he).mpr MemLp.zero'
    · simp only [hn, zero_le]
  · -- Normalize the absolute increment and transfer the strict tail.
    let Z : Ω → ℝ := fun ω => |X ω| / r
    have hZ : AEMeasurable Z μ := by
      simpa only [Z, Real.norm_eq_abs] using hX.norm.div_const r
    have hZ0 (ω : Ω) : 0 ≤ Z ω := div_nonneg (abs_nonneg _) hr
    have ht (m : ℝ) (hm : 0 < m) : μ.real {ω | m < Z ω} ≤
        K * Real.exp (-c * m ^ ((3 : ℝ) / 4)) := by
      have he : {ω | m < Z ω} = {ω | m * r < |X ω|} := by
        ext ω
        simp only [Set.mem_ofPred_eq, Z, lt_div_iff₀ hr0]
      rw [he]
      exact htail m hm
    obtain ⟨_, hmem, hnorm⟩ := stretched_exponential_eLpNorm_bound μ Z hZ hZ0 K c p hK hc hp ht
    -- Rescale the absolute increment and use invariance under taking norms.
    have he : (fun ω => r * Z ω) = (fun ω => |X ω|) := by
      funext ω
      simp only [Z]
      field_simp
    have hm : MemLp (fun ω => |X ω|) (ENNReal.ofReal p) μ := by
      rw [← he]
      exact hmem.const_mul r
    have hnormX : eLpNorm (fun ω => |X ω|) (ENNReal.ofReal p) μ =
        eLpNorm X (ENNReal.ofReal p) μ := by
      simpa only [Real.norm_eq_abs] using eLpNorm_norm X hX.aestronglyMeasurable
    have hbound : eLpNorm X (ENNReal.ofReal p) μ ≤ A ^ (1 / p) * ENNReal.ofReal r := by
      rw [← hnormX, ← he]
      have hs := eLpNorm_const_smul r Z (ENNReal.ofReal p) μ
      change eLpNorm (fun ω => r * Z ω) (ENNReal.ofReal p) μ = _ at hs
      rw [hs, Real.eNorm_eq_ofReal_abs, abs_of_nonneg hr]
      simpa only [mul_comm] using mul_le_mul_left hnorm (ENNReal.ofReal r)
    exact ⟨(memLp_norm_iff hX.aestronglyMeasurable).mp (by simpa only [Real.norm_eq_abs] using hm),
      hbound⟩


/-- For a finite positive exponent, the Lp seminorm is the root of the
absolute moment, as in `lintegral_rpow_eNorm_eq_rpow_eLpNorm'`. -/
theorem memLp_absolute_moment {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (X : Ω → ℝ) (p : ℝ) (hp : 0 < p)
    (hX : MemLp X (ENNReal.ofReal p) μ) :
    Integrable (fun ω => |X ω| ^ p) μ ∧
    (∫⁻ ω, ENNReal.ofReal (|X ω| ^ p) ∂μ) =
      eLpNorm X (ENNReal.ofReal p) μ ^ p := by
  have he : (∫⁻ ω, ENNReal.ofReal (|X ω| ^ p) ∂μ) =
      ∫⁻ ω, ‖X ω‖ₑ ^ p ∂μ := by
    apply lintegral_congr
    intro ω
    rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp.le]
  -- The seminorm definition identifies the power integral exactly.
  have hn : (∫⁻ ω, ‖X ω‖ₑ ^ p ∂μ) = eLpNorm X (ENNReal.ofReal p) μ ^ p := by
    rw [eLpNorm_eq_eLpNorm' (ne_of_gt (ENNReal.ofReal_pos.mpr hp)) ENNReal.ofReal_ne_top
      hX.aestronglyMeasurable, ENNReal.toReal_ofReal hp.le]
    exact lintegral_rpow_eNorm_eq_rpow_eLpNorm' hp
  refine ⟨?_, he.trans hn⟩
  -- Finite Lp seminorm gives finite absolute pth moment.
  have hpow : AEMeasurable (fun ω => |X ω| ^ p) μ := by
    simpa only [Function.comp_def, Real.norm_eq_abs] using
      (Real.continuous_rpow_const hp.le).measurable.comp_aemeasurable hX.aemeasurable.norm
  refine ⟨hpow.aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall fun ω =>
      Real.rpow_nonneg (abs_nonneg (X ω)) p)).2 ?_⟩
  rw [he, hn]
  exact ENNReal.rpow_lt_top_of_nonneg hp.le hX.eLpNorm_lt_top.ne

/-- A finite Brownian grid readout is almost everywhere measurable
by `IsTwoSidedBrownianReal.aemeasurable_and_zero_provider` and
`measurable_lastPassage_profiles`. -/
theorem brownian_public_grid_readout_aemeasurable
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (B : ℤ → Ω → C(ℝ, ℝ)) (hB : ∀ i, IsTwoSidedBrownianReal (B i) μ)
    (b n x y t s : ℝ) (ℓ k : ℤ)
    (hb : 0 < b) (hn : 1 ≤ n) (hgap : 1 / b ≤ s - t)
    (hu : s - t ≤ 2 * b) (hx : |x| ≤ b) (hy : |y| ≤ b)
    (hscale : 2 * n ^ (-(1 : ℝ) / 3) * (2 * b + 1) ≤ 1 / (2 * b))
    (hℓ : (ℓ : ℝ) = -n * t) (hk : (k : ℝ) = -n * s) :
    AEMeasurable (brownianPublicGridReadout B b n x y t s ℓ k
      hb hn hgap hu hx hy hscale hℓ hk) μ := by
  -- Measurability of the finite family transfers through last passage.
  have hrows : ∀ i, AEMeasurable (B i) μ :=
    fun i => (hB i).aemeasurable_and_zero_provider.1
  have hlast := (measurable_lastPassage_profiles
    ⟨(t + 2 * x * n ^ (-(1 : ℝ) / 3), s + 2 * y * n ^ (-(1 : ℝ) / 3)),
      grid_physical_endpoints_ordered b n x y t s hb hn hgap hu hx hy hscale⟩).comp_aemeasurable
      (AEMeasurable.of_eval fun i : Fin ((ℓ - k).toNat + 1) => hrows (ℓ - i.val))
  -- The centering and deterministic multiplier preserve measurability.
  exact aemeasurable_const.mul (hlast.sub aemeasurable_const)

/-- The actual temporal grid increment has a uniform Lp bound, by
`brownian_public_two_time_increment_tail` and layer cake. The exponent p may
be any real number at least one. -/
theorem brownian_public_grid_increment_memLp (b : ℝ) (hb : 0 < b)
    (p : ℝ) (hp : 1 ≤ p) :
    ∃ C : ℝ≥0∞, C < ∞ ∧
    ∀ (n x y t s t' s' : ℝ) (ℓ k ℓ' k' : ℤ) (hn : 1 ≤ n)
      (ht : |t| ≤ b) (hs : |s| ≤ b) (ht' : |t'| ≤ b) (hs' : |s'| ≤ b)
      (hgap : 1 / b ≤ s - t) (hgap' : 1 / b ≤ s' - t')
      (hx : |x| ≤ b) (hy : |y| ≤ b)
      (hscale : 2 * n ^ (-(1 : ℝ) / 3) * (2 * b + 1) ≤ 1 / (2 * b))
      (hℓ : (ℓ : ℝ) = -n * t) (hk : (k : ℝ) = -n * s)
      (hℓ' : (ℓ' : ℝ) = -n * t') (hk' : (k' : ℝ) = -n * s')
      {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (B : ℤ → Ω → C(ℝ, ℝ)) (_hB : ∀ i, IsTwoSidedBrownianReal (B i) μ)
      (_hind : iIndepFun B μ),
    let hu : s - t ≤ 2 * b := by have := (abs_le.mp ht).1; have := (abs_le.mp hs).2; linarith
    let hu' : s' - t' ≤ 2 * b := by have := (abs_le.mp ht').1; have := (abs_le.mp hs').2; linarith
    let X := brownianPublicGridReadout B b n x y t s ℓ k hb hn hgap hu hx hy hscale hℓ hk
    let Y := brownianPublicGridReadout B b n x y t' s' ℓ' k' hb hn hgap' hu' hx hy hscale hℓ' hk'
    let d := max |t - t'| |s - s'|
    MemLp (fun ω => X ω - Y ω) (ENNReal.ofReal p) μ ∧
      eLpNorm (fun ω => X ω - Y ω) (ENNReal.ofReal p) μ ≤
        C * ENNReal.ofReal (d ^ ((1 : ℝ) / 6)) ∧
    Integrable (fun ω => |X ω - Y ω| ^ p) μ ∧
    (∫⁻ ω, ENNReal.ofReal (|X ω - Y ω| ^ p) ∂μ) ≤
      C ^ p * ENNReal.ofReal (d ^ (p / 6)) := by
  obtain ⟨K, c, hK, hc, htail⟩ := brownian_public_two_time_increment_tail b hb
  obtain ⟨C, hC, hscaled⟩ := stretched_exponential_scaled_eLpNorm_bound K c p hK.le hc (by linarith)
  refine ⟨C, hC, ?_⟩
  intro n x y t s t' s' ℓ k ℓ' k' hn ht hs ht' hs' hgap hgap' hx hy hscale hℓ hk hℓ' hk' Ω _ μ _ B
    hB hind
  have hu : s - t ≤ 2 * b := by have := (abs_le.mp ht).1; have := (abs_le.mp hs).2; linarith
  have hu' : s' - t' ≤ 2 * b := by have := (abs_le.mp ht').1; have := (abs_le.mp hs').2; linarith
  let X := brownianPublicGridReadout B b n x y t s ℓ k hb hn hgap hu hx hy hscale hℓ hk
  let Y := brownianPublicGridReadout B b n x y t' s' ℓ' k' hb hn hgap' hu' hx hy hscale hℓ' hk'
  let d := max |t - t'| |s - s'|
  have hd : 0 ≤ d := le_max_of_le_left (abs_nonneg _)
  have hm : AEMeasurable (fun ω => X ω - Y ω) μ :=
    (brownian_public_grid_readout_aemeasurable μ B hB b n x y t s ℓ k hb hn hgap hu hx hy hscale hℓ
      hk).sub
    (brownian_public_grid_readout_aemeasurable μ B hB b n x y t' s' ℓ' k' hb hn hgap' hu' hx hy
      hscale hℓ' hk')
  have hbase : MemLp (fun ω => X ω - Y ω) (ENNReal.ofReal p) μ ∧
      eLpNorm (fun ω => X ω - Y ω) (ENNReal.ofReal p) μ ≤
        C * ENNReal.ofReal (d ^ ((1 : ℝ) / 6)) := by
    apply hscaled μ (fun ω => X ω - Y ω) hm (d ^ ((1 : ℝ) / 6)) (Real.rpow_nonneg hd _)
    · -- Zero displacement identifies both times and their integer grid labels.
      intro hz
      have hd0 : d = 0 := by
        by_contra hne
        exact (Real.rpow_pos_of_pos (lt_of_le_of_ne hd (Ne.symm hne)) _).ne' hz
      have ht0 : t = t' := by
        have : |t - t'| = 0 := le_antisymm (hd0 ▸ le_max_left _ _) (abs_nonneg _)
        exact sub_eq_zero.mp (abs_eq_zero.mp this)
      have hs0 : s = s' := by
        have : |s - s'| = 0 := le_antisymm (hd0 ▸ le_max_right _ _) (abs_nonneg _)
        exact sub_eq_zero.mp (abs_eq_zero.mp this)
      have hll : ℓ = ℓ' := by apply Int.cast_injective (α := ℝ); rw [hℓ, hℓ', ht0]
      have hkk : k = k' := by apply Int.cast_injective (α := ℝ); rw [hk, hk', hs0]
      subst t'; subst s'; subst ℓ'; subst k'
      exact Filter.Eventually.of_forall fun ω => by simp only [X, Y, sub_self]
    · -- Use precisely the accepted strict two-time tail for these readouts.
      intro m hm
      exact (htail n x y t s t' s' ℓ k ℓ' k' hn ht hs ht' hs' hgap hgap' hx hy hscale hℓ hk hℓ' hk'
        μ B hB hind m hm).2
  -- Taking the pth power recovers the moment and its displacement scaling.
  obtain ⟨hint, heq⟩ := memLp_absolute_moment μ (fun ω => X ω - Y ω) p (by linarith) hbase.1
  refine ⟨hbase.1, hbase.2, hint, ?_⟩
  rw [heq]
  calc
    _ ≤ (C * ENNReal.ofReal (d ^ ((1 : ℝ) / 6))) ^ p :=
      ENNReal.rpow_le_rpow hbase.2 (by linarith)
    _ = C ^ p * ENNReal.ofReal (d ^ (p / 6)) := by
      rw [ENNReal.mul_rpow_of_nonneg _ _ (by linarith),
        ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg hd _) (by linarith),
        ← Real.rpow_mul hd]
      have hexp : (1 : ℝ) / 6 * p = p / 6 := by ring
      rw [hexp]

end PathLaws.DL
