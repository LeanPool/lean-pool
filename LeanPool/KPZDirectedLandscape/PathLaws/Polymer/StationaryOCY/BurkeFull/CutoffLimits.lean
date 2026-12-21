/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.Polymer.StationaryOCY.BurkeFull.CutoffNotation

/-! # Cutoff limits -/

@[expose] public section

/-!
# Removing the absolute terminal cutoff

The pathwise limits in pinned ZH-E6 (35)–(37), at every starting level.
The inserted weight is dominated before normalization. The probability
mixture estimate then gives the full L1 distance of the normalized laws.
-/

open MeasureTheory ProbabilityTheory GaussianAnalysis Set Filter
open scoped Topology ENNReal NNReal

namespace PathLaws.StationaryOCY.BF.Removal

private theorem continuous_jump {m : ℕ} (j : Fin (m + 1)) :
    Continuous (fun γ : JumpTimes m => jump γ j) := by
  unfold jump
  split
  · exact continuous_const
  · exact continuous_apply _

/-- An integrable insertion passes through the unnormalized absolute cutoff;
pinned ZH-E6 (35). -/
theorem cutoff_inserted_weight_tendsto {β : PositiveReal} {n : ℕ}
    (M : Model β n) (A : ℝ≥0) (χ : ℝ → ℝ)
    (hχ : StationaryOneLevel.is_cutoff_profile χ)
    (L : ℕ → StationaryOneLevel.CutoffScale A)
    (hL : Tendsto L atTop (Filter.comap Subtype.val atTop))
    (u : Icc (-(A : ℝ)) A) (k : Fin (n + 1))
    (g : JumpTimes (n - k.val) → ℝ) (hg : Integrable g (Q M u.val k)) :
    Integrable (fun γ => weight β M.val u.val k γ * g γ)
      (reference β (n - k.val)) ∧
    (∀ r, Integrable (fun γ => cutoffWeight M A χ (L r) u k γ * g γ)
      (reference β (n - k.val))) ∧
    Tendsto (fun r => ∫ γ, cutoffWeight M A χ (L r) u k γ * g γ
      ∂reference β (n - k.val)) atTop
      (𝓝 (∫ γ, weight β M.val u.val k γ * g γ ∂reference β (n - k.val))) := by
  -- Equation (35): dominate the inserted weight before normalizing.
  have hi := (integrable_Q_iff M u.val k g).mp hg
  have hm (r : ℕ) : Measurable (fun γ : JumpTimes (n - k.val) =>
      StationaryOneLevel.scaledCutoff χ (L r)
        (u.val + jump γ (Fin.last (n - k.val)))) :=
    (hχ.1.continuous.comp
      ((continuous_const.add (continuous_jump _)).div_const (L r).val)).measurable
  have hmeas (r : ℕ) := (hm r).aestronglyMeasurable.mul hi.aestronglyMeasurable
  -- The cutoff lies between zero and one, independently of the scale.
  have hb (r : ℕ) (γ : JumpTimes (n - k.val)) :
      ‖cutoffWeight M A χ (L r) u k γ * g γ‖ ≤
        |weight β M.val u.val k γ * g γ| := by
    rw [cutoffWeight, mul_assoc, Real.norm_eq_abs, abs_mul, StationaryOneLevel.scaledCutoff,
      abs_of_nonneg (hχ.2.2.1 _).1]
    exact mul_le_of_le_one_left (abs_nonneg _) (hχ.2.2.1 _).2
  -- The cutoff tends to one at each fixed terminal coordinate.
  have ht (γ : JumpTimes (n - k.val)) :=
    (((StationaryOneLevel.scaled_cutoff_properties_provider A χ hχ).2.2.1
      (u.val + jump γ (Fin.last (n - k.val)))).comp hL).mul_const
        (weight β M.val u.val k γ * g γ)
  refine ⟨hi, fun r => hi.abs.mono' ?_ (Eventually.of_forall (hb r)), ?_⟩
  · simpa only [cutoffWeight, mul_assoc, Pi.mul_def] using hmeas r
  · apply tendsto_integral_of_dominated_convergence
      (fun γ => |weight β M.val u.val k γ * g γ|)
      (fun r => by simpa only [cutoffWeight, mul_assoc, Pi.mul_def] using hmeas r)
      hi.abs (fun r => Eventually.of_forall (hb r))
    exact Eventually.of_forall fun γ => by
      simpa only [cutoffWeight, mul_assoc, one_mul, Function.comp_def] using ht γ

/-- The positive cutoff partition converges to the uncut partition;
pinned ZH-E6 (35). -/
theorem cutoff_partition_tendsto {β : PositiveReal} {n : ℕ}
    (M : Model β n) (A : ℝ≥0) (χ : ℝ → ℝ)
    (hχ : StationaryOneLevel.is_cutoff_profile χ)
    (L : ℕ → StationaryOneLevel.CutoffScale A)
    (hL : Tendsto L atTop (Filter.comap Subtype.val atTop))
    (u : Icc (-(A : ℝ)) A) (k : Fin (n + 1)) :
    Tendsto (fun r => (cutoffPartition M A χ hχ (L r) u k).val)
      atTop (𝓝 (Z M u.val k)) := by
  -- Equation (35) for the constant insertion gives the partition limit.
  have : IsProbabilityMeasure (Q M u.val k) := (Q_probability M u.val k).2
  have ht := (cutoff_inserted_weight_tendsto M A χ hχ L hL u k
    (fun _ => 1) (integrable_const 1)).2.2.const_mul (normalization β (n - k.val))
  simpa only [mul_one, cutoffPartition, Z] using ht

/-- Cutoff free energies converge on their guarded domain;
pinned ZH-E6 (35). -/
theorem cutoff_free_energy_tendsto {β : PositiveReal} {n : ℕ}
    (M : PolyModel β n) (φ : RealMollifier) (ε : Scale)
    (A : ℝ≥0) (χ : ℝ → ℝ) (hχ : StationaryOneLevel.is_cutoff_profile χ)
    (L : ℕ → StationaryOneLevel.CutoffScale A)
    (hL : Tendsto L atTop (Filter.comap Subtype.val atTop))
    (u : Icc (-(A : ℝ)) A) (k : Fin (n + 1)) :
    Tendsto (fun r => F_L M φ ε A χ hχ (L r) u k) atTop
      (𝓝 (Fε M φ ε u.val k)) := by
  -- Positivity permits continuity of the logarithm in (35).
  exact ((cutoff_partition_tendsto (smoothedModel M φ ε) A χ hχ L hL u k).log
    ((smoothedModel M φ ε).property u.val k).2.ne').const_mul β.val⁻¹

/-- An integrable insertion is integrable under each cutoff law, and its
average is the normalized inserted weight; pinned ZH-E6 (35). -/
theorem cutoff_integral_formula {β : PositiveReal} {n : ℕ}
    (M : Model β n) (A : ℝ≥0) (χ : ℝ → ℝ)
    (hχ : StationaryOneLevel.is_cutoff_profile χ)
    (L : StationaryOneLevel.CutoffScale A)
    (u : Icc (-(A : ℝ)) A) (k : Fin (n + 1))
    (g : JumpTimes (n - k.val) → ℝ) (hg : Integrable g (Q M u.val k)) :
    Integrable g (cutoffQ M A χ hχ L u k) ∧
    (∫ γ, g γ ∂cutoffQ M A χ hχ L u k) =
      normalization β (n - k.val) *
        (∫ γ, cutoffWeight M A χ L u k γ * g γ ∂reference β (n - k.val)) /
          (cutoffPartition M A χ hχ L u k).val := by
  -- Rewrite the normalized law over its fixed reference measure.
  have hn := (cutoff_probability M A χ hχ L u k).1
  dsimp only [cutoffDensity] at hn
  have hm := (cutoff_probability M A χ hχ L u k).2.1.aemeasurable.ennreal_ofReal
  have hi := (integrable_Q_iff M u.val k g).mp hg
  have hw : Integrable (fun γ => cutoffWeight M A χ L u k γ * g γ)
      (reference β (n - k.val)) := by
    have hc : Measurable (fun γ : JumpTimes (n - k.val) =>
        StationaryOneLevel.scaledCutoff χ L (u.val + jump γ (Fin.last (n - k.val)))) :=
      (hχ.1.continuous.comp
        ((continuous_const.add (continuous_jump _)).div_const L.val)).measurable
    apply hi.abs.mono' (by
      simpa only [cutoffWeight, mul_assoc, Pi.mul_def] using hc.aestronglyMeasurable.mul
        hi.aestronglyMeasurable)
    exact Eventually.of_forall fun γ => by
      rw [cutoffWeight, mul_assoc, Real.norm_eq_abs, abs_mul, StationaryOneLevel.scaledCutoff,
        abs_of_nonneg (hχ.2.2.1 _).1]
      exact mul_le_of_le_one_left (abs_nonneg _) (hχ.2.2.1 _).2
  constructor
  · unfold cutoffQ
    rw [integrable_withDensity_iff_integrable_smul₀' hm (by simp)]
    simp only [cutoffDensity, ENNReal.toReal_ofReal (hn _), smul_eq_mul]
    have he (γ : JumpTimes (n - k.val)) :
        normalization β (n - k.val) * cutoffWeight M A χ L u k γ /
          (cutoffPartition M A χ hχ L u k).val * g γ =
        (normalization β (n - k.val) /
          (cutoffPartition M A χ hχ L u k).val) *
          (cutoffWeight M A χ L u k γ * g γ) := by ring
    simpa only [he] using hw.const_mul
      (normalization β (n - k.val) / (cutoffPartition M A χ hχ L u k).val)
  · unfold cutoffQ
    rw [integral_withDensity_eq_integral_toReal_smul₀ hm (by simp)]
    simp only [cutoffDensity, ENNReal.toReal_ofReal (hn _), smul_eq_mul,
      div_mul_eq_mul_div, mul_assoc, integral_div, integral_const_mul]

/-- Quenched insertion averages converge without differentiating a cutoff
expectation; pinned ZH-E6 (35). -/
theorem cutoff_integral_tendsto {β : PositiveReal} {n : ℕ}
    (M : Model β n) (A : ℝ≥0) (χ : ℝ → ℝ)
    (hχ : StationaryOneLevel.is_cutoff_profile χ)
    (L : ℕ → StationaryOneLevel.CutoffScale A)
    (hL : Tendsto L atTop (Filter.comap Subtype.val atTop))
    (u : Icc (-(A : ℝ)) A) (k : Fin (n + 1))
    (g : JumpTimes (n - k.val) → ℝ) (hg : Integrable g (Q M u.val k)) :
    (∀ r, Integrable g (cutoffQ M A χ hχ (L r) u k)) ∧
    Tendsto (fun r => ∫ γ, g γ ∂cutoffQ M A χ hχ (L r) u k) atTop
      (𝓝 (∫ γ, g γ ∂Q M u.val k)) := by
  -- Divide the two limits in (35), using the positive uncut partition.
  refine ⟨fun r => (cutoff_integral_formula M A χ hχ (L r) u k g hg).1, ?_⟩
  simp_rw [(cutoff_integral_formula M A χ hχ (L _) u k g hg).2]
  rw [(integral_Q M u.val k g hg).2]
  exact (((cutoff_inserted_weight_tendsto M A χ hχ L hL u k g hg).2.2.const_mul
    (normalization β (n - k.val))).div
      (cutoff_partition_tendsto M A χ hχ L hL u k) ((M.property u.val k).2.ne'))

/-- The probability mixture estimate gives convergence in the full L1
convention, including retained mass one; pinned ZH-E6 (36). -/
theorem cutoff_density_tendsto_L1 {β : PositiveReal} {n : ℕ}
    (M : Model β n) (A : ℝ≥0) (χ : ℝ → ℝ)
    (hχ : StationaryOneLevel.is_cutoff_profile χ)
    (L : ℕ → StationaryOneLevel.CutoffScale A)
    (hL : Tendsto L atTop (Filter.comap Subtype.val atTop))
    (u : Icc (-(A : ℝ)) A) (k : Fin (n + 1)) :
    (∀ r, Integrable (fun γ =>
      |cutoffDensity M A χ hχ (L r) u k γ -
        normalization β (n - k.val) * weight β M.val u.val k γ / Z M u.val k|)
      (reference β (n - k.val))) ∧
    Tendsto (fun r => ∫ γ,
      |cutoffDensity M A χ hχ (L r) u k γ -
        normalization β (n - k.val) * weight β M.val u.val k γ / Z M u.val k|
      ∂reference β (n - k.val)) atTop (𝓝 0) := by
  -- Equation (36): the partition ratio is the retained mixture mass.
  have hZ : 0 < Z M u.val k := (M.property u.val k).2
  have hret (r : ℕ) (γ : JumpTimes (n - k.val)) :
      ((cutoffPartition M A χ hχ (L r) u k).val / Z M u.val k) *
        cutoffDensity M A χ hχ (L r) u k γ =
      StationaryOneLevel.scaledCutoff χ (L r)
        (u.val + jump γ (Fin.last (n - k.val))) *
        (normalization β (n - k.val) * weight β M.val u.val k γ / Z M u.val k) := by
    unfold cutoffDensity cutoffWeight
    field_simp [(cutoffPartition M A χ hχ (L r) u k).property.ne']
  have ht := (tendsto_const_nhds (x := (1 : ℝ))).sub
    ((cutoff_partition_tendsto M A χ hχ L hL u k).div_const (Z M u.val k))
  -- The full L1 mixture bound also covers retained mass one.
  have hb (r : ℕ) := (StationaryOneLevel.density_cutoff_tv
    (reference β (n - k.val))
    (fun γ => normalization β (n - k.val) * weight β M.val u.val k γ / Z M u.val k)
    (cutoffDensity M A χ hχ (L r) u k)
    (fun γ => StationaryOneLevel.scaledCutoff χ (L r)
      (u.val + jump γ (Fin.last (n - k.val))))
    (Q_is_probability_density M u.val k)
    ⟨(cutoff_probability M A χ hχ (L r) u k).1,
      (cutoff_probability M A χ hχ (L r) u k).2.1, by
        unfold cutoffDensity
        rw [integral_div, integral_const_mul]
        exact div_self (cutoffPartition M A χ hχ (L r) u k).property.ne'⟩
    (fun _ => hχ.2.2.1 _)
    ((cutoffPartition M A χ hχ (L r) u k).val / Z M u.val k) (hret r))
  refine ⟨fun r => (hb r).1, ?_⟩
  apply squeeze_zero (fun _ => integral_nonneg fun _ => abs_nonneg _) (fun r => (hb r).2)
  simpa only [div_self hZ.ne', sub_self, mul_zero] using ht.const_mul 2

private theorem bounded_pairing_withDensity {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) [SFinite μ] [SFinite ν]
    (p : X → ℝ) (q : Y → ℝ)
    (hp : StationaryOneLevel.is_probability_density μ p)
    (hq : StationaryOneLevel.is_probability_density ν q)
    (hpm : Measurable p) (hqm : Measurable q)
    (b : X × Y → ℝ) (hb : Measurable b) (C : ℝ) (hC : ∀ z, |b z| ≤ C) :
    Integrable (fun z => b z * (p z.1 * q z.2)) (μ.prod ν) ∧
    Integrable b ((μ.withDensity (fun x => ENNReal.ofReal (p x))).prod
      (ν.withDensity (fun y => ENNReal.ofReal (q y)))) ∧
    (∫ z, b z ∂(μ.withDensity (fun x => ENNReal.ofReal (p x))).prod
      (ν.withDensity (fun y => ENNReal.ofReal (q y)))) =
      ∫ z, b z * (p z.1 * q z.2) ∂μ.prod ν := by
  have hi := (StationaryOneLevel.bounded_pairing_tv_provider μ ν p p q q
    hp hp hq hq b hb C hC).2.2.1
  have hm : Measurable (fun z : X × Y =>
      ENNReal.ofReal (p z.1) * ENNReal.ofReal (q z.2)) :=
    (hpm.ennreal_ofReal.comp measurable_fst).mul (hqm.ennreal_ofReal.comp measurable_snd)
  refine ⟨hi, ?_, ?_⟩
  · rw [prod_withDensity hpm.ennreal_ofReal hqm.ennreal_ofReal,
      integrable_withDensity_iff_integrable_smul' hm
        (Eventually.of_forall fun _ =>
          ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)]
    simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (hp.1 _),
      ENNReal.toReal_ofReal (hq.1 _), smul_eq_mul, mul_comm] using hi
  rw [prod_withDensity hpm.ennreal_ofReal hqm.ennreal_ofReal,
    integral_withDensity_eq_integral_toReal_smul hm
      (Eventually.of_forall fun _ =>
        ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (hp.1 _),
    ENNReal.toReal_ofReal (hq.1 _), smul_eq_mul, mul_comm]

/-- Bounded replica kernels converge after both normalized laws converge
in L1; pinned ZH-E6 (36)–(37). -/
theorem cutoff_kernel_tendsto {β : PositiveReal} {n : ℕ}
    (M : Model β n) (ψ : Primitive)
    (A : ℝ≥0) (χ : ℝ → ℝ) (hχ : StationaryOneLevel.is_cutoff_profile χ)
    (L : ℕ → StationaryOneLevel.CutoffScale A)
    (hL : Tendsto L atTop (Filter.comap Subtype.val atTop))
    (k : Fin (n + 1)) (x y : Icc (-(A : ℝ)) A) :
    Tendsto (fun r => cutoffKernel M ψ A χ hχ (L r) k x y)
      atTop (𝓝 (K M ψ k x.val y.val)) := by
  -- Equation (37): express both replicas over their fixed references.
  let p := fun (a : Icc (-(A : ℝ)) A) (i : Fin (n + 1)) (r : ℕ) =>
    cutoffDensity M A χ hχ (L r) a i
  let p₀ := fun (a : Icc (-(A : ℝ)) A) (i : Fin (n + 1))
    (γ : JumpTimes (n - i.val)) =>
    normalization β (n - i.val) * weight β M.val a.val i γ / Z M a.val i
  have hp (a : Icc (-(A : ℝ)) A) (i : Fin (n + 1)) (r : ℕ) :
      StationaryOneLevel.is_probability_density (reference β (n - i.val)) (p a i r) := by
    refine ⟨(cutoff_probability M A χ hχ (L r) a i).1,
      (cutoff_probability M A χ hχ (L r) a i).2.1, ?_⟩
    dsimp only [p, cutoffDensity]
    rw [integral_div, integral_const_mul]
    exact div_self (cutoffPartition M A χ hχ (L r) a i).property.ne'
  have hpm (a : Icc (-(A : ℝ)) A) (i : Fin (n + 1)) (r : ℕ) :
      Measurable (p a i r) :=
    (((cutoff_weight_continuous M A χ hχ (L r) a i).const_mul _).div_const _).measurable
  have hp₀ (a : Icc (-(A : ℝ)) A) (i : Fin (n + 1)) := Q_is_probability_density M a.val i
  have hp₀m (a : Icc (-(A : ℝ)) A) (i : Fin (n + 1)) : Measurable (p₀ a i) :=
    ((((Real.continuous_exp.comp ((continuous_H M.val a.val i).const_mul β.val)).const_mul
      (normalization β (n - i.val))).div_const (Z M a.val i))).measurable
  have hrepr (r : ℕ) : cutoffKernel M ψ A χ hχ (L r) k x y =
      ∫ z, pairingIntegrand ψ.val k x.val y.val z * (p y k r z.1 * p x 0 r z.2)
        ∂(reference β (n - k.val)).prod (reference β n) :=
    (bounded_pairing_withDensity _ _ _ _ (hp y k r) (hp x 0 r) (hpm y k r) (hpm x 0 r)
      _ (pairing_measurable ψ k x.val y.val) _ (pairing_bound ψ k x.val y.val)).2.2
  have hrepr₀ : K M ψ k x.val y.val =
      ∫ z, pairingIntegrand ψ.val k x.val y.val z * (p₀ y k z.1 * p₀ x 0 z.2)
        ∂(reference β (n - k.val)).prod (reference β n) :=
    (bounded_pairing_withDensity _ _ _ _ (hp₀ y k) (hp₀ x 0) (hp₀m y k) (hp₀m x 0)
      _ (pairing_measurable ψ k x.val y.val) _ (pairing_bound ψ k x.val y.val)).2.2
  -- The product TV bound and the deterministic kernel bound give (37).
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  simp_rw [hrepr, hrepr₀, Real.norm_eq_abs]
  apply squeeze_zero (fun _ => abs_nonneg _)
  · intro r
    exact (StationaryOneLevel.bounded_pairing_tv_provider _ _ _ _ _ _
      (hp₀ y k) (hp y k r) (hp₀ x 0) (hp x 0 r)
      _ (pairing_measurable ψ k x.val y.val) _ (pairing_bound ψ k x.val y.val)).2.2.2.2
  · have ht := ((cutoff_density_tendsto_L1 M A χ hχ L hL y k).2.add
      (cutoff_density_tendsto_L1 M A χ hχ L hL x 0).2).const_mul
        (2 * (n - k.val : ℕ) + 1 : ℝ)
    simpa only [add_zero, mul_zero] using ht

end PathLaws.StationaryOCY.BF.Removal

namespace PathLaws.StationaryOCY.BF.Removal

/-- The fixed-scale convolution is continuous in its input paths;
Z, `eq:mollification`, pinned ZH-E6 (4). -/
theorem continuous_smoothedModel {β : PositiveReal} {n : ℕ}
    (φ : RealMollifier) (ε : Scale) :
    Continuous (fun M : PolyModel β n => smoothedModel M φ ε) := by
  apply Continuous.subtype_mk
  apply continuous_pi
  intro i
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun z : PolyModel β n × ℝ => ∫ r,
    φ.toFun r * (z.1.val.val i (z.2 - ε.val * r) - z.1.val.val i (-(ε.val * r))))
  have hφc : Continuous φ.toFun := φ.smooth.continuous
  have hp : Continuous (fun M : PolyModel β n => M.val.val i) :=
    (continuous_apply i).comp (continuous_subtype_val.comp continuous_subtype_val)
  apply continuousOn_univ.mp
  apply continuousOn_integral_of_compact_support (mollifier_domain φ).2.2.1
  · apply Continuous.continuousOn
    change Continuous (fun z : (PolyModel β n × ℝ) × ℝ =>
      φ.toFun z.2 * (z.1.1.val.val i (z.1.2 - ε.val * z.2) -
        z.1.1.val.val i (-(ε.val * z.2))))
    have hpath : Continuous (fun z : (PolyModel β n × ℝ) × ℝ => z.1.1.val.val i) :=
      hp.comp (continuous_fst.comp continuous_fst)
    exact (hφc.comp continuous_snd).mul
      ((hpath.eval ((continuous_snd.comp continuous_fst).sub
        (continuous_const.mul continuous_snd))).sub
          (hpath.eval (continuous_const.mul continuous_snd).neg))
  · intro z r _ hr
    rw [image_eq_zero_of_notMem_tsupport hr, zero_mul]

/-- Marked mollified free energies are measurable in the original model;
Z, `lem:mollified-ibp`. -/
theorem measurable_Fvecε {β : PositiveReal} {n m : ℕ}
    (φ : RealMollifier) (ε : Scale) (y : Fin m → ℝ) (k : Fin m → Fin (n + 1)) :
    Measurable (fun M : PolyModel β n => Fvecε M φ ε y k) := by
  apply Measurable.of_eval
  intro j
  exact (measurable_Z_F (k j)).2.comp
    ((continuous_smoothedModel φ ε).measurable.prodMk measurable_const)

/-- A bounded-gradient test has linear growth and bounded partials;
Z, `lem:mollified-ibp`, pinned ZH-E6 (11). -/
theorem test_growth {m : ℕ} (f : BoundedGradientTest m) :
    ∃ C : ℝ, 0 ≤ C ∧ (∀ z, |f.val z| ≤ C * (1 + ‖z‖)) ∧
      ∀ j z, |testPartial f j z| ≤ C := by
  obtain ⟨B₀, hB₀⟩ := f.property.2
  let B : ℝ≥0 := ⟨max B₀ 0, le_max_right _ _⟩
  have hB : ∀ z, ‖fderiv ℝ f.val z‖ ≤ B := fun z => (hB₀ z).trans (le_max_left _ _)
  have hLip : LipschitzWith B f.val := lipschitzWith_of_nnNorm_fderiv_le
    (f.property.1.differentiable one_ne_zero) (fun z => by exact_mod_cast hB z)
  let C : ℝ := |f.val 0| + B
  have hC : 0 ≤ C := add_nonneg (abs_nonneg _) B.coe_nonneg
  refine ⟨C, hC, fun z => ?_, fun j z => ?_⟩
  · have hd := hLip.norm_sub_le z 0
    have hn := norm_sub_norm_le (f.val z) (f.val 0)
    simp only [sub_zero, Real.norm_eq_abs] at hd hn
    dsimp only [C]
    nlinarith only [hd, hn, mul_nonneg (abs_nonneg (f.val 0)) (norm_nonneg z)]
  · have hp := ContinuousLinearMap.le_opNorm (fderiv ℝ f.val z) (Pi.single j 1)
    simp only [Pi.norm_single, norm_one, mul_one] at hp
    exact (hp.trans (hB z)).trans (le_add_of_nonneg_left (abs_nonneg _))

/-- The cutoff first-jump contraction converges by the integrable-insertion
limit in pinned ZH-E6 (35); Z, `eq:white-noise-kernel`. -/
theorem cutoff_noise_kernel_tendsto {β : PositiveReal} {n : ℕ+}
    (M : Model β n.val) (ψ : Primitive)
    (A : ℝ≥0) (χ : ℝ → ℝ) (hχ : StationaryOneLevel.is_cutoff_profile χ)
    (L : ℕ → StationaryOneLevel.CutoffScale A)
    (hL : Tendsto L atTop (Filter.comap Subtype.val atTop))
    (x y : Icc (-(A : ℝ)) A) :
    Tendsto (fun r => cutoffNoiseKernel M ψ A χ hχ (L r) x y)
      atTop (𝓝 (J M ψ x.val y.val)) := by
  exact (cutoff_integral_tendsto M A χ hχ L hL y 0 _
    (noise_kernel_spec M ψ x.val y.val).1).2

/-- The deterministic covariance bound is unchanged by a probability cutoff;
Z, `eq:covariance-kernel`, pinned ZH-E6 (37). -/
theorem cutoff_kernel_bound {β : PositiveReal} {n : ℕ}
    (M : Model β n) (ψ : Primitive)
    (A : ℝ≥0) (χ : ℝ → ℝ) (hχ : StationaryOneLevel.is_cutoff_profile χ)
    (L : StationaryOneLevel.CutoffScale A) (k : Fin (n + 1))
    (x y : Icc (-(A : ℝ)) A) :
    |cutoffKernel M ψ A χ hχ L k x y| ≤ 2 * (n - k.val : ℕ) + 1 := by
  have : IsProbabilityMeasure (cutoffQ M A χ hχ L y k) :=
    (cutoff_probability M A χ hχ L y k).2.2
  have : IsProbabilityMeasure (cutoffQ M A χ hχ L x 0) :=
    (cutoff_probability M A χ hχ L x 0).2.2
  have hb := norm_integral_le_of_norm_le_const
    (μ := (cutoffQ M A χ hχ L y k).prod (cutoffQ M A χ hχ L x 0))
    (f := pairingIntegrand ψ.val k x.val y.val)
    (C := (2 * (n - k.val : ℕ) + 1 : ℝ))
    (Eventually.of_forall fun z => by
      simpa only [Real.norm_eq_abs] using pairing_bound ψ k x.val y.val z)
  simpa only [cutoffKernel, Real.norm_eq_abs, probReal_univ, mul_one] using hb

/-- The first-jump contraction is bounded by one under the cutoff law;
Z, `eq:white-noise-kernel`, pinned ZH-E6 (37). -/
theorem cutoff_noise_kernel_bound {β : PositiveReal} {n : ℕ+}
    (M : Model β n.val) (ψ : Primitive)
    (A : ℝ≥0) (χ : ℝ → ℝ) (hχ : StationaryOneLevel.is_cutoff_profile χ)
    (L : StationaryOneLevel.CutoffScale A) (x y : Icc (-(A : ℝ)) A) :
    |cutoffNoiseKernel M ψ A χ hχ L x y| ≤ 1 := by
  have : IsProbabilityMeasure (cutoffQ M A χ hχ L y 0) :=
    (cutoff_probability M A χ hχ L y 0).2.2
  have hnb (γ : JumpTimes n.val) : |noiseIntegrand (n := n) ψ.val x.val y.val γ| ≤ 1 := by
    unfold noiseIntegrand
    exact (abs_sub _ _).trans
      ((add_le_add (ψ.property.2 _) (ψ.property.2 _)).trans_eq (by norm_num))
  have hb := norm_integral_le_of_norm_le_const
    (μ := cutoffQ M A χ hχ L y 0) (f := noiseIntegrand (n := n) ψ.val x.val y.val)
    (C := (1 : ℝ)) (Eventually.of_forall fun γ => by
      simpa only [Real.norm_eq_abs] using hnb γ)
  simpa only [cutoffNoiseKernel, Real.norm_eq_abs, probReal_univ, mul_one] using hb

/-- Dominated pathwise limits produce both integrability and convergence
of expectations; pinned ZH-E6 (38). -/
theorem dominated_limit {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (v : ℕ → Ω → ℝ) (w G : Ω → ℝ)
    (hm : ∀ r, AEStronglyMeasurable (v r) P) (hG : Integrable G P)
    (hb : ∀ r M, |v r M| ≤ G M)
    (ht : ∀ M, Tendsto (fun r => v r M) atTop (𝓝 (w M))) :
    Integrable w P ∧
      Tendsto (fun r => ∫ M, v r M ∂P) atTop (𝓝 (∫ M, w M ∂P)) := by
  have hw := aestronglyMeasurable_of_tendsto_ae atTop hm (Eventually.of_forall ht)
  have hwb (M : Ω) : |w M| ≤ G M :=
    le_of_tendsto (ht M).abs (Eventually.of_forall fun r => hb r M)
  refine ⟨hG.mono' hw (Eventually.of_forall hwb), ?_⟩
  exact tendsto_integral_of_dominated_convergence G hm hG
    (fun r => Eventually.of_forall (hb r)) (Eventually.of_forall ht)

/-- A measurable family has a measurable derivative wherever that derivative
exists; the difference-quotient step in pinned ZH-E6 (39). -/
theorem measurable_deriv {Ω : Type*} [MeasurableSpace Ω]
    (f : Ω → ℝ → ℝ) (hf : ∀ x, Measurable (fun M => f M x))
    (hd : ∀ M, Differentiable ℝ (f M)) (x : ℝ) :
    Measurable (fun M => deriv (f M) x) := by
  let d : ℕ → ℝ := fun r => 1 / ((r : ℝ) + 1)
  have ht : Tendsto d atTop (𝓝[>] 0) := tendsto_nhdsWithin_iff.mpr
    ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
      Eventually.of_forall fun r => by change 0 < 1 / ((r : ℝ) + 1); positivity⟩
  apply measurable_of_tendsto_metrizable
    (f := fun r M => (d r)⁻¹ * (f M (x + d r) - f M x))
    (fun r => ((hf (x + d r)).sub (hf x)).const_mul ((d r)⁻¹))
  apply tendsto_pi_nhds.mpr
  intro M
  simpa only [smul_eq_mul, Function.comp_def] using
    (hd M x).hasDerivAt.tendsto_slope_zero_right.comp ht

end PathLaws.StationaryOCY.BF.Removal
