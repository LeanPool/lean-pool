/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.Polymer.StationaryOCY.BurkeFull.PairingLimits
public import Mathlib.Topology.UniformSpace.UniformApproximation
public import Mathlib.Topology.Order.IsLUB

/-! # Pairing moments -/

@[expose] public section

/-!
# Deterministic domination of pairing-kernel moments

Z, `lem:covariance-kernel-limit`. Bounded primitives and probability
normalization give a deterministic dominator, independent of the environment.
-/

open MeasureTheory ProbabilityTheory GaussianAnalysis Set Filter
open scoped Topology ENNReal NNReal

namespace PathLaws.StationaryOCY.BF.Pairing

/-- Probability normalization preserves the deterministic pairing-integrand
bound; Z, `eq:covariance-kernel`. -/
theorem kernel_abs_bound {β : PositiveReal} {n : ℕ}
    (M : Model β n) (ψ : Primitive) (k : Fin (n + 1)) (x y : ℝ) :
    |K M ψ k x y| ≤ 2 * (n - k.val : ℕ) + 1 := by
  have : IsProbabilityMeasure (Q M y k) := (Q_probability M y k).2
  have : IsProbabilityMeasure (Q M x 0) := (Q_probability M x 0).2
  have hh := norm_integral_le_of_norm_le_const (μ := (Q M y k).prod (Q M x 0))
    (f := pairingIntegrand ψ.val k x y)
    (C := 2 * (n - k.val : ℕ) + 1)
    (Eventually.of_forall fun z => pairing_bound ψ k x y z)
  simpa only [K, Real.norm_eq_abs, probReal_univ, mul_one] using hh

/-- The entrance coefficient has a deterministic bound, including the
level-zero half-weight; Z, `thm:multilevel-identity`. -/
theorem entrance_abs_bound {β : PositiveReal} {n : ℕ+}
    (M : Model β n.val) (k : Fin (n.val + 1)) (x y : ℝ) :
    |κ M k x y| ≤ 3 / 2 := by
  have : IsProbabilityMeasure (Q M x 0) := (Q_probability M x 0).2
  have ha : 0 ≤ ((Q M x 0) {γ | -x < jump γ (Fin.last n.val)}).toReal :=
    ENNReal.toReal_nonneg
  have hb : 0 ≤ ((Q M x 0) {γ | y - x < jump γ k}).toReal := ENNReal.toReal_nonneg
  have ha1 : ((Q M x 0) {γ | -x < jump γ (Fin.last n.val)}).toReal ≤ 1 :=
    measureReal_le_one
  have hb1 : ((Q M x 0) {γ | y - x < jump γ k}).toReal ≤ 1 := measureReal_le_one
  unfold κ
  split <;> apply abs_le.mpr <;> constructor <;> linarith only [ha, hb, ha1, hb1]

private theorem compact_error_bound (s : Set ℝ) (f g : ℝ → ℝ) (C : ℝ)
    (h : ∀ x ∈ s, |f x - g x| ≤ C) :
    StationaryOneLevel.compactError s f g ≤ ENNReal.ofReal C := by
  apply iSup_le
  intro x
  exact ENNReal.ofReal_le_ofReal (h x.val x.property)

/-- The off-diagonal error is uniformly dominated by a finite deterministic
constant; Z, `lem:covariance-kernel-limit`. -/
theorem off_error_bound {β : PositiveReal} {n : ℕ+}
    (M : PolyModel β n.val) (φ : RealMollifier) (ε : Scale)
    (k : Fin (n.val + 1)) (y : ℝ) (s : Set ℝ) :
    offError M φ ε k y s ≤ ENNReal.ofReal (2 * (n.val - k.val : ℕ) + 5 / 2) := by
  apply compact_error_bound
  intro x _
  apply (abs_sub _ _).trans
  have hk := kernel_abs_bound (smoothedModel M φ ε) (primitiveε φ ε) k x y
  have hc := entrance_abs_bound M.val k x y
  change |Kε M φ ε k x y| ≤ _ at hk
  linarith only [hk, hc]

/-- The diagonal error has the same finite deterministic dominator;
Z, `lem:covariance-kernel-limit`. -/
theorem diagonal_error_bound {β : PositiveReal} {n : ℕ+}
    (M : PolyModel β n.val) (φ : RealMollifier) (ε : Scale)
    (k : Fin (n.val + 1)) (s : Set ℝ) :
    diagonalError M φ ε k s ≤ ENNReal.ofReal (2 * (n.val - k.val : ℕ) + 5 / 2) := by
  apply compact_error_bound
  intro x _
  apply (abs_sub _ _).trans
  have hk := kernel_abs_bound (smoothedModel M φ ε) (primitiveε φ ε) k x x
  have hc := entrance_abs_bound M.val k x x
  change |Kε M φ ε k x x| ≤ _ at hk
  linarith only [hk, hc]

/-- Uniform convergence of real kernels makes their extended compact error
tend to zero; Z, `lem:covariance-kernel-limit`. -/
theorem compact_error_tendsto_zero {ι : Type*} (l : Filter ι)
    (s : Set ℝ) (f : ι → ℝ → ℝ) (g : ℝ → ℝ)
    (h : TendstoUniformlyOn f g l s) :
    Tendsto (fun i => StationaryOneLevel.compactError s (f i) g) l (𝓝 0) := by
  apply tendsto_order.2
  constructor
  · intro a ha
    exact Eventually.of_forall fun _ => ha.trans_le bot_le
  · intro b hb
    obtain ⟨δ, hδ, hδb⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hb
    have hδr : 0 < (δ : ℝ) := by exact_mod_cast hδ
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp h (δ : ℝ) hδr] with i hi
    have hh : StationaryOneLevel.compactError s (f i) g ≤ (δ : ℝ≥0∞) := by
      apply iSup_le
      intro x
      apply (ENNReal.ofReal_le_iff_le_toReal ENNReal.coe_ne_top).2
      rw [ENNReal.coe_toReal]
      have hx : |f i x.val - g x.val| < (δ : ℝ) := by
        simpa only [Real.dist_eq, abs_sub_comm] using hi x.val x.property
      exact hx.le
    exact hh.trans_lt hδb

/-- Bounded measurable nonnegative errors converging almost surely have every
positive finite moment converging to zero; Z, `lem:covariance-kernel-limit`. -/
theorem bounded_error_moments {Ω ι : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (l : Filter ι) [l.IsCountablyGenerated]
    (e : ι → Ω → ℝ≥0∞) (C : ℝ≥0∞) (hC : C ≠ ∞)
    (he : ∀ i, AEMeasurable (e i) P) (hb : ∀ i ω, e i ω ≤ C)
    (hl : ∀ᵐ ω ∂P, Tendsto (fun i => e i ω) l (𝓝 0)) (p : ℝ) (hp : 0 < p) :
    (∀ i, AEMeasurable (fun ω => e i ω ^ p) P ∧
      (∫⁻ ω, e i ω ^ p ∂P) < ∞) ∧
    Tendsto (fun i => ∫⁻ ω, e i ω ^ p ∂P) l (𝓝 0) := by
  have hm (i : ι) : AEMeasurable (fun ω => e i ω ^ p) P :=
    ENNReal.continuous_rpow_const.measurable.comp_aemeasurable (he i)
  have hbound (i : ι) (ω : Ω) : e i ω ^ p ≤ C ^ p :=
    ENNReal.rpow_le_rpow (hb i ω) hp.le
  have hfin : (∫⁻ _ : Ω, C ^ p ∂P) < ∞ := by
    simpa only [lintegral_const, measure_univ, mul_one] using
      ENNReal.rpow_lt_top_of_nonneg hp.le hC
  refine ⟨fun i => ⟨hm i, (lintegral_mono (hbound i)).trans_lt hfin⟩, ?_⟩
  -- The deterministic dominator also controls every positive error power.
  have hlim : ∀ᵐ ω ∂P, Tendsto (fun i => e i ω ^ p) l (𝓝 0) := hl.mono fun ω hω => by
    simpa only [ENNReal.zero_rpow_of_pos hp] using hω.ennrpow_const p
  simpa only [lintegral_zero] using
    tendsto_lintegral_filter_of_dominated_convergence' (fun _ : Ω => C ^ p)
      (Eventually.of_forall hm) (Eventually.of_forall fun i => Eventually.of_forall (hbound i))
      hfin.ne hlim

/-- The approved smoothing filter is nontrivial; Z, `eq:mollification`. -/
theorem smoothing_nebot : NeBot smoothingLimit := by
  apply (inferInstance : NeBot (𝓝[>] (0 : ℝ))).comap_of_range_mem
  have he : Set.range (fun ε : Scale => ε.val) = Ioc (0 : ℝ) 1 := by
    ext r
    constructor
    · rintro ⟨ε, rfl⟩
      exact ε.property
    · intro hr
      exact ⟨⟨r, hr⟩, rfl⟩
  rw [he]
  exact Ioc_mem_nhdsGT (by norm_num)

/-- Spatial sections of the mollified kernel are continuous and their
environment evaluations are measurable; Z, `eq:covariance-kernel`. -/
theorem mollified_kernel_regularity {β : PositiveReal} {n : ℕ}
    (M : PolyModel β n) (φ : RealMollifier) (ε : Scale) (k : Fin (n + 1)) :
    Continuous (fun z : ℝ × ℝ => Kε M φ ε k z.1 z.2) ∧
    (∀ x y, Measurable (fun W : PolyModel β n => Kε W φ ε k x y)) := by
  let B := (polynomialBrownianEnvelope
    ⟨3 / 4, by norm_num, by norm_num⟩ M.val.val).toReal
  obtain ⟨A, hA, hb⟩ := mollified_models_polynomial_bound (β := β)
    M.val.val B ENNReal.toReal_nonneg (polynomial_bound M) φ.toFun (mollifier_domain φ)
  refine ⟨continuous_kernel (smoothedModel M φ ε) A (zero_le_one.trans hA)
    ((hb ⟨ε.val, ε.property.1.le⟩ ε.property.2).1) (primitiveε φ ε)
    (φ.covariancePrimitive_properties_provider ⟨ε.val, ε.property.1⟩).2.1.continuous k,
    fun x y => ?_⟩
  exact (measurable_kernel (primitiveε φ ε) k x y).comp (measurable_smoothed_model φ ε)

/-- The mollified kernel has continuous fixed-mark spatial sections;
Z, `eq:off-diagonal-kernel-limit`. -/
theorem mollified_kernel_off_continuous {β : PositiveReal} {n : ℕ}
    (M : PolyModel β n) (φ : RealMollifier) (ε : Scale) (k : Fin (n + 1)) (y : ℝ) :
    Continuous (fun x => Kε M φ ε k x y) := by
  change Continuous ((fun z : ℝ × ℝ => Kε M φ ε k z.1 z.2) ∘ (fun x : ℝ => (x, y)))
  exact Continuous.comp (g := fun z : ℝ × ℝ => Kε M φ ε k z.1 z.2)
    (f := fun x : ℝ => (x, y)) (mollified_kernel_regularity M φ ε k).1
    (continuous_id.prodMk continuous_const)

/-- The mollified kernel has continuous diagonal sections;
Z, `eq:diagonal-kernel-limit`. -/
theorem mollified_kernel_diagonal_continuous {β : PositiveReal} {n : ℕ}
    (M : PolyModel β n) (φ : RealMollifier) (ε : Scale) (k : Fin (n + 1)) :
    Continuous (fun x => Kε M φ ε k x x) := by
  change Continuous ((fun z : ℝ × ℝ => Kε M φ ε k z.1 z.2) ∘ (fun x : ℝ => (x, x)))
  exact Continuous.comp (g := fun z : ℝ × ℝ => Kε M φ ε k z.1 z.2)
    (f := fun x : ℝ => (x, x)) (mollified_kernel_regularity M φ ε k).1
    (continuous_id.prodMk continuous_id)

/-- Compact separation supplies the off-diagonal full-kernel limit;
Z, `eq:off-diagonal-kernel-limit`. -/
theorem off_kernel_limit {β : PositiveReal} {n : ℕ+}
    (M : PolyModel β n.val) (φ : RealMollifier) (k : Fin (n.val + 1))
    (y : ℝ) (J : Set ℝ) (hJ : IsCompact J) (hy : y ∉ J) :
    TendstoUniformlyOn (fun ε x => Kε M φ ε k x y)
      (fun x => K0 M.val k x y) smoothingLimit J := by
  by_cases hn : J.Nonempty
  · obtain ⟨z, hz, hmin⟩ := hJ.exists_isMinOn hn
      (show ContinuousOn (fun x : ℝ => |y - x|) J from
        (continuous_const.sub continuous_id).abs.continuousOn)
    have hδ : 0 < |y - z| := abs_pos.mpr (sub_ne_zero.mpr fun h => hy (h ▸ hz))
    exact kernel_uniform_limit M φ k J id (fun _ => y) ⟨J, hJ⟩
      ⟨{y}, isCompact_singleton⟩ (fun _ hx => hx) (fun _ _ => mem_singleton y)
      |y - z| hδ (fun u hu => Or.inr (hmin hu))
  · have he : J = ∅ := Set.not_nonempty_iff_eq_empty.mp hn
    rw [he]
    exact Metric.tendstoUniformlyOn_iff.mpr fun _ _ =>
      Eventually.of_forall fun _ x hx => False.elim hx

/-- The spatial-diagonal full-kernel limit includes the anchored term;
Z, `eq:diagonal-kernel-limit`. -/
theorem diagonal_kernel_limit {β : PositiveReal} {n : ℕ+}
    (M : PolyModel β n.val) (φ : RealMollifier) (k : Fin (n.val + 1))
    (J : Set ℝ) (hJ : IsCompact J) :
    TendstoUniformlyOn (fun ε x => Kε M φ ε k x x)
      (fun x => K0 M.val k x x) smoothingLimit J :=
  kernel_uniform_limit M φ k J id id ⟨J, hJ⟩ ⟨J, hJ⟩
    (fun _ hx => hx) (fun _ hx => hx) 1 zero_lt_one (fun _ _ => Or.inl rfl)

/-- Continuous sections reduce the compact supremum to a countable dense
set of measurable evaluations; Z, `lem:covariance-kernel-limit`. -/
theorem aemeasurable_compact_error {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (J : Set ℝ) (f g : Ω → ℝ → ℝ)
    (hf : ∀ x, AEMeasurable (fun ω => f ω x) P)
    (hg : ∀ x, AEMeasurable (fun ω => g ω x) P)
    (hc : ∀ ω, ContinuousOn (f ω) J ∧ ContinuousOn (g ω) J) :
    AEMeasurable (fun ω => StationaryOneLevel.compactError J (f ω) (g ω)) P := by
  obtain ⟨D, hD, hd⟩ := TopologicalSpace.exists_countable_dense J
  have : Countable D := hD.to_subtype
  have hm : AEMeasurable
      (fun ω => ⨆ x : D, ENNReal.ofReal |f ω x.val.val - g ω x.val.val|) P :=
    AEMeasurable.iSup fun x =>
      (continuous_abs.measurable.comp_aemeasurable ((hf _).sub (hg _))).ennreal_ofReal
  apply hm.congr
  filter_upwards with ω
  have hcont : Continuous (fun x : J => ENNReal.ofReal |f ω x.val - g ω x.val|) :=
    ENNReal.continuous_ofReal.comp
      ((continuousOn_iff_continuous_domRestrict.mp (hc ω).1).sub
        (continuousOn_iff_continuous_domRestrict.mp (hc ω).2)).abs
  exact hd.ciSup hcont (OrderTop.bddAbove _)

end PathLaws.StationaryOCY.BF.Pairing

namespace PathLaws.StationaryOCY.BF

open Pairing

/-- The complete pairing kernel has the compact-uniform and positive-moment
limits of Z, `lem:covariance-kernel-limit`, conditional only on the approved
mixed-sign identification supplied by KH-PROVE-BF-SWITCH. -/
theorem pairing_kernel_limits_of_deps
    (hSign : ∀ {β : PositiveReal} {n : ℕ+}
      (M : PolyModel β n.val)
      (k : Fin (n.val + 1)) (x y : ℝ),
      Integrable
        (pairingIntegrand (fun r => (1 / 2 : ℝ) * Real.sign r) k x y)
        ((Q M.val y k).prod (Q M.val x 0)) ∧
      K0 M.val k x y = κ M.val k x y)
    {β : PositiveReal} {n : ℕ+}
    (P : Measure (PolyModel β n.val)) [IsProbabilityMeasure P]
    (φ : RealMollifier) (k : Fin (n.val + 1))
    (p : ℝ) (hp : 0 < p) :
    (∀ (y : ℝ) (J : Set ℝ), IsCompact J → y ∉ J →
      (∀ M : PolyModel β n.val, TendstoUniformlyOn
        (fun ε x => Kε M φ ε k x y)
        (fun x => κ M.val k x y) smoothingLimit J) ∧
      (∀ ε, AEMeasurable (fun M => offError M φ ε k y J ^ p) P ∧
        (∫⁻ M, offError M φ ε k y J ^ p ∂P) < ∞) ∧
      Filter.Tendsto
        (fun ε => ∫⁻ M, offError M φ ε k y J ^ p ∂P)
        smoothingLimit (𝓝 0)) ∧
    (∀ J : Set ℝ, IsCompact J →
      (∀ M : PolyModel β n.val, TendstoUniformlyOn
        (fun ε x => Kε M φ ε k x x)
        (fun x => κ M.val k x x) smoothingLimit J) ∧
      (∀ ε, AEMeasurable (fun M => diagonalError M φ ε k J ^ p) P ∧
        (∫⁻ M, diagonalError M φ ε k J ^ p ∂P) < ∞) ∧
      Filter.Tendsto
        (fun ε => ∫⁻ M, diagonalError M φ ε k J ^ p ∂P)
        smoothingLimit (𝓝 0)) := by
  have : NeBot smoothingLimit := smoothing_nebot
  have : smoothingLimit.IsCountablyGenerated := smoothing_countably_generated
  -- Bounded reference-density integrals are measurable in the environment.
  have hK (ε : Scale) (x y : ℝ) :
      Measurable (fun M : PolyModel β n.val => Kε M φ ε k x y) :=
    (measurable_kernel (primitiveε φ ε) k x y).comp (measurable_smoothed_model φ ε)
  have hκ (x y : ℝ) : Measurable (fun M : PolyModel β n.val => κ M.val k x y) := by
    have he : (fun M : PolyModel β n.val => κ M.val k x y) =
        fun M => K0 M.val k x y := funext fun M => (hSign M k x y).2.symm
    rw [he]
    change Measurable (fun M : PolyModel β n.val => K M.val primitive0 k x y)
    exact (measurable_kernel primitive0 k x y).comp measurable_subtype_coe
  constructor
  · intro y J hJ hy
    -- The analytic full-kernel limit is identified by the mixed-sign contract.
    have hlim (M : PolyModel β n.val) : TendstoUniformlyOn
        (fun ε x => Kε M φ ε k x y) (fun x => κ M.val k x y) smoothingLimit J :=
      (off_kernel_limit M φ k y J hJ hy).congr_right fun x _ => (hSign M k x y).2
    have hcont (M : PolyModel β n.val) (ε : Scale) :
        Continuous (fun x => Kε M φ ε k x y) :=
      mollified_kernel_off_continuous M φ ε k y
    -- Spatial continuity reduces each compact supremum to countably many evaluations.
    have hmeas (ε : Scale) : AEMeasurable (fun M => offError M φ ε k y J) P :=
      aemeasurable_compact_error P J _ _
        (fun x => (hK ε x y).aemeasurable) (fun x => (hκ x y).aemeasurable)
        (fun M => ⟨(hcont M ε).continuousOn,
          (hlim M).continuousOn (Frequently.of_forall fun t => (hcont M t).continuousOn)⟩)
    -- The deterministic kernel dominator supplies every finite positive moment.
    have hmom := bounded_error_moments P smoothingLimit
      (fun ε M => offError M φ ε k y J)
      (ENNReal.ofReal (2 * (n.val - k.val : ℕ) + 5 / 2)) ENNReal.ofReal_ne_top
      hmeas (fun ε M => off_error_bound M φ ε k y J)
      (Eventually.of_forall fun M => compact_error_tendsto_zero smoothingLimit J _ _ (hlim M)) p hp
    exact ⟨hlim, hmom.1, hmom.2⟩
  · intro J hJ
    have hlim (M : PolyModel β n.val) : TendstoUniformlyOn
        (fun ε x => Kε M φ ε k x x) (fun x => κ M.val k x x) smoothingLimit J :=
      (diagonal_kernel_limit M φ k J hJ).congr_right fun x _ => (hSign M k x x).2
    have hcont (M : PolyModel β n.val) (ε : Scale) :
        Continuous (fun x => Kε M φ ε k x x) :=
      mollified_kernel_diagonal_continuous M φ ε k
    have hmeas (ε : Scale) : AEMeasurable (fun M => diagonalError M φ ε k J) P :=
      aemeasurable_compact_error P J _ _
        (fun x => (hK ε x x).aemeasurable) (fun x => (hκ x x).aemeasurable)
        (fun M => ⟨(hcont M ε).continuousOn,
          (hlim M).continuousOn (Frequently.of_forall fun t => (hcont M t).continuousOn)⟩)
    have hmom := bounded_error_moments P smoothingLimit
      (fun ε M => diagonalError M φ ε k J)
      (ENNReal.ofReal (2 * (n.val - k.val : ℕ) + 5 / 2)) ENNReal.ofReal_ne_top
      hmeas (fun ε M => diagonal_error_bound M φ ε k J)
      (Eventually.of_forall fun M => compact_error_tendsto_zero smoothingLimit J _ _ (hlim M)) p hp
    exact ⟨hlim, hmom.1, hmom.2⟩

end PathLaws.StationaryOCY.BF
