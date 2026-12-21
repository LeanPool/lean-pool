/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.Polymer.StationaryOCY.BurkeFull.CutoffNotation
public import LeanPool.KPZDirectedLandscape.GaussianAnalysis.Isonormal.BrownianIntervals
public import LeanPool.KPZDirectedLandscape.GaussianAnalysis.Isonormal.JointRepresentative
public import LeanPool.KPZDirectedLandscape.GaussianAnalysis.Exponential.OneJumpLocalization
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence

/-! # Noise -/

@[expose] public section

/-!
# Finite-level Brownian noise

The Brownian interval construction for Z, `eq:mollification`, on the original
probability space. Completing each coordinate sigma algebra preserves the
independence of the finite family.
-/

open MeasureTheory ProbabilityTheory GaussianAnalysis Filter Set
open scoped Topology ENNReal NNReal

namespace PathLaws.StationaryOCY.BF.LocalNoise

/-- The direct sum of the spatial noises on all levels; Z, `lem:Gaussian-IBP`. -/
abbrev Noise (n : ℕ) := PiLp 2 (fun _ : Fin (n + 1) => Lp ℝ 2 (volume : Measure ℝ))

private theorem independent_completed_coordinates {Ω ι E F : Type*}
    [MeasurableSpace Ω] [MeasurableSpace E] [MeasurableSpace F]
    (P : Measure Ω) (Y : ι → Ω → E) (Z : ι → Ω → F)
    (hind : iIndepFun Y P)
    (hZ : ∀ i, Measurable[eventuallyMeasurableSpace
      (MeasurableSpace.comap (Y i) inferInstance) (ae P)] (Z i)) :
    iIndepFun Z P := by
  classical
  -- Each completed event is an almost surely equal original coordinate event.
  apply iIndepFun_iff_measure_inter_preimage_eq_mul.mpr
  intro S sets hs
  have hsets (i : S) : ∃ v : Set E, MeasurableSet v ∧
      (Z i ⁻¹' sets i) =ᵐ[P] (Y i ⁻¹' v) := by
    obtain ⟨u, hu, heq⟩ := hZ i (hs i i.property)
    obtain ⟨v, hv, rfl⟩ := MeasurableSpace.measurableSet_comap.mp hu
    exact ⟨v, hv, heq⟩
  choose v hv heq using hsets
  let V (i : ι) := if hi : i ∈ S then v ⟨i, hi⟩ else univ
  have hV (i : ι) (hi : i ∈ S) : V i = v ⟨i, hi⟩ := dite_eq_left hi
  have hevent : (⋂ i ∈ S, Z i ⁻¹' sets i) =ᵐ[P]
      (⋂ i ∈ S, Y i ⁻¹' V i) := by
    filter_upwards [ae_all_iff.mpr heq] with ω hω
    simp only [mem_iInter]
    apply propext
    constructor
    · intro h i hi
      rw [hV i hi]
      exact (hω ⟨i, hi⟩).mp (h i hi)
    · intro h i hi
      exact (hω ⟨i, hi⟩).mpr (by simpa only [hV i hi] using h i hi)
  rw [measure_congr hevent, hind.measure_inter_preimage_eq_mul S
    (fun i hi => (hV i hi).symm ▸ hv ⟨i, hi⟩)]
  apply Finset.prod_congr rfl
  intro i hi
  rw [hV i hi]
  exact (measure_congr (heq ⟨i, hi⟩)).symm

/-- Independent Brownian lines give an isonormal process on their finite
direct sum, with every interval coordinate represented on the original space;
Z, `eq:mollification`, `lem:Gaussian-IBP`. -/
theorem exists_interval_isometry {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {n : ℕ}
    (B : Fin (n + 1) → Ω → C(ℝ, ℝ))
    (hB : ∀ i, IsTwoSidedBrownianReal (B i) P)
    (hind : iIndepFun B P) :
    ∃ T : Noise n →ₗᵢ[ℝ] Lp ℝ 2 P,
      IsIsonormalProcess P (fun h => (T h : Ω → ℝ)) ∧
      ∀ i t, (T (PiLp.single 2 i (orientedIntervalTest t)) : Ω → ℝ) =ᵐ[P]
        fun ω => B i ω t := by
  classical
  -- Construct the scalar interval isometries before taking the direct sum.
  have hscalar (i : Fin (n + 1)) :=
    (exists_brownian_interval_linearIsometry_provider P (B i)
      (hB i).1 (hB i).2.1 (hB i).2.2).exists
  choose T hinc hpoint hW hmeas using hscalar
  have hi (h : Noise n) : iIndepFun (fun i => (T i (h i) : Ω → ℝ)) P := by
    apply independent_completed_coordinates P B _ hind
    intro i
    exact (measurable_pi_apply (h i)).comp (hmeas i)
  -- Centering and independence remove every cross term in the inner product.
  have hcross (i j : Fin (n + 1)) (hij : i ≠ j)
      (f g : Lp ℝ 2 (volume : Measure ℝ)) : inner ℝ (T i f) (T j g) = 0 := by
    have hindij := (hind.indepFun hij)
    have hi₁ := indepFun_of_measurable_completed_comap_provider P (B i) (B j)
      (fun ω => (T i f : Ω → ℝ) ω) hindij
      ((measurable_pi_apply f).comp (hmeas i))
    have hi₂ := indepFun_of_measurable_completed_comap_provider P (B j)
      (fun ω => (T i f : Ω → ℝ) ω) (fun ω => (T j g : Ω → ℝ) ω) hi₁.symm
      ((measurable_pi_apply g).comp (hmeas j))
    rw [L2.inner_def]
    simp only [Real.inner_apply]
    rw [hi₂.symm.integral_fun_mul_eq_mul_integral
      ((hW i).1 f).aestronglyMeasurable ((hW j).1 g).aestronglyMeasurable,
      (hW i).2.2.1 f |>.2, zero_mul]
  let L : Noise n →ₗ[ℝ] Lp ℝ 2 P :=
    { toFun := fun h => ∑ i, T i (h i)
      map_add' := fun h g => by simp only [PiLp.add_apply, map_add, Finset.sum_add_distrib]
      map_smul' := fun c h => by
        simp only [PiLp.smul_apply, map_smul, Finset.smul_sum, RingHom.id_apply] }
  have hinner (h g : Noise n) : inner ℝ (L h) (L g) = inner ℝ h g := by
    change inner ℝ (∑ i, T i (h i)) (∑ j, T j (g j)) = _
    rw [sum_inner, PiLp.inner_apply]
    apply Finset.sum_congr rfl
    intro i _
    rw [inner_sum]
    have heq : (∑ j, inner ℝ (T i (h i)) (T j (g j))) = inner ℝ (T i (h i)) (T i (g i)) := by
      apply Finset.sum_eq_single i
      · intro j _ hji
        exact hcross i j hji.symm _ _
      · simp only [Finset.mem_univ, not_true_eq_false, false_implies]
    rw [heq, (T i).inner_map_map]
  let U := L.isometryOfInner hinner
  have hversion (h : Noise n) : (U h : Ω → ℝ) =ᵐ[P]
      fun ω => ∑ i, (T i (h i) : Ω → ℝ) ω := by
    change ((∑ i, T i (h i) : Lp ℝ 2 P) : Ω → ℝ) =ᵐ[P] _
    exact Lp.coeFn_fun_finsetSum _ _
  have hgauss (h : Noise n) : HasGaussianLaw (U h : Ω → ℝ) P :=
    ((hi h).hasGaussianLaw_fun_sum (fun i => (hW i).2.1.hasGaussianLaw_eval (h i))).congr
      (hversion h).symm
  have hmean (h : Noise n) : Integrable (U h : Ω → ℝ) P ∧
      (∫ ω, (U h : Ω → ℝ) ω ∂P) = 0 := by
    have hi' (i : Fin (n + 1)) := (hW i).2.2.1 (h i)
    refine ⟨(integrable_finsetSum _ fun i _ => (hi' i).1).congr (hversion h).symm, ?_⟩
    rw [integral_congr_ae (hversion h), integral_finsetSum _ (fun i _ => (hi' i).1)]
    exact Finset.sum_eq_zero fun i _ => (hi' i).2
  refine ⟨U, isIsonormalProcess_of_linearIsometry P U hmean
    (gaussian_process_of_L2_scalars P U hgauss), ?_⟩
  intro i t
  have heq : U (PiLp.single 2 i (orientedIntervalTest t)) = T i (orientedIntervalTest t) := by
    change (∑ j, T j ((PiLp.single 2 i (orientedIntervalTest t) : Noise n) j)) = _
    simp only [PiLp.single_apply, apply_ite, map_zero, Finset.sum_ite_eq', Finset.mem_univ,
      ite_true]
  rw [heq]
  exact hpoint i t

/-- Oriented interval indicators have absolute value at most one;
Z, `eq:mollification`, pinned ZH-E6 §7.2. -/
private theorem abs_orientedInterval_le_one (z y : ℝ) : |orientedInterval z y| ≤ 1 := by
  by_cases hy : 0 < y
  · by_cases hz : y ≤ z <;> simp [orientedInterval, mem_Ioc, hy, hz, not_le.mpr hy]
  · by_cases hz : z < y <;> simp [orientedInterval, mem_Ioc, hy, hz, le_of_not_gt hy]

/-- Integration of a compactly supported derivative against an oriented
interval gives its negative value; Z, `eq:mollification`, pinned ZH-E6 §7.2. -/
private theorem integral_deriv_orientedInterval {g : ℝ → ℝ} (hg : ContDiff ℝ 1 g)
    (hc : HasCompactSupport g) (y : ℝ) :
    Integrable (fun z => deriv g z * orientedInterval z y) ∧
      (∫ z, deriv g z * orientedInterval z y) = -g y := by
  have hdi : Integrable (deriv g) :=
    (hg.continuous_deriv le_rfl).integrable_of_hasCompactSupport hc.deriv
  refine ⟨hdi.mul_bdd (GaussianAnalysis.measurable_orientedInterval.comp (measurable_id.prodMk
    measurable_const)).aestronglyMeasurable
    (Eventually.of_forall fun z => by simpa only [Real.norm_eq_abs] using
      abs_orientedInterval_le_one z y), ?_⟩
  by_cases hy : 0 < y
  · have he : (fun z => deriv g z * orientedInterval z y) = (Ici y).indicator (deriv g) := by
      funext z
      by_cases hz : y ≤ z <;> simp [orientedInterval, mem_Ioc, hy, not_le.mpr hy, hz]
    rw [he, integral_indicator measurableSet_Ici, integral_Ici_eq_integral_Ioi]
    exact hc.integral_Ioi_deriv_eq hg y
  · have he : (fun z => deriv g z * orientedInterval z y) = (Iio y).indicator (fun z => -deriv g z)
    := by
      funext z
      by_cases hz : z < y <;> simp [orientedInterval, mem_Ioc, hy, le_of_not_gt hy, hz]
    rw [he, integral_indicator measurableSet_Iio, integral_neg,
      ← integral_Iic_eq_integral_Iio, hc.integral_Iic_deriv_eq hg]

/-- A compact smooth test is minus the integral of its derivative against
the Brownian interval tests; Z, `eq:mollification`, pinned ZH-E6 §7.2. -/
private theorem integral_deriv_smul_intervalTest {g : ℝ → ℝ} (hg : ContDiff ℝ 1 g)
    (hc : HasCompactSupport g) :
    Integrable (fun z => deriv g z • orientedIntervalTest z) ∧
      (∫ z, deriv g z • orientedIntervalTest z) =
        -(hg.continuous.memLp_of_hasCompactSupport hc (p := 2)).toLp g := by
  have hdi : Integrable (deriv g) :=
    (hg.continuous_deriv le_rfl).integrable_of_hasCompactSupport hc.deriv
  have hi : Integrable (fun z => deriv g z • orientedIntervalTest z) :=
    ((hg.continuous_deriv le_rfl).smul
      GaussianAnalysis.OneJumpLocalization.continuous_orientedIntervalTest
      ).integrable_of_hasCompactSupport hc.deriv.smul_right
  refine ⟨hi, ?_⟩
  apply (innerSL_inj (𝕜 := ℝ)).mp
  apply ContinuousLinearMap.ext_on dense_span_orientedIntervalTest_provider
  rintro _ ⟨a, rfl⟩
  have hja : Integrable (orientedInterval a) := by
    have h (u v : ℝ) : MemLp ((Ioc u v).indicator (fun _ : ℝ => (1 : ℝ))) 1 volume :=
      memLp_indicator_const 1 measurableSet_Ioc.nullMeasurableSet 1 (Or.inr measure_Ioc_lt_top.ne)
    exact memLp_one_iff_integrable.mp ((h 0 a).sub (h a 0))
  -- Absolute product integrability is established before signed Fubini.
  have hp : Integrable (fun p : ℝ × ℝ => deriv g p.1 * orientedInterval p.1 p.2 * orientedInterval a
    p.2) := by
    have hm : AEStronglyMeasurable (fun p : ℝ × ℝ => orientedInterval p.1 p.2)
        (volume.prod volume) := GaussianAnalysis.measurable_orientedInterval.aestronglyMeasurable
    have hb := (hdi.mul_prod hja).bdd_mul hm
      (Eventually.of_forall fun p => by simpa only [Real.norm_eq_abs] using
        abs_orientedInterval_le_one p.1 p.2)
    apply hb.congr
    exact Eventually.of_forall fun p => by dsimp only [Function.uncurry]; ring
  have hinner (z : ℝ) : inner ℝ (orientedIntervalTest z) (orientedIntervalTest a) =
      ∫ y, orientedInterval z y * orientedInterval a y := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [(orientedIntervalTest_properties_provider z z).1,
      (orientedIntervalTest_properties_provider a a).1] with y hz ha
    simp only [hz, ha, Real.inner_apply]
  change inner ℝ (∫ z, deriv g z • orientedIntervalTest z) (orientedIntervalTest a) = _
  calc
    _ = ∫ z, deriv g z * inner ℝ (orientedIntervalTest z) (orientedIntervalTest a) := by
      rw [real_inner_comm (orientedIntervalTest a) (∫ z, deriv g z • orientedIntervalTest z),
        ← integral_inner hi]
      apply integral_congr_ae
      exact Eventually.of_forall fun z => by
        dsimp only
        rw [inner_smul_right, real_inner_comm (orientedIntervalTest z) (orientedIntervalTest a)]
    _ = ∫ z, ∫ y, deriv g z * orientedInterval z y * orientedInterval a y := by
      apply integral_congr_ae
      exact Eventually.of_forall fun z => by
        dsimp only
        rw [hinner, ← integral_const_mul]
        congr 1
        funext y
        ring
    _ = ∫ y, ∫ z, deriv g z * orientedInterval z y * orientedInterval a y := integral_integral_swap
      hp
    _ = ∫ y, -g y * orientedInterval a y := by
      apply integral_congr_ae
      exact Eventually.of_forall fun y => by
        dsimp only
        rw [integral_mul_const, (integral_deriv_orientedInterval hg hc y).2]
    _ = _ := by
      change _ = inner ℝ (-((hg.continuous.memLp_of_hasCompactSupport hc (p := 2)).toLp g))
        (orientedIntervalTest a)
      rw [L2.inner_def]
      apply integral_congr_ae
      filter_upwards [Lp.coeFn_neg ((hg.continuous.memLp_of_hasCompactSupport hc (p := 2)).toLp g),
        (hg.continuous.memLp_of_hasCompactSupport hc (p := 2)).coeFn_toLp,
        (orientedIntervalTest_properties_provider a a).1] with y hn hg0 ha
      simp only [hn, hg0, ha, Pi.neg_apply, Real.inner_apply]

/-- The Brownian interval isometry evaluates a compact smooth test by ordinary
integration by parts; Z, `eq:mollification`, pinned ZH-E6 §7.2. -/
private theorem brownian_isometry_compact_test {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (B : Ω → C(ℝ, ℝ)) (hB : Measurable B)
    (T : Lp ℝ 2 (volume : Measure ℝ) →L[ℝ] Lp ℝ 2 P)
    (hT : ∀ z, (T (orientedIntervalTest z) : Ω → ℝ) =ᵐ[P] fun sample => B sample z)
    (g : ℝ → ℝ) (hg : ContDiff ℝ 1 g) (hc : HasCompactSupport g) :
    (T ((hg.continuous.memLp_of_hasCompactSupport hc (p := 2)).toLp g) : Ω → ℝ) =ᵐ[P]
      fun sample => -∫ z, deriv g z * B sample z := by
  have heval : Continuous (fun p : C(ℝ, ℝ) × ℝ => p.1 p.2) := continuous_fst.eval continuous_snd
  have hr : StronglyMeasurable (fun p : ℝ × Ω => deriv g p.1 * B p.2 p.1) :=
    (((hg.continuous_deriv le_rfl).measurable.comp measurable_fst).mul
      (heval.measurable.comp ((hB.comp measurable_snd).prodMk measurable_fst))).stronglyMeasurable
  have hsection : ∀ᵐ z ∂volume, (fun sample => deriv g z * B sample z) =ᵐ[P]
      (T (deriv g z • orientedIntervalTest z) : Ω → ℝ) := by
    apply Eventually.of_forall
    intro z
    rw [map_smul]
    filter_upwards [hT z, Lp.coeFn_smul (deriv g z) (T (orientedIntervalTest z))] with sample hz hs
    rw [hs, Pi.smul_apply, smul_eq_mul, hz]
  have hid := integral_deriv_smul_intervalTest hg hc
  obtain ⟨_, _, _, _, he⟩ := integral_parameterized_image_ae_provider volume P T
    (fun z => deriv g z • orientedIntervalTest z) hid.1
    (fun p => deriv g p.1 * B p.2 p.1) hr hsection
  rw [hid.2, map_neg] at he
  filter_upwards [he, Lp.coeFn_neg (T ((hg.continuous.memLp_of_hasCompactSupport hc (p := 2)).toLp
    g))]
    with sample hs hn
  rw [hn, Pi.neg_apply] at hs
  linarith only [hs]


/-- Each level embeds isometrically into the noise direct sum;
Z, `lem:Gaussian-IBP`. -/
noncomputable def singleIsometry {n : ℕ} (i : Fin (n + 1)) :
    Lp ℝ 2 (volume : Measure ℝ) →ₗᵢ[ℝ] Noise n where
  toFun := fun f => PiLp.single 2 i f
  map_add' f g := PiLp.single_add
    (β := fun _ : Fin (n + 1) => Lp ℝ 2 (volume : Measure ℝ)) 2 i (a := f) (b := g)
  map_smul' c f := by
    apply PiLp.ext
    intro j
    simp only [PiLp.single_apply, PiLp.smul_apply, RingHom.id_apply]
    by_cases hj : j = i <;> simp only [hj, ite_true, ite_false, smul_zero]
  norm_map' f := PiLp.norm_single 2 (fun _ : Fin (n + 1) => Lp ℝ 2 (volume : Measure ℝ)) i f

/-- The original compact convolution has the prescribed spatial derivative;
Z, `eq:mollification`. -/
theorem smoothed_hasDerivAt {β : PositiveReal} {n : ℕ}
    (M : PolyModel β n) (φ : RealMollifier) (ε : Scale)
    (i : Fin (n + 1)) (t : ℝ) :
    HasDerivAt ((smoothedModel M φ ε).val i) (noiseε M φ ε i t) t := by
  let δ : PositiveReal := ⟨ε.val, ε.property.1⟩
  have h := (StationaryOneLevel.continuous_mollification_provider φ.toFun
    (mollifier_domain φ) δ).2.2.2 (fun _ => M.val.val i) 0 t
  have heq : ((smoothedModel M φ ε).val i : ℝ → ℝ) =
      fun u => ∫ r, StationaryOneLevel.smoothingIntegrand φ.toFun δ
        (fun _ v => M.val.val i v) 0 u r := by
    funext u
    exact (mollification_change_variable M.val.val i φ.toFun (mollifier_domain φ) δ u).2.2.symm
  unfold noiseε
  rw [heq, h.deriv]
  exact h

/-- The Brownian interval isometry evaluates its mollified interval test as
the actual pinned convolution; Z, `eq:mollification`. -/
theorem interval_coordinate {β : PositiveReal} {n : ℕ}
    (P : Measure (PolyModel β n)) [IsProbabilityMeasure P]
    (T : Lp ℝ 2 (volume : Measure ℝ) →L[ℝ] Lp ℝ 2 P)
    (i : Fin (n + 1))
    (hT : ∀ z, (T (orientedIntervalTest z) : PolyModel β n → ℝ) =ᵐ[P]
      fun M => M.val.val i z)
    (φ : RealMollifier) (ε : Scale) (t : ℝ) :
    (T (φ.intervalTest ⟨ε.val, ε.property.1⟩ t) : PolyModel β n → ℝ) =ᵐ[P]
      fun M => (smoothedModel M φ ε).val i t := by
  let δ : PositiveReal := ⟨ε.val, ε.property.1⟩
  let g := φ.intervalFunction δ t
  have hp := φ.intervalFunction_properties_provider δ t
  have hg : ContDiff ℝ 1 g := hp.1.of_le (by simp)
  have hc : HasCompactSupport g := isCompact_Icc.of_isClosed_subset isClosed_closure hp.2.1
  have htest : (hg.continuous.memLp_of_hasCompactSupport hc (p := 2)).toLp g =
      φ.intervalTest δ t := by
    apply Lp.ext
    exact (hg.continuous.memLp_of_hasCompactSupport hc (p := 2)).coeFn_toLp.trans
      (φ.tests_coeFn_provider δ t).2.symm
  have hm : Measurable (fun M : PolyModel β n => M.val.val i) :=
    (measurable_pi_apply i).comp (measurable_subtype_coe.comp measurable_subtype_coe)
  have he := brownian_isometry_compact_test P (fun M => M.val.val i) hm T hT g hg hc
  rw [htest] at he
  filter_upwards [he] with M hM
  rw [hM]
  have hk := φ.rescale_properties_provider δ
  have heven : ∀ r, φ.rescale δ (-r) = φ.rescale δ r := hk.2.1
  have hkc := φ.rescale_compactSupport δ
  have hi₀ : Integrable (fun z => φ.rescale δ z * M.val.val i z) :=
    (hk.1.continuous.mul (M.val.val i).continuous).integrable_of_hasCompactSupport hkc.mul_right
  have hi₁ : Integrable (fun z => φ.rescale δ (z - t) * M.val.val i z) :=
    ((hk.1.continuous.comp (continuous_id.sub continuous_const)).mul
      (M.val.val i).continuous).integrable_of_hasCompactSupport
        (hkc.comp_homeomorph (Homeomorph.subRight t)).mul_right
  have hder : deriv g = fun z => φ.rescale δ z - φ.rescale δ (z - t) :=
    funext fun z => (hp.2.2.2 z).deriv
  have hiA : Integrable (fun r => φ.rescale δ r * M.val.val i (t - r)) := by
    simpa only [sub_sub_cancel_left, heven] using hi₁.comp_sub_left t
  have hiB : Integrable (fun r => φ.rescale δ r * M.val.val i (-r)) := by
    simpa only [heven] using hi₀.comp_neg
  have hA : (∫ r, φ.rescale δ r * M.val.val i (t - r)) =
      ∫ z, φ.rescale δ (z - t) * M.val.val i z := by
    simpa only [sub_sub_cancel_left, heven] using
      integral_sub_left_eq_self (fun z => φ.rescale δ (z - t) * M.val.val i z) volume t
  have hB : (∫ r, φ.rescale δ r * M.val.val i (-r)) =
      ∫ z, φ.rescale δ z * M.val.val i z := by
    simpa only [heven] using integral_neg_eq_self
      (fun z => φ.rescale δ z * M.val.val i z) volume
  have henv : (smoothedModel M φ ε).val i t =
      ∫ r, φ.rescale δ r * (M.val.val i (t - r) - M.val.val i (-r)) :=
    (mollification_change_variable M.val.val i φ.toFun (mollifier_domain φ) δ t).2.2.symm
  rw [hder, henv]
  simp_rw [sub_mul, mul_sub]
  rw [integral_sub hi₀ hi₁, integral_sub hiA hiB, hA, hB]
  ring

/-- The same isometry evaluates its slope test as the pathwise mollified
noise; Z, `eq:mollification`. -/
theorem slope_coordinate {β : PositiveReal} {n : ℕ}
    (P : Measure (PolyModel β n)) [IsProbabilityMeasure P]
    (T : Lp ℝ 2 (volume : Measure ℝ) →L[ℝ] Lp ℝ 2 P)
    (i : Fin (n + 1))
    (hT : ∀ z, (T (orientedIntervalTest z) : PolyModel β n → ℝ) =ᵐ[P]
      fun M => M.val.val i z)
    (φ : RealMollifier) (ε : Scale) (t : ℝ) :
    (T (φ.slopeTest ⟨ε.val, ε.property.1⟩ t) : PolyModel β n → ℝ) =ᵐ[P]
      fun M => noiseε M φ ε i t := by
  let δ : PositiveReal := ⟨ε.val, ε.property.1⟩
  let g (z : ℝ) := φ.rescale δ (t - z)
  have hp := φ.rescale_properties_provider δ
  have hg : ContDiff ℝ 1 g := (hp.1.comp (contDiff_const.sub contDiff_id)).of_le (by simp)
  have hc : HasCompactSupport g :=
    (φ.rescale_compactSupport δ).comp_homeomorph (Homeomorph.subLeft t)
  have hder (z : ℝ) : deriv g z = -((δ.val⁻¹) ^ 2 * deriv φ.toFun ((t - z) / δ.val)) := by
    have hd := ((φ.smooth.differentiable (by simp)).differentiableAt.hasDerivAt.comp z
      (((hasDerivAt_id z).const_sub t).div_const δ.val)).const_mul δ.val⁻¹
    have hd' : HasDerivAt g (δ.val⁻¹ * (deriv φ.toFun ((t - z) / δ.val) * (-1 / δ.val))) z := by
      simpa only [g, RealMollifier.rescale, Function.comp_def, id_eq] using hd
    rw [hd'.deriv]
    simp only [div_eq_mul_inv]
    ring
  have htest : (hg.continuous.memLp_of_hasCompactSupport hc (p := 2)).toLp g =
      φ.slopeTest δ t := by
    apply Lp.ext
    exact (hg.continuous.memLp_of_hasCompactSupport hc (p := 2)).coeFn_toLp.trans
      (φ.tests_coeFn_provider δ t).1.symm
  have hm : Measurable (fun M : PolyModel β n => M.val.val i) :=
    (measurable_pi_apply i).comp (measurable_subtype_coe.comp measurable_subtype_coe)
  have he := brownian_isometry_compact_test P (fun M => M.val.val i) hm T hT g hg hc
  rw [htest] at he
  filter_upwards [he] with M hM
  have hd := (StationaryOneLevel.continuous_mollification_provider φ.toFun
    (mollifier_domain φ) δ).2.2.2 (fun _ => M.val.val i) 0 t
  have heq : ((smoothedModel M φ ε).val i : ℝ → ℝ) =
      fun u => ∫ r, StationaryOneLevel.smoothingIntegrand φ.toFun δ
        (fun _ v => M.val.val i v) 0 u r := by
    funext u
    exact (mollification_change_variable M.val.val i φ.toFun (mollifier_domain φ) δ u).2.2.symm
  rw [hM]
  change -(∫ z, deriv g z * M.val.val i z) = deriv ((smoothedModel M φ ε).val i) t
  rw [heq, hd.deriv]
  simp_rw [hder, neg_mul, integral_neg, neg_neg]
  rfl

/-- Independent model coordinates admit one common isonormal environment;
Z, `eq:mollification`, `lem:Gaussian-IBP`. -/
theorem exists_environment {β : PositiveReal} {n : ℕ}
    (P : Measure (PolyModel β n)) [IsProbabilityMeasure P]
    (hB : ∀ i, IsTwoSidedBrownianReal (fun M => M.val.val i) P)
    (hind : iIndepFun (fun i M => M.val.val i) P) :
    ∃ W : Noise n → PolyModel β n → ℝ, IsIsonormalProcess P W ∧
      ∀ (φ : RealMollifier) (ε : Scale) i t,
        (W (PiLp.single 2 i (φ.intervalTest ⟨ε.val, ε.property.1⟩ t)) =ᵐ[P]
          fun M => (smoothedModel M φ ε).val i t) ∧
        (W (PiLp.single 2 i (φ.slopeTest ⟨ε.val, ε.property.1⟩ t)) =ᵐ[P]
          fun M => noiseε M φ ε i t) := by
  obtain ⟨T, hT, hpaths⟩ := exists_interval_isometry P (fun i M => M.val.val i) hB hind
  refine ⟨fun h => (T h : PolyModel β n → ℝ), hT, ?_⟩
  intro φ ε i t
  let Ti := T.toContinuousLinearMap.comp (singleIsometry i).toContinuousLinearMap
  exact ⟨interval_coordinate P Ti i (hpaths i) φ ε t,
    slope_coordinate P Ti i (hpaths i) φ ε t⟩

/-- Sum of terminal and bulk segment loadings; Z,
`eq:bulk-Malliavin-derivative`, `eq:terminal-Malliavin-derivative`. -/
noncomputable def loading {n : ℕ} (g : ℝ → Lp ℝ 2 (volume : Measure ℝ))
    (x : ℝ) (k : Fin (n + 1)) (γ : JumpTimes (n - k.val)) : Noise n :=
  PiLp.single 2 (Fin.last n) (g (x + jump γ (Fin.last (n - k.val)))) +
    ∑ j : Fin (n - k.val), PiLp.single 2 ⟨k.val + j.val, by omega⟩
      (g (x + jump γ j.succ) - g (x + jump γ j.castSucc))

/-- Almost sure linearity evaluates every segment of the Hamiltonian;
Z, `eq:bulk-Malliavin-derivative`, `eq:terminal-Malliavin-derivative`. -/
theorem loading_coordinate {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (P : Measure Ω) (W : Noise n → Ω → ℝ) (hW : IsIsonormalProcess P W)
    (g : ℝ → Lp ℝ 2 (volume : Measure ℝ)) (V : Fin (n + 1) → ℝ → Ω → ℝ)
    (hV : ∀ i t, W (PiLp.single 2 i (g t)) =ᵐ[P] V i t)
    (x : ℝ) (k : Fin (n + 1)) (γ : JumpTimes (n - k.val)) :
    W (loading g x k γ) =ᵐ[P] fun ω =>
      V (Fin.last n) (x + jump γ (Fin.last (n - k.val))) ω +
        ∑ j : Fin (n - k.val),
          (V ⟨k.val + j.val, by omega⟩ (x + jump γ j.succ) ω -
            V ⟨k.val + j.val, by omega⟩ (x + jump γ j.castSucc) ω) := by
  classical
  let b (j : Fin (n - k.val)) : Noise n := PiLp.single 2 ⟨k.val + j.val, by omega⟩
    (g (x + jump γ j.succ) - g (x + jump γ j.castSucc))
  have hb (j : Fin (n - k.val)) : W (b j) =ᵐ[P] fun ω =>
      V ⟨k.val + j.val, by omega⟩ (x + jump γ j.succ) ω -
        V ⟨k.val + j.val, by omega⟩ (x + jump γ j.castSucc) ω := by
    have hs := hW.2.2.2.1 1 (-1)
      (PiLp.single 2 ⟨k.val + j.val, by omega⟩ (g (x + jump γ j.succ)))
      (PiLp.single 2 ⟨k.val + j.val, by omega⟩ (g (x + jump γ j.castSucc)))
    simp only [one_smul, neg_one_smul, one_mul, neg_one_mul, ← sub_eq_add_neg,
      ← PiLp.single_sub] at hs
    filter_upwards [hs, hV ⟨k.val + j.val, by omega⟩ (x + jump γ j.succ),
      hV ⟨k.val + j.val, by omega⟩ (x + jump γ j.castSucc)] with ω hs h₁ h₂
    exact hs.trans (congrArg₂ (· - ·) h₁ h₂)
  have hsum := hW.sum_ae Finset.univ (fun _ : Fin (n - k.val) => 1) b
  simp only [one_smul, one_mul] at hsum
  have hadd := hW.2.2.2.1 1 1
    (PiLp.single 2 (Fin.last n) (g (x + jump γ (Fin.last (n - k.val))))) (∑ j, b j)
  simp only [one_smul, one_mul] at hadd
  filter_upwards [hadd, hsum, ae_all_iff.mpr hb,
    hV (Fin.last n) (x + jump γ (Fin.last (n - k.val)))] with ω ha hs hb' ht
  change W (_ + ∑ j, b j) ω = _
  rw [ha, ht, hs]
  congr 1
  exact Finset.sum_congr rfl fun j _ => hb' j

/-- The Hamiltonian's spatial derivative is its terminal noise plus bulk
noise differences; Z, `eq:mollified-spatial-derivative`. -/
theorem velocity_formula {β : PositiveReal} {n : ℕ}
    (M : PolyModel β n) (φ : RealMollifier) (ε : Scale)
    (x : ℝ) (k : Fin (n + 1)) (γ : JumpTimes (n - k.val)) :
    velocityε M φ ε x k γ =
      noiseε M φ ε (Fin.last n) (x + jump γ (Fin.last (n - k.val))) +
        ∑ j : Fin (n - k.val),
          (noiseε M φ ε ⟨k.val + j.val, by omega⟩ (x + jump γ j.succ) -
            noiseε M φ ε ⟨k.val + j.val, by omega⟩ (x + jump γ j.castSucc)) := by
  have hd (i : Fin (n + 1)) (a : ℝ) :=
    (smoothed_hasDerivAt M φ ε i (x + a)).comp x ((hasDerivAt_id x).add_const a)
  simp only [Function.comp_def, mul_one] at hd
  have hsum := HasDerivAt.fun_sum fun j (_ : j ∈ (Finset.univ : Finset (Fin (n - k.val)))) =>
    (hd ⟨k.val + j.val, by omega⟩ (jump γ j.succ)).sub
      (hd ⟨k.val + j.val, by omega⟩ (jump γ j.castSucc))
  exact ((hd (Fin.last n) (jump γ (Fin.last (n - k.val)))).add hsum).deriv

/-- Jump evaluations are continuous on the replica space; Z, `eq:H`. -/
theorem continuous_jump {m : ℕ} (j : Fin (m + 1)) :
    Continuous (fun γ : JumpTimes m => jump γ j) := by
  unfold jump
  split
  · exact continuous_const
  · exact continuous_apply _

/-- A continuous spatial test gives continuous segment loadings;
Z, `eq:bulk-Malliavin-derivative`, `eq:terminal-Malliavin-derivative`. -/
theorem loading_continuous {n : ℕ} {g : ℝ → Lp ℝ 2 (volume : Measure ℝ)}
    (hg : Continuous g) (x : ℝ) (k : Fin (n + 1)) : Continuous (loading g x k) := by
  have hsingle (i : Fin (n + 1)) :
      Continuous (fun u : Lp ℝ 2 (volume : Measure ℝ) => (PiLp.single 2 i u : Noise n)) :=
    (singleIsometry i).continuous
  have he (j : Fin (n - k.val + 1)) :
      Continuous (fun γ : JumpTimes (n - k.val) => g (x + jump γ j)) :=
    hg.comp (continuous_const.add (continuous_jump j))
  exact ((hsingle _).comp (he _)).add (continuous_finsetSum _ fun j _ =>
    (hsingle _).comp ((he j.succ).sub (he j.castSucc)))

/-- Bounded spatial tests give a deterministic bound on all segment loadings;
Z, `lem:mollified-ibp`. -/
theorem loading_norm_le {n : ℕ} (g : ℝ → Lp ℝ 2 (volume : Measure ℝ))
    (x : ℝ) (k : Fin (n + 1)) (γ : JumpTimes (n - k.val))
    (R : ℝ) (hR : ∀ j : Fin (n - k.val + 1), ‖g (x + jump γ j)‖ ≤ R) :
    ‖loading g x k γ‖ ≤ (2 * (n - k.val : ℕ) + 1) * R := by
  have hb (j : Fin (n - k.val)) :
      ‖(PiLp.single 2 ⟨k.val + j.val, by omega⟩
        (g (x + jump γ j.succ) - g (x + jump γ j.castSucc)) : Noise n)‖ ≤ 2 * R := by
    rw [PiLp.norm_single]
    exact (norm_sub_le _ _).trans (by linarith only [hR j.succ, hR j.castSucc])
  calc
    _ ≤ ‖(PiLp.single 2 (Fin.last n) (g (x + jump γ (Fin.last (n - k.val)))) : Noise n)‖ +
        ∑ j : Fin (n - k.val), ‖(PiLp.single 2 ⟨k.val + j.val, by omega⟩
          (g (x + jump γ j.succ) - g (x + jump γ j.castSucc)) : Noise n)‖ :=
      (norm_add_le _ _).trans (add_le_add le_rfl (norm_sum_le _ _))
    _ ≤ R + ∑ _j : Fin (n - k.val), (2 * R) := by
      rw [PiLp.norm_single]
      exact add_le_add (hR _) (Finset.sum_le_sum fun j _ => hb j)
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

/-- Integrability of the derivative convolution paired with `noise_formula`;
Z, `eq:mollification`. -/
theorem noise_formula_integrable {β : PositiveReal} {n : ℕ} (M : PolyModel β n)
    (φ : RealMollifier) (ε : Scale) (i : Fin (n + 1)) (t : ℝ) :
    Integrable (StationaryOneLevel.slopeIntegrand φ.toFun
      ⟨ε.val, ε.property.1⟩ (fun _ v => M.val.val i v) 0 t) :=
  ((StationaryOneLevel.continuous_mollification_provider φ.toFun (mollifier_domain φ)
    ⟨ε.val, ε.property.1⟩).1 (fun _ : Fin 2 => M.val.val i) 0 t).2

/-- The pathwise noise is the compact-kernel derivative convolution;
Z, `eq:mollification`. -/
theorem noise_formula {β : PositiveReal} {n : ℕ} (M : PolyModel β n)
    (φ : RealMollifier) (ε : Scale) (i : Fin (n + 1)) (t : ℝ) :
    noiseε M φ ε i t = ∫ r, StationaryOneLevel.slopeIntegrand φ.toFun
      ⟨ε.val, ε.property.1⟩ (fun _ v => M.val.val i v) 0 t r := by
  let δ : PositiveReal := ⟨ε.val, ε.property.1⟩
  have hd := (StationaryOneLevel.continuous_mollification_provider φ.toFun
    (mollifier_domain φ) δ).2.2.2 (fun _ => M.val.val i) 0 t
  have heq : ((smoothedModel M φ ε).val i : ℝ → ℝ) =
      fun u => ∫ r, StationaryOneLevel.smoothingIntegrand φ.toFun δ
        (fun _ v => M.val.val i v) 0 u r := by
    funext u
    exact (mollification_change_variable M.val.val i φ.toFun (mollifier_domain φ) δ u).2.2.symm
  unfold noiseε
  rw [heq]
  exact hd.deriv

/-- The actual noise version is jointly continuous in the model and space;
Z, `eq:mollification`, `lem:mollified-ibp`, before Fubini. -/
theorem noise_continuous {β : PositiveReal} {n : ℕ} (φ : RealMollifier)
    (ε : Scale) (i : Fin (n + 1)) :
    Continuous (fun z : PolyModel β n × ℝ => noiseε z.1 φ ε i z.2) := by
  have hpaths : Continuous (fun M : PolyModel β n => fun _ : Fin 2 => M.val.val i) :=
    continuous_pi fun _ => (continuous_apply i).comp (continuous_subtype_val.comp
      continuous_subtype_val)
  have hc := (StationaryOneLevel.continuous_mollification_provider φ.toFun
    (mollifier_domain φ) ⟨ε.val, ε.property.1⟩).2.2.1
  have h := (continuous_apply 0).comp (hc.comp ((hpaths.comp continuous_fst).prodMk continuous_snd))
  simpa only [noise_formula, Function.comp_def, hpaths] using h

/-- The spatial insertion is jointly continuous in the model and the
whole replica; Z, `eq:mollified-spatial-derivative`, `lem:mollified-ibp`. -/
theorem velocity_continuous {β : PositiveReal} {n : ℕ} (φ : RealMollifier)
    (ε : Scale) (x : ℝ) (k : Fin (n + 1)) :
    Continuous (fun z : PolyModel β n × JumpTimes (n - k.val) => velocityε z.1 φ ε x k z.2) := by
  have hc (i : Fin (n + 1)) (j : Fin (n - k.val + 1)) :
      Continuous (fun z : PolyModel β n × JumpTimes (n - k.val) =>
        noiseε z.1 φ ε i (x + jump z.2 j)) :=
    (noise_continuous φ ε i).comp (continuous_fst.prodMk
      (continuous_const.add ((continuous_jump j).comp continuous_snd)))
  simp_rw [velocity_formula]
  exact (hc _ _).add (continuous_finsetSum _ fun j _ =>
    (hc _ j.succ).sub (hc _ j.castSucc))

/-- The spatial insertion has a deterministic Hilbert norm bound;
Z, `eq:mollified-spatial-derivative`, `lem:mollified-ibp`. -/
theorem spatial_loading_bound {n : ℕ} (φ : RealMollifier) (ε : Scale)
    (x : ℝ) (γ : JumpTimes n) :
    ‖loading (φ.slopeTest ⟨ε.val, ε.property.1⟩) x 0 γ‖ ≤
      (2 * (n : ℝ) + 1) * ‖φ.slopeTest ⟨ε.val, ε.property.1⟩ 0‖ := by
  have hp := (φ.intervalTest_properties_provider ⟨ε.val, ε.property.1⟩).2.2.2
  have hn (u : ℝ) : ‖φ.slopeTest ⟨ε.val, ε.property.1⟩ u‖ = ‖φ.slopeTest ⟨ε.val, ε.property.1⟩ 0‖
    := by
    nlinarith only [hp u, hp 0, norm_nonneg (φ.slopeTest ⟨ε.val, ε.property.1⟩ u),
      norm_nonneg (φ.slopeTest ⟨ε.val, ε.property.1⟩ 0)]
  exact loading_norm_le _ x 0 γ _ (fun j => (hn _).le)

end PathLaws.StationaryOCY.BF.LocalNoise
