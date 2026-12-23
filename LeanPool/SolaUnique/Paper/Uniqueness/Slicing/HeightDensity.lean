/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Library.Sobolev.ScalarChain.NullPreimage
public import LeanPool.SolaUnique.Library.Measure.HeightDifferentiation.Density
public import LeanPool.SolaUnique.Library.Measure.HeightDifferentiation.RightLimit
public import LeanPool.SolaUnique.Library.Measure.VagueCompactness.Subsequence
public import Mathlib.Topology.ContinuousMap.ZeroAtInfty
public import Mathlib.Topology.ContinuousMap.BoundedCompactlySupported

import LeanPool.SolaUnique.Library.Measure.HeightDifferentiation.Interval

/-! # Slicing: Height Density -/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ZeroAtInfty CompactlySupported

namespace PLaplace.Paper.lemSlicing

/-- The open interval of positive heights. -/
def positiveHeights : TopologicalSpace.Opens ℝ := ⟨Ioi 0, isOpen_Ioi⟩

open Radon

private theorem heightInclusion : MeasurableEmbedding (Subtype.val : positiveHeights → ℝ) :=
  MeasurableEmbedding.subtypeVal isOpen_Ioi.measurableSet

private theorem bounded_height_set {E : Set positiveHeights} (hE : IsCompact E) :
    ∃ m : ℝ, 0 < m ∧ Subtype.val '' E ⊆ Ioo 0 m := by
  obtain ⟨b, hb⟩ := (hE.image continuous_subtypeVal).bddAbove
  refine ⟨max b 0 + 1, by positivity, ?_⟩
  rintro t ⟨s, hs, rfl⟩
  exact ⟨s.property, (hb ⟨s, hs, rfl⟩).trans_lt (by linarith [le_max_left b 0])⟩

private theorem positive_density {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {v f : X → ℝ} (hv : AEMeasurable v μ)
    (hzero : ∀ E : Set ℝ, volume E = 0 → ∀ᵐ x ∂μ, v x ∈ E → f x = 0)
    (hfin : ∀ m > 0, IntegrableOn f (v ⁻¹' Ioo 0 m) μ) :
    ∃ θ : positiveHeights → ℝ, Measurable θ ∧ (∀ t, 0 ≤ θ t) ∧
      (∀ m > 0, IntegrableOn θ (band positiveHeights 0 m) (heightVol positiveHeights)) ∧
      ∀ E : Set positiveHeights, MeasurableSet E →
        (∫⁻ t in E, ENNReal.ofReal (θ t) ∂heightVol positiveHeights) =
          ∫⁻ x in v ⁻¹' (Subtype.val '' E), ENNReal.ofReal (f x) ∂μ := by
  have hv' := hv.mono_ac (withDensity_absolutelyContinuous μ (fun x => ENNReal.ofReal (f x)))
  let ν := Measure.comap (Subtype.val : positiveHeights → ℝ)
    (Measure.map v (μ.withDensity fun x => ENNReal.ofReal (f x)))
  have hν (E : Set positiveHeights) (hE : MeasurableSet E) :
      ν E = ∫⁻ x in v ⁻¹' (Subtype.val '' E), ENNReal.ofReal (f x) ∂μ := by
    have him := heightInclusion.measurableSet_image.2 hE
    rw [heightInclusion.comap_apply, Measure.map_apply_of_aemeasurable hv' him,
        withDensity_apply₀ _ (hv.nullMeasurable him)]
  have hbound (m : ℝ) (hm : 0 < m) (E : Set positiveHeights) (hE : MeasurableSet E)
      (hsub : Subtype.val '' E ⊆ Ioo 0 m) : ν E < ⊤ := by
    rw [hν E hE]
    calc
      _ ≤ ∫⁻ x in v ⁻¹' Ioo 0 m, ENNReal.ofReal (f x) ∂μ :=
        lintegral_mono' (Measure.restrict_mono (preimage_mono hsub) le_rfl) le_rfl
      _ ≤ ∫⁻ x in v ⁻¹' Ioo 0 m, ‖f x‖ₑ ∂μ := lintegral_ofReal_le_lintegral_eNorm _
      _ < ⊤ := (hfin m hm).2
  have : IsFiniteMeasureOnCompacts ν := ⟨fun E hE => by
    obtain ⟨m, hm, hsub⟩ := bounded_height_set hE
    exact hbound m hm E hE.measurableSet hsub⟩
  let s : LocalSigned positiveHeights :=
    ⟨ν, 0, inferInstance, inferInstance, Measure.MutuallySingular.zero_right⟩
  have hac : s.pos + s.neg ≪ heightVol positiveHeights := by
    change ν + 0 ≪ _
    rw [add_zero]
    apply Measure.AbsolutelyContinuous.mk
    intro E hE hnull
    rw [heightVol, heightInclusion.comap_apply] at hnull
    rw [hν E hE]
    have hz := hzero _ hnull
    have hpre := hv.nullMeasurable (heightInclusion.measurableSet_image.2 hE)
    apply lintegral_eq_zero_of_ae_eq_zero
    filter_upwards [ae_restrict_of_ae hz, ae_restrict_mem₀ hpre] with x hx hxmem
    simp [hx hxmem]
  obtain ⟨θ, hθ, hpos⟩ := exists_heightDensity s hac
  have hnon := hpos rfl
  have hlint (E : Set positiveHeights) (hE : MeasurableSet E) :
      ∫⁻ t in E, ENNReal.ofReal (θ t) ∂heightVol positiveHeights =
        ∫⁻ x in v ⁻¹' (Subtype.val '' E), ENNReal.ofReal (f x) ∂μ := by
    rw [← withDensity_apply _ hE, ← hθ.2.2.1]
    exact hν E hE
  refine ⟨θ, hθ.1, hnon, fun m hm => ⟨hθ.1.aestronglyMeasurable, ?_⟩, hlint⟩
  have hE : MeasurableSet (band positiveHeights 0 m) :=
    J2_measurableSet_band positiveHeights 0 m
  change ∫⁻ t in band positiveHeights 0 m, ‖θ t‖ₑ ∂heightVol positiveHeights < ⊤
  have heq : (fun t => ‖θ t‖ₑ) = (fun t => ENNReal.ofReal (θ t)) :=
    funext fun t => Real.eNorm_eq_ofReal (hnon t)
  rw [heq]
  rw [← withDensity_apply _ hE, ← hθ.2.2.1]
  exact hbound m hm _ hE (by rintro t ⟨s, hs, rfl⟩; exact hs)

/-- A single density for all bounded positive height ranges. Restricting this identity to
each range gives the finite signed push-forward and compatible densities on overlaps. -/
def IsSlicingDensity {X : Type*} [MeasurableSpace X] (μ : Measure X) (v f : X → ℝ)
    (θ : positiveHeights → ℝ) : Prop :=
  Measurable θ ∧
  (∀ m > 0, IntegrableOn θ (band positiveHeights 0 m) (heightVol positiveHeights)) ∧
  ∀ m > 0, ∀ E : Set positiveHeights, MeasurableSet E → E ⊆ band positiveHeights 0 m →
    (∫ t in E, θ t ∂heightVol positiveHeights) = ∫ x in v ⁻¹' (Subtype.val '' E), f x ∂μ

private theorem signed_density {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {v f : X → ℝ} (hv : AEMeasurable v μ) (hf : AEMeasurable f μ)
    (hzero : ∀ E : Set ℝ, volume E = 0 → ∀ᵐ x ∂μ, v x ∈ E → f x = 0)
    (hfin : ∀ m > 0, IntegrableOn f (v ⁻¹' Ioo 0 m) μ) :
    ∃ θ, IsSlicingDensity μ v f θ ∧ (0 ≤ᵐ[μ] f → ∀ t, 0 ≤ θ t) := by
  obtain ⟨p, hp, hp0, hpi, hpE⟩ := positive_density hv hzero hfin
  have intP (E : Set positiveHeights) (hE : MeasurableSet E) :
      ∫ t in E, p t ∂heightVol positiveHeights =
        (∫⁻ x in v ⁻¹' (Subtype.val '' E), ENNReal.ofReal (f x) ∂μ).toReal := by
    rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hp0) hp.aestronglyMeasurable,
      hpE E hE]
  by_cases h : 0 ≤ᵐ[μ] f
  · refine ⟨p, ⟨hp, hpi, fun m hm E hE hsub => ?_⟩, fun _ => hp0⟩
    rw [intP E hE, integral_eq_lintegral_of_nonneg_ae (ae_restrict_of_ae h)
      hf.restrict.aestronglyMeasurable]
  have hzeroNeg (E : Set ℝ) (hE : volume E = 0) : ∀ᵐ x ∂μ, v x ∈ E → -f x = 0 := by
    filter_upwards [hzero E hE] with x hx hxE
    rw [hx hxE, neg_zero]
  obtain ⟨q, hq, hq0, hqi, hqE⟩ := positive_density hv hzeroNeg
    (fun m hm => (hfin m hm).neg)
  refine ⟨fun t => p t - q t, ⟨hp.sub hq, fun m hm => (hpi m hm).sub (hqi m hm),
    ?_⟩, fun h' => (h h').elim⟩
  intro m hm E hE hsub
  have hfi : IntegrableOn f (v ⁻¹' (Subtype.val '' E)) μ :=
    (hfin m hm).mono_set (preimage_mono (by rintro t ⟨s, hs, rfl⟩; exact hsub hs))
  rw [integral_sub ((hpi m hm).mono_set hsub) ((hqi m hm).mono_set hsub),
    integral_eq_lintegral_pos_part_sub_lintegral_neg_part hfi, intP E hE,
    integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hq0) hq.aestronglyMeasurable,
    hqE E hE]

/-- The extension of a positive-height density by zero to the real line. -/
noncomputable def extendHeight (θ : positiveHeights → ℝ) : ℝ → ℝ :=
  Function.extend Subtype.val θ 0

private theorem extendHeight_apply (θ : positiveHeights → ℝ) (t : positiveHeights) :
    extendHeight θ t = θ t :=
  Subtype.val_injective.extend_apply θ 0 t

private theorem extendHeight_zero (θ : positiveHeights → ℝ) {t : ℝ} (ht : t ≤ 0) :
    extendHeight θ t = 0 := by
  apply Function.extend_apply' _ _ _
  rintro ⟨s, rfl⟩
  exact (not_lt_of_ge ht) s.property

private theorem image_band {a b : ℝ} (ha : 0 ≤ a) :
    Subtype.val '' band positiveHeights a b = Ioo a b :=
  by
    change (Subtype.val : positiveHeights → ℝ) '' ((Subtype.val : positiveHeights → ℝ) ⁻¹' Ioo a b)
      = Ioo a b
    exact image_preimage_eq_of_subset fun t ht => ⟨⟨t, ha.trans_lt ht.1⟩, rfl⟩

private theorem locallyIntegrable_extend {θ : positiveHeights → ℝ}
    (hi : ∀ m > 0, IntegrableOn θ (band positiveHeights 0 m) (heightVol positiveHeights)) :
    LocallyIntegrable (extendHeight θ) volume := by
  refine locallyIntegrable_iff.2 fun K hK => ?_
  obtain ⟨b, hb⟩ := hK.bddAbove
  let m := max b 0 + 1
  have hm : 0 < m := by dsimp [m]; positivity
  have hi' : IntegrableOn (extendHeight θ) (Ioo 0 m) volume := by
    rw [IntegrableOn, ← J3_map_restrict positiveHeights measurableSet_Ioo
      (fun t ht => ht.1), heightInclusion.integrable_map_iff]
    have hh := hi m hm
    change Integrable θ ((heightVol positiveHeights).restrict
      ((Subtype.val : positiveHeights → ℝ) ⁻¹' Ioo 0 m)) at hh
    simpa only [Function.comp_def, extendHeight_apply] using hh
  have hzero : IntegrableOn (extendHeight θ) (Iic 0) volume := by
    exact (integrableOn_zero : IntegrableOn (fun _ : ℝ => (0 : ℝ)) (Iic 0) volume).congr_fun
      (fun _ ht => (extendHeight_zero θ ht).symm) measurableSet_Iic
  exact (hi'.union hzero).mono_set (fun t ht => by
    by_cases h : 0 < t
    · exact Or.inl ⟨h, (hb ht).trans_lt (by dsimp [m]; linarith [le_max_left b 0])⟩
    · exact Or.inr (le_of_not_gt h))

/-- The symmetric Lebesgue-point condition for a density in the height variable. -/
def HeightLebesguePoint (g : ℝ → ℝ) (k : ℝ) : Prop :=
  Tendsto (fun h : ℝ => (∫ t in Metric.closedBall k h, ‖g t - g k‖) / (2 * h))
    (𝓝[>] 0) (𝓝 0)

private theorem ae_heightLebesguePoint {g : ℝ → ℝ} (hg : LocallyIntegrable g volume) :
    ∀ᵐ k : ℝ, HeightLebesguePoint g k := by
  filter_upwards [IsUnifLocDoublingMeasure.ae_tendsto_average_norm_sub volume hg 1] with k hk
  have h := hk (fun _ : ℝ => k) (fun h : ℝ => h) tendsto_id (by
    filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
    simpa using hh.le)
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
  rw [setAverage_eq, measureReal_def, Real.volume_closedBall,
    ENNReal.toReal_ofReal (by positivity), smul_eq_mul, div_eq_inv_mul]

private theorem right_average_at_point {g : ℝ → ℝ} (hg : LocallyIntegrable g volume)
    {k : ℝ} (hk : HeightLebesguePoint g k) :
    Tendsto (fun h : ℝ => (∫ t in Ioo k (k + h), g t) / h) (𝓝[>] 0) (𝓝 (g k)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hupper := (tendsto_const_nhds (x := (2 : ℝ))).mul hk
  simp only [mul_zero] at hupper
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
    (Eventually.of_forall fun _ => norm_nonneg _) ?_
  filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
  have hsub : Ioo k (k + h) ⊆ Metric.closedBall k h := by
    rw [Real.closedBall_eq_Icc]
    intro t ht
    exact ⟨by linarith [ht.1], ht.2.le⟩
  have hi := hg.integrableOn_isCompact (isCompact_closedBall (x := k) (r := h))
  have hs := hi.mono_set hsub
  have hc : IntegrableOn (fun _ : ℝ => g k) (Ioo k (k + h)) volume :=
    integrableOn_const (by simp [Real.volume_Ioo])
  have hv : volume.real (Ioo k (k + h)) = h := by
    rw [measureReal_def, Real.volume_Ioo, ENNReal.toReal_ofReal (by linarith)]
    ring
  have heq : (∫ t in Ioo k (k + h), g t) / h - g k =
      (∫ t in Ioo k (k + h), g t - g k) / h := by
    rw [integral_sub hs hc, setIntegral_const, hv, smul_eq_mul]
    field_simp
  rw [heq, norm_div, Real.norm_eq_abs h, abs_of_pos hh]
  calc
    _ ≤ (∫ t in Ioo k (k + h), ‖g t - g k‖) / h :=
      (div_le_div_iff_of_pos_right hh).2 (norm_integral_le_integral_norm _)
    _ ≤ (∫ t in Metric.closedBall k h, ‖g t - g k‖) / h := by
      apply (div_le_div_iff_of_pos_right hh).2
      refine setIntegral_mono_set
        ((hi.sub (integrableOn_const (isCompact_closedBall (x := k) (r :=
            h)).measure_lt_top.ne)).norm)
        (Eventually.of_forall fun _ => norm_nonneg _) hsub.eventuallySubset
    _ = _ := by dsimp; field_simp

/-- The right strip integral divided by the strip width. -/
noncomputable def stripAverage {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (v f : X → ℝ) (k h : ℝ) : ℝ :=
  (∫ x in v ⁻¹' Ioo k (k + h), f x ∂μ) / h

/-- The integral of the density over an interval equals the corresponding strip integral. -/
theorem IsSlicingDensity.interval_mass {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {v f : X → ℝ} {θ : positiveHeights → ℝ} (hd : IsSlicingDensity μ v f θ)
    {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    (∫ t in a..b, extendHeight θ t) = ∫ x in v ⁻¹' Ioo a b, f x ∂μ := by
  rw [← J3_setIntegral_band θ (extendHeight_apply θ) hab.le
    (fun t ht => ha.trans_le ht.1)]
  have heq := hd.2.2 b (ha.trans hab) (band positiveHeights a b) (J2_measurableSet_band
      positiveHeights a b)
    (fun t ht => ⟨ha.trans ht.1, ht.2⟩)
  rwa [image_band ha.le] at heq

private theorem density_right {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {v f : X → ℝ} {θ : positiveHeights → ℝ} (hd : IsSlicingDensity μ v f θ)
    (k : positiveHeights) (hk : HeightLebesguePoint (extendHeight θ) k) :
    Tendsto (stripAverage μ v f k) (𝓝[>] 0) (𝓝 (θ k)) := by
  have hlim := right_average_at_point (locallyIntegrable_extend hd.2.1) hk
  rw [extendHeight_apply] at hlim
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
  rw [stripAverage, ← hd.interval_mass k.property (lt_add_of_pos_right _ hh),
    intervalIntegral.integral_of_le (le_add_of_nonneg_right hh.le),
    integral_Ioc_eq_integral_Ioo]

section TestFunctions

variable {X : Type*} [MetricSpace X] [LocallyCompactSpace X] [SecondCountableTopology X]

/-- Compactly supported uniform approximants to every test vanishing at infinity. -/
def UniformlyDenseTests (ψ : ℕ × ℕ → C_c(X, ℝ)) : Prop :=
  ∀ g : C₀(X, ℝ), ∀ ε > 0, ∃ i, ∀ x, |g x - ψ i x| ≤ ε

/-- The cutoffs increase pointwise from nonnegative values to one. -/
def CompactCutoffs (ζ : ℕ → C_c(X, ℝ)) : Prop :=
  (∀ i x, ζ i x ∈ Icc (0 : ℝ) 1) ∧ (∀ x, Monotone fun i => ζ i x) ∧
  ∀ x, Tendsto (fun i => ζ i x) atTop (𝓝 1)

private theorem exists_tests_and_cutoffs :
    ∃ (ψ : ℕ × ℕ → C_c(X, ℝ)) (ζ : ℕ → C_c(X, ℝ)),
      UniformlyDenseTests ψ ∧ CompactCutoffs ζ := by
  classical
  let K := CompactExhaustion.choice X
  have hc : ∀ i, ∃ χ : C(X, ℝ), tsupport χ ⊆ interior (K (i + 1)) ∧ EqOn χ 1 (K i) ∧
      ∀ x, χ x ∈ Icc (0 : ℝ) 1 := fun i =>
    exists_tsupport_one_of_isOpen_isClosed isOpen_interior
      ((K.isCompact (i + 1)).closure_of_subset interior_subset) (K.isCompact i).isClosed
      (K.subset_interior_succ i)
  choose χ hs h1 hI using hc
  let ζ : ℕ → C_c(X, ℝ) := fun i =>
    ⟨χ i, (K.isCompact (i + 1)).of_isClosed_subset (isClosed_tsupport _)
      ((hs i).trans interior_subset)⟩
  have hz : CompactCutoffs ζ := by
    refine ⟨hI, fun x => monotone_nat_of_le_succ (fun i => ?_), fun x => ?_⟩
    · by_cases hx : x ∈ K (i + 1)
      · change χ i x ≤ χ (i + 1) x
        rw [h1 (i + 1) hx]
        exact (hI i x).2
      · change χ i x ≤ χ (i + 1) x
        rw [image_eq_zero_of_notMem_tsupport (fun h => hx (interior_subset (hs i h)))]
        exact (hI (i + 1) x).1
    · obtain ⟨i, hi⟩ := K.exists_mem x
      refine tendsto_const_nhds.congr' (eventually_atTop.2 ⟨i, fun j hj => ?_⟩)
      exact (h1 j (K.subset hj hi)).symm
  obtain ⟨ψ, hψ⟩ := K2_approx (X := X)
  refine ⟨ψ, ζ, ?_, hz⟩
  intro g ε hε
  obtain ⟨A, hA, hg⟩ := mem_cocompact.1
    ((zero_at_infty g) (Metric.ball_mem_nhds 0 (half_pos hε)))
  obtain ⟨i, hi⟩ := K.exists_superset_of_isCompact hA
  let g' : C_c(X, ℝ) := ⟨(ζ i).toContinuousMap * g.toContinuousMap,
    (ζ i).hasCompactSupport.mul_right⟩
  obtain ⟨_, _, happrox⟩ := hψ g'
  obtain ⟨j, hj, _⟩ := happrox (ε / 2) (half_pos hε)
  refine ⟨j, fun x => ?_⟩
  have herr : |g x - g' x| ≤ ε / 2 := by
    change |g x - χ i x * g x| ≤ ε / 2
    by_cases hx : x ∈ K i
    · simpa [h1 i hx] using (half_pos hε).le
    · have hsmall : |g x| < ε / 2 := by
        simpa [Metric.mem_ball, Real.dist_eq] using hg (show x ∉ A from fun h => hx (hi h))
      rw [← one_sub_mul, abs_mul, abs_of_nonneg (sub_nonneg.2 (hI i x).2)]
      exact (mul_le_mul_of_nonneg_right (sub_le_self 1 (hI i x).1) (abs_nonneg _)).trans
        (by simpa using hsmall.le)
  calc
    |g x - ψ j x| = |(g x - g' x) + (g' x - ψ j x)| := by ring_nf
    _ ≤ |g x - g' x| + |g' x - ψ j x| := abs_add_le _ _
    _ ≤ ε := by linarith [hj x]

end TestFunctions

/-- Bounded Borel tests on the domain of the slices. -/
def BorelTest (X : Type*) [MeasurableSpace X] :=
  {φ : X → ℝ // Measurable φ ∧ ∃ C : ℝ, ∀ x, |φ x| ≤ C}

/-- The test used to recover the total strip mass. -/
def massTest (X : Type*) [MeasurableSpace X] : BorelTest X :=
  ⟨1, measurable_const, ⟨1, by simp⟩⟩

/-- A compactly supported continuous test regarded as a bounded Borel function. -/
noncomputable def compactTest {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    (φ : C_c(X, ℝ)) : BorelTest X :=
  ⟨φ, φ.continuous.measurable,
    ⟨‖ofCompactSupport φ φ.continuous φ.hasCompactSupport‖,
      fun x => (ofCompactSupport φ φ.continuous
        φ.hasCompactSupport).norm_coe_le_norm x⟩⟩

/-- Lebesgue measure on the open spatial domain, expressed on its subtype. -/
noncomputable def domainVolume {n : ℕ} (Ω : TopologicalSpace.Opens (Fin n → ℝ)) : Measure Ω :=
  Measure.comap Subtype.val volume

private theorem ae_from_ambient {I : TopologicalSpace.Opens ℝ} {p : ℝ → Prop}
    (h : ∀ᵐ t : ℝ, p t) : ∀ᵐ (t : I) ∂heightVol I, p (t : ℝ) :=
  (ae_restrict_iff_subtype I.isOpen.measurableSet).1 (ae_restrict_of_ae h)

private theorem ae_on_bands {p : positiveHeights → Prop}
    (h : ∀ m > 0, ∀ᵐ t ∂(heightVol positiveHeights).restrict (band positiveHeights 0 m), p t) :
    ∀ᵐ t ∂heightVol positiveHeights, p t := by
  have hu : (⋃ n : ℕ, band positiveHeights 0 (n + 1)) = univ := by
    refine eq_univ_of_forall fun t => ?_
    obtain ⟨n, hn⟩ := exists_nat_gt (t : ℝ)
    exact mem_iUnion.2 ⟨n, t.property, by linarith⟩
  have hall := (ae_restrict_iUnion_iff (μ := heightVol positiveHeights)
    (fun n : ℕ => band positiveHeights 0 (n + 1)) p).2 (fun n => h (n + 1) (by positivity))
  rwa [hu, Measure.restrict_univ] at hall

private theorem density_order {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {v f g : X → ℝ} {θf θg : positiveHeights → ℝ}
    (hf : IsSlicingDensity μ v f θf) (hg : IsSlicingDensity μ v g θg)
    (hfi : ∀ m > 0, IntegrableOn f (v ⁻¹' Ioo 0 m) μ)
    (hgi : ∀ m > 0, IntegrableOn g (v ⁻¹' Ioo 0 m) μ) (hfg : f ≤ᵐ[μ] g) :
    θf ≤ᵐ[heightVol positiveHeights] θg := by
  apply ae_on_bands
  intro m hm
  let B := band positiveHeights 0 m
  refine ae_le_of_forall_setIntegral_le (hf.2.1 m hm) (hg.2.1 m hm)
    (fun E hE _ => ?_)
  have hB : MeasurableSet B := J2_measurableSet_band positiveHeights 0 m
  rw [Measure.restrict_restrict hE, hf.2.2 m hm _ (hE.inter hB) inter_subset_right,
    hg.2.2 m hm _ (hE.inter hB) inter_subset_right]
  have hsub : v ⁻¹' (Subtype.val '' (E ∩ B)) ⊆ v ⁻¹' Ioo 0 m := by
    intro x hx
    obtain ⟨t, ht, ht'⟩ := hx
    change v x ∈ Ioo (0 : ℝ) m
    rw [← ht']
    exact ht.2
  exact integral_mono_ae ((hfi m hm).mono_set hsub) ((hgi m hm).mono_set hsub)
    (ae_restrict_of_ae hfg)

private theorem cutoff_density {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {v ρ : X → ℝ} {ζ : ℕ → X → ℝ} {θ : ℕ → positiveHeights → ℝ}
    {Θ : positiveHeights → ℝ} (hρ : 0 ≤ᵐ[μ] ρ)
    (hζ₀ : ∀ i x, ζ i x ∈ Icc (0 : ℝ) 1) (hζm : ∀ x, Monotone fun i => ζ i x)
    (hζ₁ : ∀ x, Tendsto (fun i => ζ i x) atTop (𝓝 1))
    (hζmeas : ∀ i, Measurable (ζ i))
    (hρi : ∀ m > 0, IntegrableOn ρ (v ⁻¹' Ioo 0 m) μ)
    (hΘ : IsSlicingDensity μ v ρ Θ)
    (hd : ∀ i, IsSlicingDensity μ v (fun x => ζ i x * ρ x) (θ i))
    (hθ₀ : ∀ i t, 0 ≤ θ i t) :
    ∀ᵐ t ∂heightVol positiveHeights, Monotone (fun i => θ i t) ∧
      (∀ i, θ i t ≤ Θ t) ∧ (⨆ i, θ i t) = Θ t := by
  have hζnorm (i : ℕ) (x : X) : ‖ζ i x‖ ≤ 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg (hζ₀ i x).1]
    exact (hζ₀ i x).2
  have hi (i : ℕ) (m : ℝ) (hm : 0 < m) :
      IntegrableOn (fun x => ζ i x * ρ x) (v ⁻¹' Ioo 0 m) μ :=
    (hρi m hm).bdd_mul (hζmeas i).aestronglyMeasurable
      (Eventually.of_forall (hζnorm i))
  have hmono : ∀ᵐ t ∂heightVol positiveHeights, Monotone fun i => θ i t := by
    have hs (i : ℕ) : θ i ≤ᵐ[heightVol positiveHeights] θ (i + 1) := by
      apply density_order (hd i) (hd (i + 1)) (hi i) (hi (i + 1))
      filter_upwards [hρ] with x hx
      exact mul_le_mul_of_nonneg_right (hζm x i.le_succ) hx
    filter_upwards [ae_all_iff.2 hs] with t ht
    exact monotone_nat_of_le_succ ht
  have hle : ∀ᵐ t ∂heightVol positiveHeights, ∀ i, θ i t ≤ Θ t := by
    apply ae_all_iff.2
    intro i
    apply density_order (hd i) hΘ (hi i) hρi
    filter_upwards [hρ] with x hx
    simpa only [one_mul] using mul_le_mul_of_nonneg_right (hζ₀ i x).2 hx
  let L : positiveHeights → ℝ := fun t => ⨆ i, θ i t
  have hL : Measurable L := Measurable.iSup fun i => (hd i).1
  have hL₀ : ∀ᵐ t ∂heightVol positiveHeights, 0 ≤ L t := by
    filter_upwards [hle] with t ht
    exact (hθ₀ 0 t).trans (le_ciSup ⟨Θ t, by rintro _ ⟨i, rfl⟩; exact ht i⟩ 0)
  have hLle : L ≤ᵐ[heightVol positiveHeights] Θ := by
    filter_upwards [hle] with t ht
    exact ciSup_le ht
  have hlim : ∀ᵐ t ∂heightVol positiveHeights,
      Tendsto (fun i => θ i t) atTop (𝓝 (L t)) := by
    filter_upwards [hmono, hle] with t hmt hlt
    exact tendsto_atTop_ciSup hmt ⟨Θ t, by rintro _ ⟨i, rfl⟩; exact hlt i⟩
  have heq : L =ᵐ[heightVol positiveHeights] Θ := by
    apply ae_on_bands
    intro m hm
    let B := band positiveHeights 0 m
    let S := v ⁻¹' (Subtype.val '' B)
    have hS : S = v ⁻¹' Ioo 0 m := by
      change v ⁻¹' (Subtype.val '' band positiveHeights 0 m) = _
      rw [image_band le_rfl]
    have hρS : IntegrableOn ρ S μ := hS ▸ hρi m hm
    have hsource : Tendsto (fun i => ∫ x in S, ζ i x * ρ x ∂μ) atTop
        (𝓝 (∫ x in S, ρ x ∂μ)) := by
      refine tendsto_integral_of_dominated_convergence (fun x => ‖ρ x‖)
        (fun i => ((hζmeas i).aestronglyMeasurable.mul hρS.aestronglyMeasurable))
        hρS.norm (fun i => Eventually.of_forall fun x => ?_) (Eventually.of_forall fun x => ?_)
      · rw [norm_mul]
        exact mul_le_of_le_one_left (norm_nonneg _) (hζnorm i x)
      · simpa only [one_mul] using (hζ₁ x).mul tendsto_const_nhds
    have hdensity : Tendsto (fun i => ∫ t in B, θ i t ∂heightVol positiveHeights) atTop
        (𝓝 (∫ t in B, L t ∂heightVol positiveHeights)) := by
      refine tendsto_integral_of_dominated_convergence Θ
        (fun i => (hd i).1.aestronglyMeasurable) (hΘ.2.1 m hm) (fun i => ?_)
        (ae_restrict_of_ae hlim)
      filter_upwards [ae_restrict_of_ae hle] with t ht
      simpa only [Real.norm_eq_abs, abs_of_nonneg (hθ₀ i t)] using ht i
    have hdensity_eq (i : ℕ) := (hd i).2.2 m hm B (J2_measurableSet_band positiveHeights 0 m)
        Subset.rfl
    have hmass_eq := hΘ.2.2 m hm B (J2_measurableSet_band positiveHeights 0 m) Subset.rfl
    simp_rw [hdensity_eq] at hdensity
    have hLi : IntegrableOn L B (heightVol positiveHeights) := by
      refine (hΘ.2.1 m hm).mono' hL.aestronglyMeasurable ?_
      filter_upwards [ae_restrict_of_ae hL₀, ae_restrict_of_ae hLle] with t ht₀ ht
      simpa only [Real.norm_eq_abs, abs_of_nonneg ht₀] using ht
    exact (integral_eq_iff_of_ae_le hLi (hΘ.2.1 m hm) (ae_restrict_of_ae hLle)).1
      ((tendsto_nhds_unique hdensity hsource).trans hmass_eq.symm)
  filter_upwards [hmono, hle, heq] with t hmt hlt het
  exact ⟨hmt, hlt, het⟩

/-- Differentiation for a single test at a Lebesgue point of its density. -/
def SlicingLimit {X : Type*} [MeasurableSpace X] (μ : Measure X) (v f : X → ℝ)
    (θ : positiveHeights → ℝ) (k : positiveHeights) : Prop :=
  HeightLebesguePoint (extendHeight θ) k ∧
  Tendsto (stripAverage μ v f k) (𝓝[>] 0) (𝓝 (θ k))

/-- `lem:slicing#height-density`. For a nonnegative weight, all bounded
Borel tests have compatible height densities. The mass, dense tests and cutoffs differentiate
off a single Lebesgue-null set, where the cutoff densities increase to the mass density. -/
theorem height_density {n : ℕ} (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (u : (Fin n → ℝ) → ℝ) (G : (Fin n → ℝ) → (Fin n → ℝ))
    (hu : MemSobolev Ω 1 le_rfl u G) (σ : ℝ) (hσ : σ = -1 ∨ σ = 1)
    (ρ : Ω → ℝ) (hρ : AEMeasurable ρ (domainVolume Ω))
    (hρi : ∀ a > 0, IntegrableOn ρ {x : Ω | |u x| < a} (domainVolume Ω))
    (hρzero : ∀ᵐ (x : Ω) ∂domainVolume Ω, G x = 0 → ρ x = 0)
    (hρpos : 0 ≤ᵐ[domainVolume Ω] ρ) :
    let μ := domainVolume Ω
    let v : Ω → ℝ := fun x => σ * u x
    let f : BorelTest Ω → Ω → ℝ := fun φ x => φ.val x * ρ x
    ∃ θ : BorelTest Ω → positiveHeights → ℝ,
      (∀ φ, IsSlicingDensity μ v (f φ) (θ φ) ∧
        ∀ k : positiveHeights, HeightLebesguePoint (extendHeight (θ φ)) k →
          Tendsto (stripAverage μ v (f φ) k) (𝓝[>] 0) (𝓝 (θ φ k))) ∧
      let Θ := θ (massTest Ω)
      (∀ k, 0 ≤ Θ k) ∧
      (∀ a b : ℝ, 0 < a → a < b →
        (∫ t in a..b, extendHeight Θ t) = ∫ x in v ⁻¹' Ioo a b, |ρ x| ∂μ) ∧
      ∃ (ψ : ℕ × ℕ → C_c(Ω, ℝ)) (ζ : ℕ → C_c(Ω, ℝ)),
        UniformlyDenseTests ψ ∧ CompactCutoffs ζ ∧
        ∃ Z : Set positiveHeights, MeasurableSet Z ∧ heightVol positiveHeights Z = 0 ∧
          ∀ k ∉ Z,
            SlicingLimit μ v ρ Θ k ∧
            (∀ i, SlicingLimit μ v (f (compactTest (ψ i))) (θ (compactTest (ψ i))) k) ∧
            (∀ i, SlicingLimit μ v (f (compactTest (ζ i))) (θ (compactTest (ζ i))) k) ∧
            Monotone (fun i => θ (compactTest (ζ i)) k) ∧
            Tendsto (fun i => θ (compactTest (ζ i)) k) atTop (𝓝 (Θ k)) := by
  classical
  intro μ v f
  have he := MeasurableEmbedding.subtypeVal Ω.isOpen.measurableSet
  have heμ : Measure.map (Subtype.val : Ω → (Fin n → ℝ)) μ =
      volume.restrict (Ω : Set (Fin n → ℝ)) := map_comap_subtypeVal Ω.isOpen.measurableSet _
  have hu' : AEMeasurable (fun x : Ω => u x) μ :=
    he.aemeasurable_map_iff.1 (heμ.symm ▸ hu.1.aestronglyMeasurable.aemeasurable)
  have hv : AEMeasurable v μ := measurable_const.aemeasurable.mul hu'
  have hσabs : |σ| = 1 := hσ.elim (fun h => by simp [h]) (fun h => by simp [h])
  have hσ0 : σ ≠ 0 := by
    intro h
    simp [h] at hσabs
  have hloc : MemSobolevLoc Ω 1 le_rfl u G :=
    ⟨fun V _ hV => hu.1.mono_measure (Measure.restrict_mono
        (subset_closure.trans hV) le_rfl),
      fun V _ hV => hu.2.1.mono_measure (Measure.restrict_mono
        (subset_closure.trans hV) le_rfl), hu.2.2⟩
  have hz (E : Set ℝ) (hE : volume E = 0) : ∀ᵐ x ∂μ, v x ∈ E → ρ x = 0 := by
    have hn : volume ((σ * ·) ⁻¹' E) = 0 := by
      rw [Real.volume_preimage_mul_left hσ0, hE, mul_zero]
    have hgrad := grad_zero_on_null_preimage le_rfl hloc hn
    have hgrad' := (he.ae_map_iff.1 (heμ.symm ▸ hgrad))
    filter_upwards [hgrad', hρzero] with x hx hρx hxE
    exact hρx (hx hxE)
  have hρfin (m : ℝ) (hm : 0 < m) : IntegrableOn ρ (v ⁻¹' Ioo 0 m) μ := by
    refine (hρi m hm).mono_set fun x hx => ?_
    have h := abs_mul σ (u x)
    rw [hσabs, one_mul] at h
    change |u x| < m
    rw [← h, abs_of_pos hx.1]
    exact hx.2
  have hdens (φ : BorelTest Ω) :
      ∃ θ, IsSlicingDensity μ v (f φ) θ ∧ (0 ≤ᵐ[μ] f φ → ∀ t, 0 ≤ θ t) := by
    refine signed_density hv (φ.property.1.aemeasurable.mul hρ) (fun E hE => ?_) (fun m hm => ?_)
    · filter_upwards [hz E hE] with x hx hxE
      change φ.val x * ρ x = 0
      rw [hx hxE, mul_zero]
    · obtain ⟨C, hC⟩ := φ.property.2
      exact (hρfin m hm).bdd_mul φ.property.1.aestronglyMeasurable
        (Eventually.of_forall fun x => hC x)
  choose θ hd hnon using hdens
  refine ⟨θ, fun φ => ⟨hd φ, density_right (hd φ)⟩, ?_⟩
  let Θ := θ (massTest Ω)
  have hΘ : IsSlicingDensity μ v ρ Θ := by simpa [Θ, f, massTest] using hd (massTest Ω)
  have hΘ₀ : ∀ k, 0 ≤ Θ k := hnon _ (by simpa [f, massTest] using hρpos)
  refine ⟨hΘ₀, ?_, ?_⟩
  · intro a b ha hab
    rw [hΘ.interval_mass ha hab]
    apply integral_congr_ae
    filter_upwards [ae_restrict_of_ae hρpos] with x hx
    exact (abs_of_nonneg hx).symm
  obtain ⟨ψ, ζ, hψ, hζ⟩ := exists_tests_and_cutoffs (X := Ω)
  let θζ (i : ℕ) := θ (compactTest (ζ i))
  have hlp (φ : BorelTest Ω) :
      ∀ᵐ (k : positiveHeights) ∂heightVol positiveHeights,
        HeightLebesguePoint (extendHeight (θ φ)) k :=
    ae_from_ambient (ae_heightLebesguePoint (locallyIntegrable_extend (hd φ).2.1))
  have hζ₀ (i : ℕ) : ∀ k, 0 ≤ θζ i k := by
    apply hnon (compactTest (ζ i))
    filter_upwards [hρpos] with x hx
    exact mul_nonneg (hζ.1 i x).1 hx
  have hcut := cutoff_density hρpos hζ.1 hζ.2.1 hζ.2.2
    (fun i => (ζ i).continuous.measurable) hρfin hΘ
    (fun i => hd (compactTest (ζ i))) hζ₀
  let good (k : positiveHeights) : Prop :=
    HeightLebesguePoint (extendHeight Θ) k ∧
    (∀ i, HeightLebesguePoint (extendHeight (θ (compactTest (ψ i)))) k) ∧
    (∀ i, HeightLebesguePoint (extendHeight (θζ i)) k) ∧
    Monotone (fun i => θζ i k) ∧ (∀ i, θζ i k ≤ Θ k) ∧ (⨆ i, θζ i k) = Θ k
  have hgood : ∀ᵐ k ∂heightVol positiveHeights, good k := by
    filter_upwards [hlp (massTest Ω), ae_all_iff.2 (fun i => hlp (compactTest (ψ i))),
      ae_all_iff.2 (fun i => hlp (compactTest (ζ i))), hcut] with k hk hkp hkz hkc
    exact ⟨hk, hkp, hkz, hkc⟩
  obtain ⟨Z, hsub, hZm, hZ₀⟩ := exists_measurable_superset_of_null (ae_iff.1 hgood)
  refine ⟨ψ, ζ, hψ, hζ, Z, hZm, hZ₀, fun k hk => ?_⟩
  have ht : good k := by
    by_contra hn
    exact hk (hsub hn)
  obtain ⟨hm, hb, hs⟩ := ht.2.2.2
  have hc := tendsto_atTop_ciSup hm ⟨Θ k, by rintro _ ⟨i, rfl⟩; exact hb i⟩
  rw [hs] at hc
  exact ⟨⟨ht.1, density_right hΘ k ht.1⟩,
    fun i => ⟨ht.2.1 i, density_right (hd _) k (ht.2.1 i)⟩,
    fun i => ⟨ht.2.2.1 i, density_right (hd _) k (ht.2.2.1 i)⟩,
    hm, hc⟩

end PLaplace.Paper.lemSlicing

end
