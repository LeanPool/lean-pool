/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianChamberSpacedDoobWindowTV
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianChamberSpacedDoobNearZero
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianChamberSpacedLongSurvivalTV
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianChamberEntranceZeroPath
public import Mathlib.MeasureTheory.Measure.Portmanteau
public import Mathlib.MeasureTheory.Measure.DiracProba
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.VectorMeasure.Integral

/-! # Compact spaced conditioned paths -/

@[expose] public section

open MeasureTheory Filter
open scoped NNReal ENNReal Topology
namespace PathLaws
/-- Clamp a compact path at the smaller of the cut and terminal times. -/
def brownianChamberPathFreezeAt {n : ℕ} (s r : ℝ≥0)
    (X : Fin n → C(Set.Icc (0 : ℝ) s, ℝ)) : Fin n → C(Set.Icc (0 : ℝ) s, ℝ) :=
  fun i => (X i).comp ⟨fun t => ⟨max t.val (↑(min r s) : ℝ),
    t.property.1.trans (le_max_left _ _), max_le t.property.2 (by exact_mod_cast min_le_right r s)⟩,
    (continuous_subtypeVal.max continuous_const).subtype_mk _⟩

private theorem measurable_freezeAt {n : ℕ} (s r : ℝ≥0) :
    Measurable (brownianChamberPathFreezeAt (n := n) s r) := by
  -- Evaluate at the deterministic clamped time.
  apply Measurable.of_eval
  intro i
  apply ContinuousMap.measurable_iff_eval.mpr
  intro t
  change Measurable (fun X : Fin n → C(Set.Icc (0 : ℝ) s, ℝ) => X i
    ⟨max t.val (↑(min r s) : ℝ), t.property.1.trans (le_max_left _ _),
      max_le t.property.2 (by exact_mod_cast min_le_right r s)⟩)
  exact (ContinuousMap.measurable_eval _).comp (measurable_pi_apply i)

/-- Freeze the beginning of a compact path at the cut time, as in the
positive-window approximation of DOV `SS:brownian`. -/
def brownianChamberPathFreeze {n : ℕ} (a q : ℝ≥0)
    (X : Fin n → C(Set.Icc (0 : ℝ) (↑(a + q) : ℝ), ℝ)) : Fin n → C(Set.Icc (0 : ℝ) (↑(a + q) : ℝ),
      ℝ) :=
  brownianChamberPathFreezeAt (a + q) a X
/-- The frozen path is measurable by `ContinuousMap.measurable_iff_eval`. -/
theorem measurable_brownianChamberPathFreeze {n : ℕ} (a q : ℝ≥0) :
    Measurable (brownianChamberPathFreeze (n := n) a q) := by
  -- The in-range clamp is the general measurable clamp.
  exact measurable_freezeAt (a + q) a
/-- Extend a relative-clock suffix by holding its initial value fixed, as in
`brownianChamberPathSuffix` and DOV `SS:brownian`. -/
def brownianChamberPathExtendSuffix {n : ℕ} (a q : ℝ≥0)
    (X : Fin n → C(Set.Icc (0 : ℝ) q, ℝ)) :
    Fin n → C(Set.Icc (0 : ℝ) (↑(a + q) : ℝ), ℝ) :=
  fun i => (X i).comp ⟨fun t => ⟨max t.val (a : ℝ) - a,
    sub_nonneg.mpr (le_max_right _ _), by
      have h : max t.val (a : ℝ) ≤ (a : ℝ) + q :=
        max_le (by simpa only [NNReal.coe_add] using t.property.2)
            (by exact le_add_of_nonneg_right q.val_nonneg)
      linarith⟩,
    ((continuous_subtypeVal.max continuous_const).sub continuous_const).subtype_mk _⟩
/-- The frozen compact path is determined by its relative-clock suffix, by
`brownianChamberPathSuffix` (DOV `SS:brownian`). -/
theorem brownianChamberPathExtendSuffix_suffix {n : ℕ} (a q : ℝ≥0)
    (X : Fin n → C(Set.Icc (0 : ℝ) (↑(a + q) : ℝ), ℝ)) :
    brownianChamberPathExtendSuffix a q (brownianChamberPathSuffix a q X) =
      brownianChamberPathFreeze a q X := by
  -- Relative-clock conversion sends the clamped time back to itself.
  ext i t
  simp only [brownianChamberPathExtendSuffix, brownianChamberPathSuffix,
    brownianChamberPathFreeze, brownianChamberPathFreezeAt, ContinuousMap.comp_apply, min_eq_left
      (le_self_add : a ≤ a + q)]
  congr 1
  apply Subtype.ext
  change (a : ℝ) + (max t.val (a : ℝ) - a) = max t.val (a : ℝ)
  ring
/-- Suffix extension is measurable by `ContinuousMap.measurable_iff_eval`. -/
theorem measurable_brownianChamberPathExtendSuffix {n : ℕ} (a q : ℝ≥0) :
    Measurable (brownianChamberPathExtendSuffix (n := n) a q) := by
  -- Each extended evaluation is a deterministic suffix evaluation.
  apply Measurable.of_eval
  intro i
  apply ContinuousMap.measurable_iff_eval.mpr
  intro t
  change Measurable (fun X : Fin n → C(Set.Icc (0 : ℝ) q, ℝ) =>
    X i ⟨max t.val (a : ℝ) - a, sub_nonneg.mpr (le_max_right _ _), by
      have h : max t.val (a : ℝ) ≤ (a : ℝ) + q :=
        max_le (by simpa only [NNReal.coe_add] using t.property.2)
            (by exact le_add_of_nonneg_right q.val_nonneg)
      linarith⟩)
  exact (ContinuousMap.measurable_eval _).comp (measurable_pi_apply i)
/-- Freezing a compact path changes it by at most twice the supremum norm
of its prefix, by `brownianChamberPathRestrict` (DOV `SS:brownian`). -/
theorem brownianChamberPathFreeze_dist_le {n : ℕ} (a q : ℝ≥0)
    (X : Fin n → C(Set.Icc (0 : ℝ) (↑(a + q) : ℝ), ℝ)) :
    dist X (brownianChamberPathFreeze a q X) ≤
      2 * ‖brownianChamberPathRestrict a q X‖ := by
  -- After the cut the paths agree, and before it both values lie in the prefix.
  rw [dist_eq_norm]
  apply (pi_norm_le_iff_of_nonneg (by positivity)).2
  intro i
  apply (ContinuousMap.norm_le _ (by positivity)).2
  intro t
  by_cases ht : (t : ℝ) ≤ a
  · let u : Set.Icc (0 : ℝ) a := ⟨t, t.property.1, ht⟩
    let v : Set.Icc (0 : ℝ) a := ⟨a, a.val_nonneg, le_rfl⟩
    let Y := brownianChamberPathRestrict a q X
    have hu : ‖X i t‖ ≤ ‖Y‖ :=
      (ContinuousMap.norm_coe_le_norm (Y i) u).trans (norm_le_pi_norm Y i)
    have hv : ‖Y i v‖ ≤ ‖Y‖ :=
      (ContinuousMap.norm_coe_le_norm (Y i) v).trans (norm_le_pi_norm Y i)
    have he : brownianChamberPathFreeze a q X i t = Y i v := by
      simp only [brownianChamberPathFreeze, brownianChamberPathFreezeAt, Y,
        brownianChamberPathRestrict, min_eq_left (le_self_add : a ≤ a + q),
        ContinuousMap.comp_apply]
      congr 1
      apply Subtype.ext
      change max (t : ℝ) (a : ℝ) = a
      exact max_eq_right ht
    change ‖X i t - brownianChamberPathFreeze a q X i t‖ ≤ _
    rw [he]
    calc
      ‖X i t - Y i v‖ ≤ ‖X i t‖ + ‖Y i v‖ := norm_sub_le _ _
      _ ≤ 2 * ‖Y‖ := by linarith
  · have ht' : (a : ℝ) ≤ t := le_of_not_ge ht
    have he : brownianChamberPathFreeze a q X i t = X i t := by
      simp only [brownianChamberPathFreeze, brownianChamberPathFreezeAt, ContinuousMap.comp_apply,
        min_eq_left (le_self_add : a ≤ a + q)]
      congr 1
      apply Subtype.ext
      change max (t : ℝ) (a : ℝ) = t
      exact max_eq_left ht'
    change ‖X i t - brownianChamberPathFreeze a q X i t‖ ≤ _
    rw [he, sub_self, norm_zero]
    positivity
/-- A bounded measurable frozen-path test converges to the corresponding
entrance-window test, by `tendsto_brownianChamberDoobPathLaw_spaced_window_uniform`
and `brownianChamberPathExtendSuffix_suffix` (DOV `SS:brownian`). -/
theorem tendsto_brownianChamberDoobPathLaw_spaced_freeze {n : ℕ}
    (a q : ℝ≥0) (ha : 0 < a)
    (f : (Fin n → C(Set.Icc (0 : ℝ) (↑(a + q) : ℝ), ℝ)) → ℝ)
    (hf : Measurable f) (hbound : ∀ X, ‖f X‖ ≤ 1) :
    (∀ ε : {ε : ℝ // 0 < ε}, Integrable (fun X => f (brownianChamberPathFreeze a q X))
      (brownianChamberDoobPathLaw (a + q)
        ⟨fun i : Fin n => ε.val * (i : ℝ), strictMono_spaced_start ε.property⟩)) ∧
    Integrable (fun Y => f (brownianChamberPathExtendSuffix a q Y))
      (brownianChamberEntranceWindow n a q) ∧
    Filter.Tendsto (fun ε : {ε : ℝ // 0 < ε} =>
      (∫ X, f (brownianChamberPathFreeze a q X) ∂(brownianChamberDoobPathLaw (a + q)
        ⟨fun i : Fin n => ε.val * (i : ℝ), strictMono_spaced_start ε.property⟩)) -
      (∫ Y, f (brownianChamberPathExtendSuffix a q Y) ∂brownianChamberEntranceWindow n a q))
      (Filter.comap Subtype.val (nhdsWithin 0 (Set.Ioi 0))) (nhds 0) := by
  -- Apply the fixed positive-window result to the test pulled back by extension.
  let g := fun Y => f (brownianChamberPathExtendSuffix a q Y)
  have hg : Measurable g := hf.comp (measurable_brownianChamberPathExtendSuffix a q)
  refine ⟨?_, ?_, ?_⟩
  · intro ε
    let x : BrownianChamber n := ⟨fun i => ε.val * (i : ℝ), strictMono_spaced_start ε.property⟩
    let : IsProbabilityMeasure (brownianChamberDoobPathLaw (a + q) x) :=
      ⟨brownianChamberDoobPathLaw_mass (a + q) x⟩
    exact Integrable.of_bound (hf.comp (measurable_brownianChamberPathFreeze a
      q)).aestronglyMeasurable
      1 (Filter.Eventually.of_forall fun X => hbound _)
  · let : IsProbabilityMeasure (brownianChamberEntranceWindow n a q) :=
      brownianChamberEntranceWindow_isProbabilityMeasure n a q ha
    exact Integrable.of_bound hg.aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun Y => hbound _)
  · have h := (tendsto_brownianChamberDoobPathLaw_spaced_window_uniform a q ha
      (fun _ => g) (fun _ => hg) (fun _ Y => hbound _)).2.2
    -- The suffix pushforward gives precisely the frozen compact path test.
    convert h using 1
    ext ε
    rw [integral_map (measurable_brownianChamberPathSuffix a q).aemeasurable
      hg.aestronglyMeasurable]
    congr 1
    apply integral_congr_ae
    filter_upwards with X
    exact congrArg f (brownianChamberPathExtendSuffix_suffix a q X).symm
/-- The mean compact distance to the frozen path is at most twice the
near-zero prefix moment, by `brownianChamberPathFreeze_dist_le` and
`brownianChamberDoobPathLaw_restrict` (DOV `SS:brownian`). -/
theorem brownianChamberDoobPathLaw_freeze_lintegral_le {n : ℕ} (a q : ℝ≥0)
    (x : BrownianChamber n) :
    (∫⁻ X, ENNReal.ofReal (dist X (brownianChamberPathFreeze a q X))
      ∂brownianChamberDoobPathLaw (a + q) x) ≤
      2 * ∫⁻ X, ENNReal.ofReal ‖X‖ ∂brownianChamberDoobPathLaw a x := by
  -- The deterministic estimate reduces the error to the prefix supremum.
  calc
    _ ≤ ∫⁻ X, (2 : ℝ≥0∞) * ENNReal.ofReal ‖brownianChamberPathRestrict a q X‖
        ∂brownianChamberDoobPathLaw (a + q) x := by
      apply lintegral_mono
      intro X
      have h := ENNReal.ofReal_le_ofReal (brownianChamberPathFreeze_dist_le a q X)
      simpa only [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat] using h
    _ = 2 * ∫⁻ X, ENNReal.ofReal ‖X‖ ∂brownianChamberDoobPathLaw a x := by
      rw [lintegral_const_mul', ← brownianChamberDoobPathLaw_restrict a q x,
        lintegral_map measurable_norm.ennreal_ofReal (measurable_brownianChamberPathRestrict a q)]
      norm_num
/-- For spaced starts, the mean distance to the frozen path is uniformly
bounded by a rank-dependent multiple of the square root of the cut time, by
`brownianChamberDoobPathLaw_freeze_lintegral_le` and
`brownianChamberDoobPathLaw_spaced_near_zero_moment_le`. -/
theorem brownianChamberDoobPathLaw_spaced_freeze_lintegral_le {n : ℕ} :
    ∃ C : ℝ≥0, ∀ (a q ε : ℝ≥0), 0 < a → ∀ hε : 0 < ε,
      ε ≤ NNReal.sqrt a →
      (∫⁻ X, ENNReal.ofReal (dist X (brownianChamberPathFreeze a q X))
        ∂brownianChamberDoobPathLaw (a + q)
          ⟨fun i : Fin n => (ε : ℝ) * (i : ℝ),
            strictMono_spaced_start (by exact_mod_cast hε)⟩) ≤
        ENNReal.ofReal ((2 * (C : ℝ)) * Real.sqrt (a : ℝ)) := by
  -- The accepted small-time moment uses one constant for every cut and spacing.
  obtain ⟨C, hC⟩ := brownianChamberDoobPathLaw_spaced_near_zero_moment_le (n := n)
  refine ⟨C, ?_⟩
  intro a q ε ha hε hεa
  -- Prefix consistency transfers that estimate to the full compact law.
  have h := brownianChamberDoobPathLaw_freeze_lintegral_le a q
    (⟨fun i : Fin n => (ε : ℝ) * (i : ℝ),
      strictMono_spaced_start (by exact_mod_cast hε)⟩ : BrownianChamber n)
  calc
    _ ≤ 2 * (∫⁻ X, ENNReal.ofReal ‖X‖ ∂brownianChamberDoobPathLaw a
        ⟨fun i : Fin n => (ε : ℝ) * (i : ℝ),
          strictMono_spaced_start (by exact_mod_cast hε)⟩) := h
    _ ≤ 2 * ENNReal.ofReal ((C : ℝ) * Real.sqrt (a : ℝ)) :=
      by gcongr; exact hC a ε ha hε hεa
    _ = _ := by
      rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
      congr 1
      ring
/-- The suffix of a compact restriction of global paths is the positive-time
relative-clock restriction, by `brownianChamberGlobalRestrict` and
`brownianChamberEntranceGlobalRestrict`. -/
theorem brownianChamberGlobalRestrict_suffix {n : ℕ} (a q : ℝ≥0) (ha : 0 < a)
    (X : Fin n → C(ℝ≥0, ℝ)) :
    brownianChamberPathSuffix a q (brownianChamberGlobalRestrict (a + q) X) =
      brownianChamberEntranceGlobalRestrict a q ha
        (brownianChamberEntrancePositiveRestrict X) := by
  -- Both sides evaluate the same row at absolute time a + t.
  ext i t
  rfl
/-- The relative-clock suffix of a compact restriction of any measure equals
its positive-time restriction, by `brownianChamberGlobalRestrict_suffix`. -/
theorem brownianChamberGlobalRestrict_suffix_map {n : ℕ} (a q : ℝ≥0) (ha : 0 < a)
    (μ : Measure (Fin n → C(ℝ≥0, ℝ))) :
    (μ.map (brownianChamberGlobalRestrict (a + q))).map (brownianChamberPathSuffix a q) =
      μ.map (brownianChamberEntranceGlobalRestrict a q ha ∘
        brownianChamberEntrancePositiveRestrict) := by
  -- Combine the two measurable restrictions and identify them pointwise.
  rw [Measure.map_map (measurable_brownianChamberPathSuffix a q)
    (measurable_brownianChamberGlobalRestrict (a + q))]
  exact congrArg μ.map (funext (brownianChamberGlobalRestrict_suffix a q ha))
/-- Freezing the compact restriction of a global law equals extending its
positive-time window, by `brownianChamberGlobalRestrict_suffix_map` and
`brownianChamberPathExtendSuffix_suffix`. -/
theorem brownianChamberGlobalRestrict_freeze_map {n : ℕ} (a q : ℝ≥0) (ha : 0 < a)
    (μ : Measure (Fin n → C(ℝ≥0, ℝ))) :
    (μ.map (brownianChamberGlobalRestrict (a + q))).map (brownianChamberPathFreeze a q) =
      (μ.map (brownianChamberEntranceGlobalRestrict a q ha ∘
        brownianChamberEntrancePositiveRestrict)).map (brownianChamberPathExtendSuffix a q) := by
  -- Replace the entrance window by the suffix of the compact restriction.
  rw [← brownianChamberGlobalRestrict_suffix_map a q ha μ,
    Measure.map_map (measurable_brownianChamberPathExtendSuffix a q)
      (measurable_brownianChamberPathSuffix a q)]
  congr 1
  funext X
  exact (brownianChamberPathExtendSuffix_suffix a q X).symm
/-- For the spaced laws the distance to the frozen path is integrable and has
its uniform small-time mean bound, by
`brownianChamberDoobPathLaw_spaced_freeze_lintegral_le`. -/
theorem brownianChamberDoobPathLaw_spaced_freeze_integrable {n : ℕ} :
    ∃ C : ℝ≥0, ∀ (a q ε : ℝ≥0), 0 < a → ∀ hε : 0 < ε,
      ε ≤ NNReal.sqrt a →
      let μ := brownianChamberDoobPathLaw (a + q)
        (⟨fun i : Fin n => (ε : ℝ) * (i : ℝ),
          strictMono_spaced_start (by exact_mod_cast hε)⟩ : BrownianChamber n)
      Integrable (fun X => dist X (brownianChamberPathFreeze a q X)) μ ∧
      (∫ X, dist X (brownianChamberPathFreeze a q X) ∂μ) ≤
        (2 * (C : ℝ)) * Real.sqrt (a : ℝ) := by
  obtain ⟨C, hC⟩ := brownianChamberDoobPathLaw_spaced_freeze_lintegral_le (n := n)
  refine ⟨C, ?_⟩
  intro a q ε ha hε hεa μ
  -- The finite nonnegative integral implies integrability of the distance.
  have hm : Measurable (fun X : Fin n → C(Set.Icc (0 : ℝ) (↑(a + q) : ℝ), ℝ) => dist X
    (brownianChamberPathFreeze a q X)) :=
    measurable_id.dist (measurable_brownianChamberPathFreeze a q)
  have hb := hC a q ε ha hε hεa
  have hi : Integrable (fun X => dist X (brownianChamberPathFreeze a q X)) μ := by
    apply (lintegral_ofReal_ne_top_iff_integrable hm.aestronglyMeasurable
      (Filter.Eventually.of_forall fun X => dist_nonneg)).1
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top hb
  refine ⟨hi, ?_⟩
  -- Convert the nonnegative integral bound back to real values.
  have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hb
  rw [← ofReal_integral_eq_lintegral_ofReal hi
    (Filter.Eventually.of_forall fun X => dist_nonneg)] at hreal
  simpa only [ENNReal.toReal_ofReal (integral_nonneg fun X => dist_nonneg),
    ENNReal.toReal_ofReal (by positivity : 0 ≤ (2 * (C : ℝ)) * Real.sqrt (a : ℝ))] using hreal
private theorem tendsto_freezeAt_global {n : ℕ} (s : ℝ≥0) (X : Fin n → C(ℝ≥0, ℝ))
    (hX : ∀ i, X i 0 = 0) :
    Tendsto (fun r => brownianChamberPathFreezeAt s r (brownianChamberGlobalRestrict s X))
      (𝓝 (0 : ℝ≥0)) (𝓝 (brownianChamberGlobalRestrict s X)) := by
  -- Continuity at zero bounds all values at times below a small cut simultaneously.
  apply Metric.tendsto_nhds.2
  intro η hη
  have hrow (i : Fin n) : ∀ᶠ r : ℝ≥0 in 𝓝 0, ∀ u ≤ r, ‖X i u‖ < η / 3 := by
    have hi := Metric.tendsto_nhds.1 ((X i).continuous.continuousAt (x := (0 : ℝ≥0))) (η / 3) (by
      positivity)
    rw [Metric.eventually_nhds_iff] at hi ⊢
    obtain ⟨b, hb, hball⟩ := hi
    refine ⟨b, hb, ?_⟩
    intro r hr u hu
    have h := hball (show dist u 0 < b from by
      change dist (u : ℝ) 0 < b
      change dist (r : ℝ) 0 < b at hr
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (show (0 : ℝ) ≤ r from r.val_nonneg)] at hr
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (show (0 : ℝ) ≤ u from u.val_nonneg)]
      exact (show (u : ℝ) ≤ r from hu).trans_lt hr)
    rwa [hX i, dist_zero_right] at h
  filter_upwards [eventually_all.2 hrow] with r hr
  -- Before the cut both values are small, and after it the paths agree.
  apply lt_of_le_of_lt _ (show 2 * (η / 3) < η by linarith)
  rw [dist_eq_norm]
  apply (pi_norm_le_iff_of_nonneg (by positivity)).2
  intro i
  apply (ContinuousMap.norm_le _ (by positivity)).2
  intro t
  let u : ℝ≥0 := ⟨t.val, t.property.1⟩
  let v := min r s
  change ‖X i (max u v) - X i u‖ ≤ _
  by_cases ht : u ≤ v
  · rw [max_eq_right ht]
    exact (norm_sub_le _ _).trans (by
      have hv := hr i v (min_le_left _ _)
      have hu := hr i u (ht.trans (min_le_left _ _))
      linarith)
  · rw [max_eq_left (le_of_not_ge ht), sub_self, norm_zero]
    positivity
private theorem tendsto_frozen_entrance_integral {n : ℕ} (s : ℝ≥0)
    (P : ProbabilityMeasure (Fin n → C(ℝ≥0, ℝ)))
    (hP : ∀ᵐ X ∂(P : Measure (Fin n → C(ℝ≥0, ℝ))), ∀ i, X i 0 = 0)
    (f : (Fin n → C(Set.Icc (0 : ℝ) s, ℝ)) → ℝ)
    (hf : Continuous f) (hb : ∀ X, ‖f X‖ ≤ 1) :
    let g := fun X => f (brownianChamberGlobalRestrict s X)
    let F := fun r X => f (brownianChamberPathFreezeAt s r (brownianChamberGlobalRestrict s X))
    (∀ r, Integrable (F r) P.toMeasure) ∧ Integrable g P.toMeasure ∧
    Tendsto (fun r => ∫ X, F r X ∂P.toMeasure) (𝓝 (0 : ℝ≥0)) (𝓝 (∫ X, g X ∂P.toMeasure)) := by
  intro g F
  -- Bounded convergence uses the global paths directly and needs no moment.
  have hm := measurable_brownianChamberGlobalRestrict (n := n) s
  have hi (r) : Integrable (F r) P.toMeasure := Integrable.of_bound
    (hf.measurable.comp ((measurable_freezeAt s r).comp hm)).aestronglyMeasurable
    1 (Eventually.of_forall fun _ => hb _)
  refine ⟨hi, Integrable.of_bound (hf.measurable.comp hm).aestronglyMeasurable 1
    (Eventually.of_forall fun _ => hb _), ?_⟩
  apply tendsto_integral_filter_of_dominated_convergence (fun _ => 1)
  · exact Eventually.of_forall fun r => (hi r).aestronglyMeasurable
  · exact Eventually.of_forall fun _ => Eventually.of_forall fun _ => hb _
  · exact integrable_const 1
  · filter_upwards [hP] with X hX
    exact hf.continuousAt.tendsto.comp (tendsto_freezeAt_global s X hX)
/-- Bounded Lipschitz tests of the spaced Doob laws converge to the zero entrance.
The freeze approximation uses `brownianChamberPathFreeze_dist_le` and
`brownianChamberDoobPathLaw_spaced_near_zero_moment_le`; its positive-window
limiting test input is
`tendsto_brownianChamberDoobPathLaw_spaced_window_uniform`. -/
theorem tendsto_spaced_doob_test {n : ℕ} (s : ℝ≥0) (hs : 0 < s)
    (P : ProbabilityMeasure (Fin n → C(ℝ≥0, ℝ)))
    (hP : ∀ᵐ X ∂(P : Measure (Fin n → C(ℝ≥0, ℝ))), ∀ i, X i 0 = 0)
    (hwindow : ∀ (a q : ℝ≥0) (ha : 0 < a), (P : Measure _).map
      (brownianChamberEntranceGlobalRestrict a q ha ∘ brownianChamberEntrancePositiveRestrict) =
        brownianChamberEntranceWindow n a q)
    (f : (Fin n → C(Set.Icc (0 : ℝ) s, ℝ)) → ℝ)
    (L : ℝ≥0) (hf : LipschitzWith L f) (hb : ∀ X, ‖f X‖ ≤ 1) :
    let μ := fun ε : {ε : ℝ // 0 < ε} => brownianChamberDoobPathLaw s
      ⟨fun i : Fin n => ε.val * (i : ℝ), strictMono_spaced_start ε.property⟩
    let g := fun X => f (brownianChamberGlobalRestrict s X)
    (∀ ε, Integrable f (μ ε)) ∧ Integrable g P.toMeasure ∧
    Tendsto (fun ε => ∫ X, f X ∂μ ε) (comap Subtype.val (𝓝[>] (0 : ℝ)))
      (𝓝 (∫ X, g X ∂P.toMeasure)) := by
  intro μ g
  have hEntrance := tendsto_frozen_entrance_integral s P hP f hf.continuous hb
  refine ⟨fun ε => ?_, hEntrance.2.1, ?_⟩
  · let : IsProbabilityMeasure (μ ε) := ⟨brownianChamberDoobPathLaw_mass _ _⟩
    exact Integrable.of_bound hf.continuous.aestronglyMeasurable 1 (Eventually.of_forall hb)
  dsimp only [μ, g]
  clear μ g
  obtain ⟨C, hC⟩ := brownianChamberDoobPathLaw_spaced_freeze_integrable (n := n)
  apply Metric.tendsto_nhds.2
  intro η hη
  -- Choose a positive cut with both freezing errors small.
  have hsmall := Metric.tendsto_nhds.1 hEntrance.2.2 (η / 3) (by positivity)
  have hmoment : ∀ᶠ a : ℝ≥0 in 𝓝 0, (L : ℝ) * (2 * C) * Real.sqrt (a : ℝ) < η / 3 := by
    apply ContinuousAt.eventually_lt (f := fun a : ℝ≥0 => (L : ℝ) * (2 * C) * Real.sqrt (a : ℝ))
      (g := fun _ => η / 3)
    · fun_prop
    · exact continuousAt_const
    · simpa only [NNReal.coe_zero, Real.sqrt_zero, mul_zero] using (show 0 < η / 3 by positivity)
  have hc := hsmall.and (hmoment.and (Iio_mem_nhds hs : ∀ᶠ a in 𝓝 0, a < s))
  rw [Metric.eventually_nhds_iff] at hc
  obtain ⟨b, hbpos, hbcut⟩ := hc
  let a : ℝ≥0 := ⟨b / 2, by positivity⟩
  have ha : 0 < a := div_pos hbpos (by norm_num)
  obtain ⟨hcut, hbound, has⟩ := hbcut (y := a) (by
    change dist (b / 2) (0 : ℝ) < b
    rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity : 0 < b / 2)]
    linarith)
  obtain ⟨q, rfl⟩ := exists_add_of_le has.le
  -- Replace the frozen entrance integral by the accepted positive window test.
  let g := fun Y => f (brownianChamberPathExtendSuffix a q Y)
  have he : (∫ Y, g Y ∂brownianChamberEntranceWindow n a q) =
      ∫ X, f (brownianChamberPathFreezeAt (a + q) a (brownianChamberGlobalRestrict (a + q) X)) ∂(P :
        Measure _) := by
    -- Transfer the test through the established frozen-law pushforward.
    change (∫ Y, f (brownianChamberPathExtendSuffix a q Y) ∂_) = _
    rw [← integral_map (measurable_brownianChamberPathExtendSuffix a q).aemeasurable
      hf.continuous.aestronglyMeasurable, ← hwindow a q ha,
      ← brownianChamberGlobalRestrict_freeze_map a q ha (P : Measure (Fin n → C(ℝ≥0, ℝ))),
      integral_map (measurable_brownianChamberPathFreeze a q).aemeasurable
        hf.continuous.aestronglyMeasurable]
    simpa only [Function.comp_apply, brownianChamberPathFreeze] using
      (integral_map (μ := (P : Measure (Fin n → C(ℝ≥0, ℝ))))
        (measurable_brownianChamberGlobalRestrict (a + q)).aemeasurable
        (hf.continuous.measurable.comp (measurable_brownianChamberPathFreeze a
          q)).aestronglyMeasurable)
  have hw := (tendsto_brownianChamberDoobPathLaw_spaced_freeze a q ha f hf.continuous.measurable
    hb).2.2
  rw [he] at hw
  have hwin := Metric.tendsto_nhds.1 hw (η / 3) (by positivity)
  have hspacing : ∀ᶠ ε : {ε : ℝ // 0 < ε} in comap Subtype.val (𝓝[>] (0 : ℝ)),
      (⟨ε.val, ε.property.le⟩ : ℝ≥0) ≤ NNReal.sqrt a := by
    have hv : Tendsto (Subtype.val : {ε : ℝ // 0 < ε} → ℝ)
        (comap Subtype.val (𝓝[>] (0 : ℝ))) (𝓝 0) :=
      tendsto_comap.mono_right nhdsWithin_le_nhds
    have hp : 0 < (NNReal.sqrt a : ℝ) := by exact_mod_cast NNReal.sqrt_pos.2 ha
    exact hv.eventually (Iic_mem_nhds hp)
  filter_upwards [hwin, hspacing] with ε hwin hε
  let μ := brownianChamberDoobPathLaw (a + q)
    (⟨fun i : Fin n => ε.val * (i : ℝ), strictMono_spaced_start ε.property⟩ : BrownianChamber n)
  let : IsProbabilityMeasure μ := ⟨brownianChamberDoobPathLaw_mass _ _⟩
  let F := fun X => f (brownianChamberPathFreeze a q X)
  have hi : Integrable f μ :=
    Integrable.of_bound hf.continuous.aestronglyMeasurable 1 (Eventually.of_forall hb)
  have hF : Integrable F μ := Integrable.of_bound
    (hf.continuous.measurable.comp (measurable_brownianChamberPathFreeze a q)).aestronglyMeasurable
    1 (Eventually.of_forall fun X => hb _)
  obtain ⟨hd, hdmean⟩ := hC a q ⟨ε.val, ε.property.le⟩ ha ε.property hε
  -- The compact metric Lipschitz bound and prefix consistency control the spaced error.
  have herr : dist (∫ X, f X ∂μ) (∫ X, F X ∂μ) < η / 3 := by
    rw [dist_eq_norm, ← integral_sub hi hF]
    calc
      _ ≤ ∫ X, ‖f X - F X‖ ∂μ := norm_integral_le_integral_norm _
      _ ≤ ∫ X, (L : ℝ) * dist X (brownianChamberPathFreeze a q X) ∂μ :=
        integral_mono ((hi.sub hF).norm) (hd.const_mul L)
          (fun X => by
            simpa only [dist_eq_norm, F] using hf.dist_le_mul X (brownianChamberPathFreeze a q X))
      _ ≤ (L : ℝ) * (2 * C) * Real.sqrt (a : ℝ) := by
        rw [integral_const_mul, mul_assoc]
        exact mul_le_mul_of_nonneg_left hdmean L.val_nonneg
      _ < η / 3 := hbound
  rw [dist_zero_right] at hwin
  have hmid : dist (∫ X, F X ∂μ) (∫ X, f (brownianChamberPathFreezeAt (a + q) a
      (brownianChamberGlobalRestrict (a + q) X)) ∂(P : Measure _)) < η / 3 := hwin
  -- Combine the two freezing errors and the fixed-window error.
  change dist (∫ X, f X ∂μ) _ < η
  exact (dist_triangle _ (∫ X, F X ∂μ) _).trans_lt (add_lt_add herr
    ((dist_triangle _ _ _).trans_lt (add_lt_add hmid hcut))) |>.trans_le (by linarith)
private theorem integral_sub_le_variation {Ω : Type*} [MeasurableSpace Ω]
    (P Q : ProbabilityMeasure Ω) (f : Ω → ℝ) (hf : StronglyMeasurable f)
    (hb : ∀ X, ‖f X‖ ≤ 1) :
    Integrable f P.toMeasure ∧ Integrable f Q.toMeasure ∧
    ‖(∫ X, f X ∂(P : Measure Ω)) - (∫ X, f X ∂(Q : Measure Ω))‖ ≤
      (((P : Measure Ω).toSignedMeasure - (Q : Measure Ω).toSignedMeasure).totalVariation
        Set.univ).toReal := by
  -- Integrate against the signed difference and bound by its variation.
  have hi (R : ProbabilityMeasure Ω) : (R : Measure Ω).toSignedMeasure.Integrable f := by
    rw [VectorMeasure.Integrable, Measure.variation_toSignedMeasure]
    exact Integrable.of_bound hf.aestronglyMeasurable 1 (Eventually.of_forall hb)
  refine ⟨by simpa only [VectorMeasure.Integrable, Measure.variation_toSignedMeasure] using hi P,
    by simpa only [VectorMeasure.Integrable, Measure.variation_toSignedMeasure] using hi Q, ?_⟩
  have : IsFiniteMeasure ((P : Measure Ω).toSignedMeasure - (Q : Measure
    Ω).toSignedMeasure).variation :=
    isFiniteMeasure_of_le ((P : Measure Ω) + (Q : Measure Ω)) (by
      simpa only [Measure.variation_toSignedMeasure] using VectorMeasure.variation_sub_le
        (μ := (P : Measure Ω).toSignedMeasure) (ν := (Q : Measure Ω).toSignedMeasure))
  rw [← VectorMeasure.integral_toSignedMeasure, ← VectorMeasure.integral_toSignedMeasure,
    ← VectorMeasure.integral_sub_vectorMeasure (hi P) (hi Q),
    SignedMeasure.totalVariation_eq_variation]
  simpa [measureReal_def] using (VectorMeasure.norm_integral_le_of_norm_le_const
    (μ := (P : Measure Ω).toSignedMeasure - (Q : Measure Ω).toSignedMeasure)
    (B := (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ).flip) (f := f) (Eventually.of_forall
      hb))
/-- The actual compact prefix of spaced Wiener rows conditioned on survival
through inverse spacing converges to the coalesced entrance restriction
(DOV SS:brownian), on the eventual positive-survival domain. -/
theorem tendsto_spaced_conditioned_prefix {n : ℕ} (s : ℝ≥0) :
    let E := {ε : {ε : ℝ // 0 < ε} //
      s < (⟨ε.val, ε.property.le⟩ : ℝ≥0)⁻¹ ∧
      0 < brownianChamberKernel n (⟨ε.val, ε.property.le⟩ : ℝ≥0)⁻¹
        (fun i : Fin n => ε.val * (i : ℝ)) Set.univ}
    let x := fun ε : E => (⟨fun i : Fin n => ε.val.val * (i : ℝ),
      strictMono_spaced_start ε.val.property⟩ : BrownianChamber n)
    let T : E → ℝ≥0 := fun ε => (⟨ε.val.val, ε.val.property.le⟩ : ℝ≥0)⁻¹
    let P : E → ProbabilityMeasure (Fin n → C(Set.Icc (0 : ℝ) s, ℝ)) := fun ε =>
      ⟨(brownianChamberKernel n (s + (T ε - s)) (x ε).val Set.univ)⁻¹ •
        (((brownianChamberPathsKernel n (s + (T ε - s)) (x ε).val).restrict
          (brownianChamberSurvival (s + (T ε - s)))).map
            (brownianChamberPathRestrict s (T ε - s))),
        ⟨(brownianChamber_conditioned_prefix_density s (T ε - s) (x ε).val (by
          have ht : s + (T ε - s) = T ε := by
            rw [add_comm]; exact tsub_add_cancel_of_le ε.property.1.le
          rw [ht]; exact ε.property.2)).1⟩⟩
    (∀ᶠ ε : {ε : ℝ // 0 < ε} in comap Subtype.val (𝓝[>] (0 : ℝ)),
      ε ∈ Set.range (Subtype.val : E → {ε : ℝ // 0 < ε})) ∧
    ∃ R : ProbabilityMeasure (Fin n → C(ℝ≥0, ℝ)),
      (∀ᵐ X ∂(R : Measure (Fin n → C(ℝ≥0, ℝ))), ∀ i, X i 0 = 0) ∧
      (∀ (a q : ℝ≥0) (ha : 0 < a), (R : Measure _).map
        (brownianChamberEntranceGlobalRestrict a q ha ∘ brownianChamberEntrancePositiveRestrict) =
          brownianChamberEntranceWindow n a q) ∧
      Tendsto P (comap Subtype.val (comap Subtype.val (𝓝[>] (0 : ℝ))))
        (𝓝 (R.map (brownianChamberGlobalRestrict s))) := by
  intro E x T P
  -- The guard is eventually valid and the limit uses the accepted zero entrance.
  refine ⟨?_, ?_⟩
  · filter_upwards [brownianChamber_spaced_horizon_eventually (n := n) s] with ε hε
    exact ⟨⟨ε, hε⟩, rfl⟩
  obtain ⟨R, ⟨hR, hw⟩, _⟩ := existsUnique_brownianChamberEntranceZeroPathLaw n
  refine ⟨R, hR, hw, ?_⟩
  by_cases hs : 0 < s
  swap
  · -- The singleton time interval sees only the initial values.
    have hz : s = 0 := le_antisymm (le_of_not_gt hs) (zero_le : 0 ≤ s)
    subst s
    let k := fun (r : ℝ) (i : Fin n) => ContinuousMap.const (Set.Icc (0 : ℝ) (0 : ℝ≥0)) (r * (i :
      ℝ))
    have hp (ε : E) : P ε = diracProba (k ε.val.val) := by
      have hm : 0 < brownianChamberKernel n (0 + (T ε - 0)) (x ε).val Set.univ := by
        simpa only [zero_add, tsub_zero] using ε.property.2
      have hd := brownianChamber_conditioned_prefix_doob_density 0 (T ε - 0) (x ε) hm
      rw [brownianChamberDoobPathLaw_zero, dirac_withDensity] at hd
      apply ProbabilityMeasure.toMeasure_injective
      change (P ε : Measure _) = Measure.dirac (k ε.val.val)
      change (P ε).toMeasure = _ at hd
      have hc := congrArg (fun μ : Measure (Fin n → C(Set.Icc (0 : ℝ) (0 : ℝ≥0), ℝ)) => μ Set.univ)
        hd
      simp only [measure_univ, smul_apply, smul_eq_mul, mul_one] at hc
      rw [hd, ← hc, one_smul]
    have hr : R.map (brownianChamberGlobalRestrict 0) = diracProba (k 0) := by
      apply ProbabilityMeasure.toMeasure_injective
      change (R : Measure (Fin n → C(ℝ≥0, ℝ))).map (brownianChamberGlobalRestrict 0) = Measure.dirac
        (k 0)
      rw [Measure.map_congr (g := fun _ => k 0) ?_,
        Measure.map_const, measure_univ, one_smul]
      filter_upwards [hR] with X hX
      ext i t
      have ht : (t : ℝ) = 0 := le_antisymm t.property.2 t.property.1
      change X i ⟨t.val, t.property.1⟩ = 0 * (i : ℝ)
      rw [show (⟨t.val, t.property.1⟩ : ℝ≥0) = 0 from NNReal.eq ht, zero_mul]
      exact hX i
    rw [hr, show P = fun ε => diracProba (k ε.val.val) from funext hp]
    have hk : Continuous k := continuous_pi fun i => ContinuousMap.continuous_const'.comp (by
      fun_prop)
    exact (continuous_diracProba.comp hk).continuousAt.tendsto.comp
      ((tendsto_comap.comp tendsto_comap).mono_right nhdsWithin_le_nhds)
  apply tendsto_iff_forall_lipschitz_integral_tendsto.mpr
  rintro f ⟨D, hD⟩ ⟨L, hf⟩
  -- Normalize the bounded Lipschitz test.
  let B := ‖f 0‖ + |D| + 1
  have hB : 0 < B := by dsimp [B]; positivity
  let g := fun X => f X / B
  have hg : LipschitzWith (L / ⟨B, hB.le⟩) g := by
    apply LipschitzWith.of_dist_le_mul
    intro X Y
    change |f X / B - f Y / B| ≤ (L / B) * dist X Y
    rw [← sub_div, abs_div, abs_of_pos hB, div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (hf.dist_le_mul X Y) hB.le
  have hb X : ‖g X‖ ≤ 1 := by
    rw [show ‖g X‖ = ‖f X‖ / B by
      dsimp only [g]
      rw [norm_div, Real.norm_eq_abs B, abs_of_pos hB], div_le_one hB]
    calc
      ‖f X‖ ≤ ‖f X - f 0‖ + ‖f 0‖ := norm_le_norm_sub_add _ _
      _ ≤ B := by
        have h := hD X 0
        rw [dist_eq_norm] at h
        dsimp [B]
        rw [Real.norm_eq_abs] at h
        linarith [le_abs_self D]
  have hv := tendsto_spaced_conditioned_prefix_totalVariation (n := n) s hs
  have hvr := (ENNReal.continuousAt_toReal (x := 0) ENNReal.zero_ne_top).tendsto.comp hv
  simp only [ENNReal.toReal_zero] at hvr
  -- Transfer normalized tests using signed variation, then remove the scaling.
  let μ := fun ε : E => brownianChamberDoobPathLaw s (x ε)
  let (ε : E) : IsProbabilityMeasure (μ ε) := ⟨brownianChamberDoobPathLaw_mass _ _⟩
  have hd : Tendsto (fun ε : E => (∫ X, g X ∂(P ε : Measure _)) - ∫ X, g X ∂μ ε)
      (comap Subtype.val (comap Subtype.val (𝓝[>] (0 : ℝ)))) (𝓝 0) := by
    apply Metric.tendsto_nhds.2
    intro η hη
    filter_upwards [Metric.tendsto_nhds.1 hvr η hη] with ε hε
    change dist ((((P ε : Measure _).toSignedMeasure - (μ ε).toSignedMeasure).totalVariation
      Set.univ).toReal) 0 < η at hε
    rw [dist_zero_right, Real.norm_of_nonneg ENNReal.toReal_nonneg] at hε
    rw [dist_zero_right]
    exact (integral_sub_le_variation (P ε) ⟨μ ε, inferInstance⟩ g
      hg.continuous.stronglyMeasurable hb).2.2.trans_lt hε
  have hq := (tendsto_spaced_doob_test s hs R hR hw g _ hg hb).2.2.comp
    (tendsto_comap : Tendsto (Subtype.val : E → {ε : ℝ // 0 < ε}) _ _)
  have ht := hd.add hq
  change Tendsto (fun ε : E => ((∫ X, g X ∂(P ε : Measure _)) - ∫ X, g X ∂μ ε) +
    ∫ X, g X ∂μ ε) _ _ at ht
  simp only [sub_add_cancel, zero_add] at ht
  have ht' := ht.const_mul B
  rw [ProbabilityMeasure.toMeasure_map,
    integral_map (measurable_brownianChamberGlobalRestrict s).aemeasurable
      hf.continuous.aestronglyMeasurable]
  simpa only [g, integral_div, mul_div_cancel₀ _ hB.ne', mul_comm B] using ht'
end PathLaws
