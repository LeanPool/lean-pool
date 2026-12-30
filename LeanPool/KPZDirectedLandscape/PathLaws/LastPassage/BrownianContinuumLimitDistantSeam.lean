/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianContinuumLimitCompactSupremum
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianContinuumLimitSpatialStationarity
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianContinuumLimitMetricLower

/-! Translated compact estimates for the limiting field. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter
open scoped Topology ENNReal NNReal

namespace PathLaws.DL

local notation "X" => {z : Fin 4 → ℝ // z 2 < z 3}
local instance : LocallyCompactSpace X :=
  (isOpen_lt (continuous_apply (2 : Fin 4)) (continuous_apply (3 : Fin
    4))).isLocallyClosed.locallyCompactSpace

local instance {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] :
    IsProbabilityMeasure μ.completion := ⟨by
  change μ Set.univ = 1
  exact measure_univ⟩

/-- The compact supremum tail is unchanged by a diagonal spatial shift, by
`brownian_limit_spatial_path_law` and
`brownian_continuum_limit_compact_supremum_tail` (DOV §11). -/
theorem brownian_limit_shifted_compact_supremum_tail
    (R a b c d : ℝ) (hR : 0 ≤ R) (hab : a ≤ b) (hbc : b < c) (hcd : c ≤ d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {Ω : Type*} [MeasurableSpace Ω]
      (μ : Measure Ω) [IsProbabilityMeasure μ] (W : ℤ → Ω → C(ℝ, ℝ)),
      (∀ i, IsTwoSidedBrownianReal (W i) μ) → iIndepFun W μ →
      ∀ (P : ProbabilityMeasure C(X, ℝ)) (φ : ℕ → ℕ), StrictMono φ →
      (∀ (m : ℕ) (z : Fin m → X), TendstoInDistribution
        (fun n (ω : NullMeasurableSpace Ω μ) => brownianFiniteContinuumEvaluation W z (φ n) ω)
        atTop (fun g : C(X, ℝ) => fun j => g (z j)) (fun _ => μ.completion) P.toMeasure) →
      ∀ (s r : ℝ), 0 ≤ r → P.toMeasure.real {g | ∃ x : brownianPhysicalRectangle R a b c d,
        r + 1 < |g (spatialShiftPoint s (brownianRectanglePoint R a b c d hbc x))|} ≤
        C / (1 + r) ^ 2 := by
  obtain ⟨C, hC, htail⟩ := brownian_continuum_limit_compact_supremum_tail R a b c d hR hab hbc hcd
  refine ⟨C, hC, ?_⟩
  intro Ω _ μ _ W hW hind P φ hφ hlim s r hr
  let U := fun g : C(X, ℝ) => g.comp ⟨spatialShiftPoint s, continuous_spatialShiftPoint s⟩
  let E : Set C(X, ℝ) := {g | ∃ x : brownianPhysicalRectangle R a b c d,
    r + 1 < |g (brownianRectanglePoint R a b c d hbc x)|}
  -- Stationarity transfers the fixed rectangle event to its translated copy.
  have hU : AEMeasurable U P.toMeasure :=
    (aemeasurable_continuousMap_of_eval fun x =>
      (continuous_eval_const (spatialShiftPoint s x)).measurable.aemeasurable)
  have hE : MeasurableSet E := measurableSet_brownian_compact_absolute_violation R a b c d hbc (r +
    1)
  have hlaw := brownian_limit_spatial_path_law μ W hW hind P φ hφ hlim s
  have heq : P.toMeasure.real (U ⁻¹' E) = P.toMeasure.real E := by
    rw [measureReal_def, ← Measure.map_apply_of_aemeasurable hU hE, hlaw, measureReal_def]
  change P.toMeasure.real (U ⁻¹' E) ≤ _
  rw [heq]
  exact htail μ W hW hind P φ hφ hlim r hr

/-- Along any sequence of diagonal shifts, the absolute values on a fixed
strict-time rectangle are eventually at most the index plus one almost surely,
by `brownian_limit_shifted_compact_supremum_tail` and Borel–Cantelli (DOV §11). -/
theorem brownian_limit_shifted_compact_eventually
    (R a b c d : ℝ) (hR : 0 ≤ R) (hab : a ≤ b) (hbc : b < c) (hcd : c ≤ d)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (W : ℤ → Ω → C(ℝ, ℝ)) (hW : ∀ i, IsTwoSidedBrownianReal (W i) μ)
    (hind : iIndepFun W μ) (P : ProbabilityMeasure C(X, ℝ)) (φ : ℕ → ℕ)
    (hφ : StrictMono φ)
    (hlim : ∀ (m : ℕ) (z : Fin m → X), TendstoInDistribution
      (fun n (ω : NullMeasurableSpace Ω μ) => brownianFiniteContinuumEvaluation W z (φ n) ω)
      atTop (fun g : C(X, ℝ) => fun j => g (z j)) (fun _ => μ.completion) P.toMeasure)
    (s : ℕ → ℝ) :
    ∀ᵐ g ∂P.toMeasure, ∀ᶠ n : ℕ in atTop, ∀ x : brownianPhysicalRectangle R a b c d,
      |g (spatialShiftPoint (s n) (brownianRectanglePoint R a b c d hbc x))| ≤ (n : ℝ) + 1 := by
  obtain ⟨C, hC, htail⟩ := brownian_limit_shifted_compact_supremum_tail R a b c d hR hab hbc hcd
  let E (n : ℕ) : Set C(X, ℝ) := {g | ∃ x : brownianPhysicalRectangle R a b c d,
    (n : ℝ) + 1 < |g (spatialShiftPoint (s n) (brownianRectanglePoint R a b c d hbc x))|}
  -- The common polynomial bound is summable over the natural numbers.
  have ht (n : ℕ) : P.toMeasure (E n) ≤ ENNReal.ofReal (C / ((n : ℝ) + 1) ^ 2) := by
    rw [← ofReal_measureReal (measure_ne_top P.toMeasure (E n))]
    apply ENNReal.ofReal_le_ofReal
    simpa only [add_comm] using htail μ W hW hind P φ hφ hlim (s n) n (Nat.cast_nonneg n)
  have hs : Summable (fun n : ℕ => C / ((n : ℝ) + 1) ^ 2) := by
    have h := (summable_nat_add_iff (f := fun k : ℕ => 1 / (k : ℝ) ^ 2) 1).2
      (Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 2))
    convert h.mul_left C using 1
    ext n
    simp only [Nat.cast_add, Nat.cast_one]
    ring
  have hsum : (∑' n, P.toMeasure (E n)) ≠ ∞ :=
    (lt_of_le_of_lt (tsum_le_tsum ht) hs.tsum_ofReal_lt_top).ne
  -- Borel–Cantelli needs no independence of the translated events.
  filter_upwards [ae_eventually_notMem hsum] with g hg
  filter_upwards [hg] with n hn x
  exact le_of_not_gt (fun hx => hn ⟨x, hx⟩)

/-- Along any deterministic sequence of strict-time points, the parabolically
centered evaluations obey the one-point bound eventually almost surely, by
`brownian_continuum_limit_one_point_abs_tail` and Borel–Cantelli (DOV §11). -/
theorem brownian_limit_one_point_eventually
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (W : ℤ → Ω → C(ℝ, ℝ)) (hW : ∀ i, IsTwoSidedBrownianReal (W i) μ)
    (hind : iIndepFun W μ) (P : ProbabilityMeasure C(X, ℝ)) (φ : ℕ → ℕ)
    (hφ : StrictMono φ)
    (hlim : ∀ (m : ℕ) (z : Fin m → X), TendstoInDistribution
      (fun n (ω : NullMeasurableSpace Ω μ) => brownianFiniteContinuumEvaluation W z (φ n) ω)
      atTop (fun g : C(X, ℝ) => fun j => g (z j)) (fun _ => μ.completion) P.toMeasure)
    (z : ℕ → X) :
    ∀ᵐ g ∂P.toMeasure, ∀ᶠ n : ℕ in atTop,
      |g (z n) + ((z n).val 1 - (z n).val 0) ^ 2 / ((z n).val 3 - (z n).val 2)| ≤
        3 * ((n : ℝ) + 1) * ((z n).val 3 - (z n).val 2) ^ ((1 : ℝ) / 3) := by
  obtain ⟨K, c, hK, hc, htail⟩ := brownian_continuum_limit_one_point_abs_tail
  let E (n : ℕ) : Set C(X, ℝ) := {g |
    3 * ((n : ℝ) + 1) * ((z n).val 3 - (z n).val 2) ^ ((1 : ℝ) / 3) <
      |g (z n) + ((z n).val 1 - (z n).val 0) ^ 2 / ((z n).val 3 - (z n).val 2)|}
  -- Replace the exponent (n+1)^(3/2) by n+1 to obtain a geometric bound.
  have ht (n : ℕ) : P.toMeasure (E n) ≤ ENNReal.ofReal (K * Real.exp (-c * (n : ℝ))) := by
    rw [← ofReal_measureReal (measure_ne_top P.toMeasure (E n))]
    apply ENNReal.ofReal_le_ofReal
    have h := htail μ W hW hind P φ hφ hlim (z n) ((n : ℝ) + 1) (by positivity)
    refine h.trans ?_
    apply mul_le_mul_of_nonneg_left _ hK.le
    apply Real.exp_le_exp.mpr
    have hp : (n : ℝ) + 1 ≤ ((n : ℝ) + 1) ^ ((3 : ℝ) / 2) := by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le
        (show 1 ≤ (n : ℝ) + 1 by linarith [Nat.cast_nonneg (α := ℝ) n]) (show (1 : ℝ) ≤ 3 / 2 by
          norm_num)
    nlinarith [Nat.cast_nonneg (α := ℝ) n]
  have hs : Summable (fun n : ℕ => K * Real.exp (-c * (n : ℝ))) := by
    simpa only [mul_comm] using
      (Real.summable_exp_nat_mul_iff.mpr (neg_neg_of_pos hc)).mul_left K
  have hsum : (∑' n, P.toMeasure (E n)) ≠ ∞ :=
    (lt_of_le_of_lt (tsum_le_tsum ht) hs.tsum_ofReal_lt_top).ne
  -- No independence is needed to discard the infinitely-often event.
  filter_upwards [ae_eventually_notMem hsum] with g hg
  exact hg.mono fun n hn => le_of_not_gt hn

/-- Two applications of the lower metric inequality bound a child evaluation
by a padded long evaluation and its two corrections, as in
`brownian_limit_metric_composition_lower` (DOV L:metric-strong). -/
theorem brownian_limit_padded_child_bounds
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (W : ℤ → Ω → C(ℝ, ℝ)) (P : ProbabilityMeasure C(X, ℝ)) (φ : ℕ → ℕ)
    (hφ : StrictMono φ)
    (hlim : ∀ (m : ℕ) (z : Fin m → X), TendstoInDistribution
      (fun n (ω : NullMeasurableSpace Ω μ) => brownianFiniteContinuumEvaluation W z (φ n) ω)
      atTop (fun g : C(X, ℝ) => fun j => g (z j)) (fun _ => μ.completion) P.toMeasure) :
    ∀ᵐ g ∂P.toMeasure, ∀ (v x y z a t u b : ℝ)
      (hat : a < t) (htu : t < u) (hub : u < b),
      g ⟨![x, z, t, u], htu⟩ ≤
        g ⟨![v, y, a, b], hat.trans (htu.trans hub)⟩ -
        g ⟨![v, x, a, t], hat⟩ - g ⟨![z, y, u, b], hub⟩ := by
  -- First insert the starting endpoint, then the terminal endpoint.
  filter_upwards [brownian_limit_metric_composition_lower μ W P φ hφ hlim] with g hg
  intro v x y z a t u b hat htu hub
  have h₁ := (hg v z a t u hat htu).1 x
  have h₂ := (hg v y a u b (hat.trans htu) hub).1 z
  linarith only [h₁, h₂]

/-- A continuous strict-time field is bounded on each physical rectangle, by
`isCompact_brownianPhysicalRectangle` (DOV §11). -/
theorem brownian_rectangle_values_bounded
    (R a b c d : ℝ) (hbc : b < c) (g : C(X, ℝ)) :
    ∃ M : ℝ, ∀ x : brownianPhysicalRectangle R a b c d,
      |g (brownianRectanglePoint R a b c d hbc x)| ≤ M := by
  -- The rectangle embedding and the sample are continuous on a compact space.
  let K := brownianPhysicalRectangle R a b c d
  let : CompactSpace K := isCompact_iff_compactSpace.mp
    (isCompact_brownianPhysicalRectangle R a b c d)
  have hemb : Continuous (brownianRectanglePoint R a b c d hbc) :=
    continuous_subtypeVal.subtype_mk _
  have hc : IsCompact (Set.range (fun x : K => g (brownianRectanglePoint R a b c d hbc x))) :=
    isCompact_range (g.continuous.comp hemb)
  obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.mp hc.isBounded
  refine ⟨M, ?_⟩
  intro x
  simpa only [Real.norm_eq_abs] using hM _ (Set.mem_range_self x)

/-- Both orientations of a deterministic long anchor obey the parabolic upper
bound eventually, by `brownian_limit_one_point_eventually` (DOV §11). -/
theorem brownian_limit_long_anchors_eventually
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (W : ℤ → Ω → C(ℝ, ℝ)) (hW : ∀ i, IsTwoSidedBrownianReal (W i) μ)
    (hind : iIndepFun W μ) (P : ProbabilityMeasure C(X, ℝ)) (φ : ℕ → ℕ)
    (hφ : StrictMono φ)
    (hlim : ∀ (m : ℕ) (z : Fin m → X), TendstoInDistribution
      (fun n (ω : NullMeasurableSpace Ω μ) => brownianFiniteContinuumEvaluation W z (φ n) ω)
      atTop (fun g : C(X, ℝ) => fun j => g (z j)) (fun _ => μ.completion) P.toMeasure)
    (a b : ℝ) (hab : a < b) (s : ℕ → ℝ) :
    ∀ᵐ g ∂P.toMeasure, ∀ᶠ n : ℕ in atTop,
      g ⟨![0, s n, a, b], hab⟩ ≤ -(s n) ^ 2 / (b - a) +
          3 * ((n : ℝ) + 1) * (b - a) ^ ((1 : ℝ) / 3) ∧
      g ⟨![s n, 0, a, b], hab⟩ ≤ -(s n) ^ 2 / (b - a) +
          3 * ((n : ℝ) + 1) * (b - a) ^ ((1 : ℝ) / 3) := by
  -- Apply the centered bound to each orientation on the same law.
  have h₁ := brownian_limit_one_point_eventually μ W hW hind P φ hφ hlim
    (fun n => ⟨![0, s n, a, b], hab⟩)
  have h₂ := brownian_limit_one_point_eventually μ W hW hind P φ hφ hlim
    (fun n => ⟨![s n, 0, a, b], hab⟩)
  filter_upwards [h₁, h₂] with g hg₁ hg₂
  filter_upwards [hg₁, hg₂] with n hn₁ hn₂
  -- The centered absolute bounds imply the two upper bounds.
  have ha := (le_abs_self _).trans hn₁
  have hb := (le_abs_self _).trans hn₂
  change g ⟨![0, s n, a, b], hab⟩ + (s n - 0) ^ 2 / (b - a) ≤
    3 * ((n : ℝ) + 1) * (b - a) ^ ((1 : ℝ) / 3) at ha
  change g ⟨![s n, 0, a, b], hab⟩ + (0 - s n) ^ 2 / (b - a) ≤
    3 * ((n : ℝ) + 1) * (b - a) ^ ((1 : ℝ) / 3) at hb
  simp only [sub_zero, zero_sub, neg_sq] at ha hb
  simp only [neg_div]
  constructor <;> linarith only [ha, hb]

/-- On translated unit boxes, the padded metric bound has a quadratic anchor
and only linear random corrections, by `brownian_limit_long_anchors_eventually`,
`brownian_limit_shifted_compact_eventually`, and
`brownian_limit_padded_child_bounds` (DOV L:metric-strong). -/
theorem brownian_limit_child_boxes_eventually
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (W : ℤ → Ω → C(ℝ, ℝ)) (hW : ∀ i, IsTwoSidedBrownianReal (W i) μ)
    (hind : iIndepFun W μ) (P : ProbabilityMeasure C(X, ℝ)) (φ : ℕ → ℕ)
    (hφ : StrictMono φ)
    (hlim : ∀ (m : ℕ) (z : Fin m → X), TendstoInDistribution
      (fun n (ω : NullMeasurableSpace Ω μ) => brownianFiniteContinuumEvaluation W z (φ n) ω)
      atTop (fun g : C(X, ℝ) => fun j => g (z j)) (fun _ => μ.completion) P.toMeasure)
    (R a b : ℝ) (hR : 0 ≤ R) (hab : a ≤ b) (s : ℕ → ℝ) :
    ∀ᵐ g ∂P.toMeasure, ∃ M : ℝ, ∀ᶠ n : ℕ in atTop,
      ∀ (x z t u : ℝ), |x| ≤ R → |z - s n| ≤ 1 → a ≤ t → u ≤ b →
      ∀ htu : t < u,
      g ⟨![x, z, t, u], htu⟩ ≤ -(s n) ^ 2 / (b + 1 - (a - 1)) +
        (3 * (b + 1 - (a - 1)) ^ ((1 : ℝ) / 3) + 1) * ((n : ℝ) + 1) + M ∧
      g ⟨![z, x, t, u], htu⟩ ≤ -(s n) ^ 2 / (b + 1 - (a - 1)) +
        (3 * (b + 1 - (a - 1)) ^ ((1 : ℝ) / 3) + 1) * ((n : ℝ) + 1) + M := by
  have ha : a - 1 < a := by linarith
  have hb : b < b + 1 := by linarith
  have hp : a - 1 < b + 1 := by linarith
  -- Intersect the two translated correction events and the long-anchor event.
  have hleft := brownian_limit_shifted_compact_eventually 1 (a - 1) (a - 1) a b
    (by norm_num) le_rfl ha hab μ W hW hind P φ hφ hlim s
  have hright := brownian_limit_shifted_compact_eventually 1 a b (b + 1) (b + 1)
    (by norm_num) hab hb le_rfl μ W hW hind P φ hφ hlim s
  filter_upwards [hleft, hright,
    brownian_limit_long_anchors_eventually μ W hW hind P φ hφ hlim (a - 1) (b + 1) hp s,
    brownian_limit_padded_child_bounds μ W P φ hφ hlim] with g hgL hgR hgA hgM
  -- The two bounded-end corrections are bounded on fixed compact rectangles.
  obtain ⟨M₁, hM₁⟩ := brownian_rectangle_values_bounded R (a - 1) (a - 1) a b ha g
  obtain ⟨M₂, hM₂⟩ := brownian_rectangle_values_bounded R a b (b + 1) (b + 1) hb g
  refine ⟨max M₁ M₂, ?_⟩
  filter_upwards [hgL, hgR, hgA] with n hnL hnR hnA
  intro x z t u hx hz hat hub htu
  have htb : t ≤ b := htu.le.trans hub
  have hau : a ≤ u := hat.trans htu.le
  have h₀ : -(R) ≤ 0 ∧ (0 : ℝ) ≤ R := ⟨by linarith, hR⟩
  have hx' := abs_le.mp hx
  have hz' := abs_le.mp hz
  -- Embed the four correction points in their respective compact rectangles.
  let p₁ : brownianPhysicalRectangle R (a - 1) (a - 1) a b :=
    ⟨![0, x, a - 1, t], by
      simp only [brownianPhysicalRectangle, Set.mem_Icc, Pi.le_def]
      constructor <;> intro i <;> fin_cases i <;> simp <;> linarith⟩
  let p₂ : brownianPhysicalRectangle R a b (b + 1) (b + 1) :=
    ⟨![x, 0, u, b + 1], by
      simp only [brownianPhysicalRectangle, Set.mem_Icc, Pi.le_def]
      constructor <;> intro i <;> fin_cases i <;> simp <;> linarith⟩
  let q₁ : brownianPhysicalRectangle 1 (a - 1) (a - 1) a b :=
    ⟨![0, z - s n, a - 1, t], by
      simp only [brownianPhysicalRectangle, Set.mem_Icc, Pi.le_def]
      constructor <;> intro i <;> fin_cases i <;> simp <;> linarith⟩
  let q₂ : brownianPhysicalRectangle 1 a b (b + 1) (b + 1) :=
    ⟨![z - s n, 0, u, b + 1], by
      simp only [brownianPhysicalRectangle, Set.mem_Icc, Pi.le_def]
      constructor <;> intro i <;> fin_cases i <;> simp <;> linarith⟩
  have hat' : a - 1 < t := ha.trans_le hat
  have hub' : u < b + 1 := hub.trans_lt hb
  have hlocal₁ : |g ⟨![0, x, a - 1, t], hat'⟩| ≤ max M₁ M₂ :=
    (hM₁ p₁).trans (le_max_left _ _)
  have hlocal₂ : |g ⟨![x, 0, u, b + 1], hub'⟩| ≤ max M₁ M₂ :=
    (hM₂ p₂).trans (le_max_right _ _)
  have heq₁ : spatialShiftPoint (s n) (brownianRectanglePoint 1 (a - 1) (a - 1) a b ha q₁) =
      ⟨![s n, z, a - 1, t], hat'⟩ := by
    apply Subtype.ext
    ext i
    fin_cases i <;> simp [spatialShiftPoint, brownianRectanglePoint, q₁]
  have heq₂ : spatialShiftPoint (s n) (brownianRectanglePoint 1 a b (b + 1) (b + 1) hb q₂) =
      ⟨![z, s n, u, b + 1], hub'⟩ := by
    apply Subtype.ext
    ext i
    fin_cases i <;> simp [spatialShiftPoint, brownianRectanglePoint, q₂]
  have hshift₁ := hnL q₁
  have hshift₂ := hnR q₂
  rw [heq₁] at hshift₁
  rw [heq₂] at hshift₂
  -- Apply the two padded inequalities and subtract the lower correction bounds.
  have hforward := hgM 0 x (s n) z (a - 1) t u (b + 1) hat' htu hub'
  have hreverse := hgM (s n) z 0 x (a - 1) t u (b + 1) hat' htu hub'
  have hl₁ := (abs_le.mp hlocal₁).1
  have hl₂ := (abs_le.mp hlocal₂).1
  have hs₁ := (abs_le.mp hshift₁).1
  have hs₂ := (abs_le.mp hshift₂).1
  constructor <;> nlinarith only [hforward, hreverse, hnA.1, hnA.2, hl₁, hl₂, hs₁, hs₂]

private theorem quadratic_eventually_below (d D M A : ℝ) (hd : 0 < d) :
    ∀ᶠ n : ℕ in atTop, -(n : ℝ) ^ 2 / d + D * ((n : ℝ) + 1) + M ≤ A := by
  -- Beyond a fixed threshold, the quadratic dominates the linear term.
  have h₁ : ∀ᶠ n : ℕ in atTop, d * (D + 1) ≤ (n : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop _)
  have h₂ : ∀ᶠ n : ℕ in atTop, D + M - A ≤ (n : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop _)
  filter_upwards [h₁, h₂] with n hn₁ hn₂
  have hq : (D + 1) * (n : ℝ) ≤ (n : ℝ) ^ 2 / d := by
    apply (le_div_iff₀ hd).2
    nlinarith only [mul_le_mul_of_nonneg_right hn₁ (Nat.cast_nonneg (α := ℝ) n)]
  rw [neg_div]
  nlinarith only [hq, hn₂]

/-- Uniform distant-endpoint decay on a fixed compact time band follows from
`brownian_limit_child_boxes_eventually` and signed integer floors
(DOV L:metric-strong). Both evaluations are on the actual strict-time domain. -/
theorem brownian_limit_distant_seam_band
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (W : ℤ → Ω → C(ℝ, ℝ)) (hW : ∀ i, IsTwoSidedBrownianReal (W i) μ)
    (hind : iIndepFun W μ) (P : ProbabilityMeasure C(X, ℝ)) (φ : ℕ → ℕ)
    (hφ : StrictMono φ)
    (hlim : ∀ (m : ℕ) (z : Fin m → X), TendstoInDistribution
      (fun n (ω : NullMeasurableSpace Ω μ) => brownianFiniteContinuumEvaluation W z (φ n) ω)
      atTop (fun g : C(X, ℝ) => fun j => g (z j)) (fun _ => μ.completion) P.toMeasure)
    (R a b : ℝ) (hR : 0 ≤ R) (hab : a ≤ b) :
    ∀ᵐ g ∂P.toMeasure, ∀ A : ℝ, ∃ Z : ℝ, ∀ (x z t u : ℝ),
      |x| ≤ R → Z ≤ |z| → a ≤ t → u ≤ b → ∀ htu : t < u,
      g ⟨![x, z, t, u], htu⟩ ≤ A ∧ g ⟨![z, x, t, u], htu⟩ ≤ A := by
  -- One event controls both signs of the integer anchor.
  filter_upwards [brownian_limit_child_boxes_eventually μ W hW hind P φ hφ hlim
    R a b hR hab (fun n => (n : ℝ)),
    brownian_limit_child_boxes_eventually μ W hW hind P φ hφ hlim
    R a b hR hab (fun n => -(n : ℝ))] with g hgp hgm
  obtain ⟨Mp, hMp⟩ := hgp
  obtain ⟨Mm, hMm⟩ := hgm
  intro A
  have hd : 0 < b + 1 - (a - 1) := by linarith
  have hqp0 := quadratic_eventually_below (b + 1 - (a - 1))
    (3 * (b + 1 - (a - 1)) ^ ((1 : ℝ) / 3) + 1) Mp A hd
  have hqm0 := quadratic_eventually_below (b + 1 - (a - 1))
    (3 * (b + 1 - (a - 1)) ^ ((1 : ℝ) / 3) + 1) Mm A hd
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hMp.and (hMm.and (hqp0.and hqm0)))
  refine ⟨(N : ℝ) + 2, ?_⟩
  intro x z t u hx hz hat hub htu
  -- The floor differs from z by less than one, so its absolute index is large.
  let j : ℤ := ⌊z⌋
  let n : ℕ := j.natAbs
  have hf : (j : ℝ) ≤ z := Int.floor_le z
  have hf' : z < (j : ℝ) + 1 := Int.lt_floor_add_one z
  have hnabs : (n : ℝ) = |(j : ℝ)| := by
    change (j.natAbs : ℝ) = |(j : ℝ)|
    rw [Nat.cast_natAbs, Int.cast_abs]
  have hdiff : |z - (j : ℝ)| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  have hzj : |z| ≤ (n : ℝ) + 1 := by
    calc
      |z| = |(j : ℝ) + (z - (j : ℝ))| := by congr 1; ring
      _ ≤ |(j : ℝ)| + |z - (j : ℝ)| := abs_add_le _ _
      _ ≤ (n : ℝ) + 1 := by rw [← hnabs]; linarith only [hdiff]
  have hn : N ≤ n := by
    have : (N : ℝ) ≤ (n : ℝ) := by linarith only [hz, hzj]
    exact_mod_cast this
  obtain ⟨hp, hm, hqp, hqm⟩ := hN n hn
  -- Select the appropriate signed anchor and apply its uniform box bound.
  by_cases hj : 0 ≤ (j : ℝ)
  · have he : (n : ℝ) = (j : ℝ) := hnabs.trans (abs_of_nonneg hj)
    have h := hp x z t u hx (by simpa only [he] using hdiff) hat hub htu
    exact ⟨h.1.trans hqp, h.2.trans hqp⟩
  · have he : -(n : ℝ) = (j : ℝ) := by rw [hnabs, abs_of_neg (lt_of_not_ge hj), neg_neg]
    have h := hm x z t u hx (by simpa only [he] using hdiff) hat hub htu
    simp only [neg_sq] at h
    exact ⟨h.1.trans hqm, h.2.trans hqm⟩

/-- The common FDD law has uniform distant-endpoint decay simultaneously on all
compact time bands and bounded endpoint boxes, by
`brownian_limit_distant_seam_band` and countable exhaustion (DOV L:metric-strong). -/
theorem brownian_limit_distant_seam_decay
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (W : ℤ → Ω → C(ℝ, ℝ)) (hW : ∀ i, IsTwoSidedBrownianReal (W i) μ)
    (hind : iIndepFun W μ) (P : ProbabilityMeasure C(X, ℝ)) (φ : ℕ → ℕ)
    (hφ : StrictMono φ)
    (hlim : ∀ (m : ℕ) (z : Fin m → X), TendstoInDistribution
      (fun n (ω : NullMeasurableSpace Ω μ) => brownianFiniteContinuumEvaluation W z (φ n) ω)
      atTop (fun g : C(X, ℝ) => fun j => g (z j)) (fun _ => μ.completion) P.toMeasure) :
    ∀ᵐ g ∂P.toMeasure, ∀ (R a b A : ℝ), ∃ Z : ℝ, ∀ (x z t u : ℝ),
      |x| ≤ R → Z ≤ |z| → a ≤ t → u ≤ b → ∀ htu : t < u,
      g ⟨![x, z, t, u], htu⟩ ≤ A ∧ g ⟨![z, x, t, u], htu⟩ ≤ A := by
  -- Natural boxes [-N,N] exhaust all bounded spatial and temporal bands.
  have hbands : ∀ N : ℕ, ∀ᵐ g ∂P.toMeasure, ∀ A : ℝ, ∃ Z : ℝ, ∀ (x z t u : ℝ),
      |x| ≤ (N : ℝ) → Z ≤ |z| → -(N : ℝ) ≤ t → u ≤ (N : ℝ) → ∀ htu : t < u,
      g ⟨![x, z, t, u], htu⟩ ≤ A ∧ g ⟨![z, x, t, u], htu⟩ ≤ A := by
    intro N
    exact brownian_limit_distant_seam_band μ W hW hind P φ hφ hlim
      N (-N) N (Nat.cast_nonneg N) (by linarith [Nat.cast_nonneg (α := ℝ) N])
  filter_upwards [ae_all_iff.mpr hbands] with g hg
  intro R a b A
  obtain ⟨N, hN⟩ := exists_nat_gt (max R (max (-a) b))
  have hR : R ≤ (N : ℝ) := (le_max_left _ _).trans hN.le
  have ha : -(N : ℝ) ≤ a := by
    have := (le_max_left (-a) b).trans ((le_max_right R _).trans hN.le)
    linarith
  have hb : b ≤ (N : ℝ) := (le_max_right _ _).trans ((le_max_right R _).trans hN.le)
  obtain ⟨Z, hZ⟩ := hg N A
  refine ⟨Z, ?_⟩
  intro x z t u hx hz hat hub htu
  -- Restrict the bound on the larger natural box to the requested band.
  exact hZ x z t u (hx.trans hR) hz (ha.trans hat) (hub.trans hb) htu

/-- The law supplied by `brownian_continuum_limit_one_point_tail`, with its common
finite-dimensional certificate, has almost-sure uniform distant-seam decay
(DOV L:metric-strong). -/
theorem brownian_continuum_limit_distant_seam_decay
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (W : ℤ → Ω → C(ℝ, ℝ)) (hW : ∀ i, IsTwoSidedBrownianReal (W i) μ)
    (hind : iIndepFun W μ) :
    ∃ P : ProbabilityMeasure C(X, ℝ), ∃ φ : ℕ → ℕ, StrictMono φ ∧
      (∀ (m : ℕ) (z : Fin m → X), TendstoInDistribution
        (fun n (ω : NullMeasurableSpace Ω μ) => brownianFiniteContinuumEvaluation W z (φ n) ω)
        atTop (fun g : C(X, ℝ) => fun j => g (z j)) (fun _ => μ.completion) P.toMeasure) ∧
      (∀ᵐ g ∂P.toMeasure, ∀ (R a b A : ℝ), ∃ Z : ℝ, ∀ (x z t u : ℝ),
        |x| ≤ R → Z ≤ |z| → a ≤ t → u ≤ b → ∀ htu : t < u,
        g ⟨![x, z, t, u], htu⟩ ≤ A ∧ g ⟨![z, x, t, u], htu⟩ ≤ A) := by
  -- Keep the actual law and certificate furnished by the accepted tail theorem.
  obtain ⟨_, _, _, _, hlaw⟩ := brownian_continuum_limit_one_point_tail
  obtain ⟨P, φ, hφ, hlim, _htail⟩ := hlaw μ W hW hind
  refine ⟨P, φ, hφ, hlim, ?_⟩
  -- Apply the simultaneous decay theorem on that same certified law.
  exact brownian_limit_distant_seam_decay μ W hW hind P φ hφ hlim

end PathLaws.DL
