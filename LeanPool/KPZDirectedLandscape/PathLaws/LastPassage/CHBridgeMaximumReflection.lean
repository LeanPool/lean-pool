/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianBridgeSurvivalContinuityAux
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianOrderedBridgePositivity
public import Mathlib.LinearAlgebra.Matrix.Notation

/-! # Two-row determinant for the Brownian bridge maximum

Corwin–Hammond Lemma 2.11 cites [47, Chapter 4, (3.40)] for the maximum
formula. The Lean derivation uses the determinant ratio, the scalar bridge
difference law, and the no-touch transfer. Lemma 5.9, equation (37), uses the
scalar Lemma 2.11 upper tail in both signs to bound the one-bridge tube
complement; independence gives the product over rows.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace PathLaws.DL

/-- Expands the two-row Gaussian determinant used in Lean's derivation of the scalar maximum formula
cited in Corwin–Hammond Lemma 2.11. -/
theorem ch_bridge_maximum_two_row_det (T : ℝ≥0) (a : ℝ) :
    Matrix.det (Matrix.of fun i j : Fin 2 =>
      gaussianPDFReal (![0, Real.sqrt 2 * a] i) T (![0, Real.sqrt 2 * a] j)) =
    (gaussianPDFReal 0 T 0) ^ 2 * (1 - Real.exp (-2 * a ^ 2 / T)) := by
  -- Expand the determinant and the Gaussian density at the four endpoints.
  rw [Matrix.det_fin_two]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  simp only [gaussianPDFReal_def]
  -- Both off-diagonal entries have exponent -a²/T.
  have hs : Real.sqrt 2 ^ 2 = (2 : ℝ) := Real.sq_sqrt (by norm_num)
  have he : -(Real.sqrt 2 * a - 0) ^ 2 / (2 * (T : ℝ)) = -a ^ 2 / T := by
    rw [sub_zero, mul_pow, hs]
    ring
  have he' : -(0 - Real.sqrt 2 * a) ^ 2 / (2 * (T : ℝ)) = -a ^ 2 / T := by
    rw [show (0 - Real.sqrt 2 * a) ^ 2 = (Real.sqrt 2 * a) ^ 2 by ring, mul_pow, hs]
    ring
  rw [he, he']
  simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    neg_zero, zero_div, Real.exp_zero, mul_one]
  have : -a ^ 2 / (T : ℝ) + -a ^ 2 / (T : ℝ) = -2 * a ^ 2 / T := by ring
  -- Multiplying these entries doubles the exponent.
  have hexp : Real.exp (-a ^ 2 / (T : ℝ)) * Real.exp (-a ^ 2 / (T : ℝ)) =
      Real.exp (-2 * a ^ 2 / T) := by rw [← Real.exp_add, this]
  nlinarith only [hexp]


/-- A bridge with equal endpoints is a shifted centered bridge, by the
pointwise sampler formula `brownianBridgePath` (Corwin–Hammond Lemma 2.11).
This specialized result stays in PathLaws because the general shift lemma is
in the dependent KPZErgodicity library. -/
theorem ch_bridge_constant_endpoint_shift (T : ℝ≥0) (hT : (0 : ℝ) < T) (d : ℝ) :
    (brownianBridgeLaw hT 0 0 standardWienerPathLaw :
      Measure C(Set.Icc (0 : ℝ) (T : ℝ), ℝ)).map
      (fun p => p + ContinuousMap.const _ d) =
    (brownianBridgeLaw hT d d standardWienerPathLaw :
      Measure C(Set.Icc (0 : ℝ) (T : ℝ), ℝ)) := by
  let B := brownianBridgePath hT 0 0
  let S := fun p : C(Set.Icc (0 : ℝ) (T : ℝ), ℝ) => p + ContinuousMap.const _ d
  -- Push the shift through the centered bridge sampler.
  change ((standardWienerPathLaw : Measure NonnegativePath).map B).map S = _
  rw [Measure.map_map (by fun_prop : Measurable S) (measurable_brownianBridgePath hT 0 0)]
  change (standardWienerPathLaw : Measure NonnegativePath).map (S ∘ B) =
    (standardWienerPathLaw : Measure NonnegativePath).map (brownianBridgePath hT d d)
  congr 1
  funext w
  ext u
  simp [S, B, brownianBridgePath]

/-- The centered bridge is invariant under negation, by swapping the equal
factors in `centered_bridge_normalized_difference_law` (Corwin–Hammond Lemma 2.11). -/
theorem ch_centered_bridge_negation (T : ℝ≥0) (hT : (0 : ℝ) < T) :
    (brownianBridgeLaw hT 0 0 standardWienerPathLaw :
      Measure C(Set.Icc (0 : ℝ) (T : ℝ), ℝ)).map
      (fun p => -p) = brownianBridgeLaw hT 0 0 standardWienerPathLaw := by
  let μ : Measure C(Set.Icc (0 : ℝ) (T : ℝ), ℝ) :=
    brownianBridgeLaw hT 0 0 standardWienerPathLaw
  let D := fun p : C(Set.Icc (0 : ℝ) (T : ℝ), ℝ) × C(Set.Icc (0 : ℝ) (T : ℝ), ℝ) =>
    (1 / Real.sqrt 2 : ℝ) • (p.2 - p.1)
  have hD : Measurable D := by fun_prop
  have h := centered_bridge_normalized_difference_law T hT
  change (μ.prod μ).map D = μ at h
  change μ.map (fun p => -p) = μ
  -- Negation of the normalized difference swaps the two independent paths.
  rw [← h, Measure.map_map (by fun_prop : Measurable (fun p : C(Set.Icc (0 : ℝ) (T : ℝ),
    ℝ) => -p)) hD]
  have hswap : (μ.prod μ).map Prod.swap = μ.prod μ := Measure.prod_swap
  conv_lhs => rw [← hswap, Measure.map_map (by fun_prop) measurable_swap]
  congr 1
  funext p
  dsimp [D]
  ext u
  simp [sub_eq_add_neg]

/-- The centered normalized difference of the two equal-endpoint bridges has
centered bridge law, by `centered_bridge_normalized_difference_law` and the
constant-endpoint shift (Corwin–Hammond Lemma 2.11). -/
theorem ch_bridge_pair_centered_difference_law (T : ℝ≥0) (hT : (0 : ℝ) < T) (d : ℝ) :
    (Measure.pi fun i : Fin 2 => (brownianBridgeLaw hT (![0,d] i) (![0,d] i)
      standardWienerPathLaw : Measure C(Set.Icc (0 : ℝ) (T : ℝ), ℝ))).map
      (fun X => (1 / Real.sqrt 2 : ℝ) • (X 1 - X 0) - ContinuousMap.const _ (d / Real.sqrt 2)) =
    (brownianBridgeLaw hT 0 0 standardWienerPathLaw : Measure C(Set.Icc (0 : ℝ) (T : ℝ), ℝ)) := by
  let μ : Measure C(Set.Icc (0 : ℝ) (T : ℝ), ℝ) := brownianBridgeLaw hT 0 0 standardWienerPathLaw
  let S := fun p : C(Set.Icc (0 : ℝ) (T : ℝ), ℝ) => p + ContinuousMap.const _ d
  let D := fun p : C(Set.Icc (0 : ℝ) (T : ℝ), ℝ) × C(Set.Icc (0 : ℝ) (T : ℝ), ℝ) =>
    (1 / Real.sqrt 2 : ℝ) • (p.2 - p.1)
  let F := fun p : C(Set.Icc (0 : ℝ) (T : ℝ), ℝ) × C(Set.Icc (0 : ℝ) (T : ℝ), ℝ) =>
    (1 / Real.sqrt 2 : ℝ) • (p.2 - p.1) - ContinuousMap.const _ (d / Real.sqrt 2)
  have mS : Measurable S := by fun_prop
  have mF : Measurable F := by fun_prop
  -- Identify the finite product with its pair of coordinate laws.
  have hp := (measurePreserving_piFinTwo (fun i : Fin 2 =>
    (brownianBridgeLaw hT (![0,d] i) (![0,d] i) standardWienerPathLaw :
      Measure C(Set.Icc (0 : ℝ) (T : ℝ), ℝ)))).map_eq
  have hp' : (Measure.pi fun i : Fin 2 => (brownianBridgeLaw hT (![0,d] i) (![0,d] i)
      standardWienerPathLaw : Measure C(Set.Icc (0 : ℝ) (T : ℝ), ℝ))).map
      MeasurableEquiv.finTwoArrow = μ.prod (μ.map S) := by
    simpa [μ, S, ch_bridge_constant_endpoint_shift T hT d] using hp
  -- Shift the second coordinate and cancel its constant in the difference.
  rw [← centered_bridge_normalized_difference_law T hT]
  change _ = (μ.prod μ).map D
  calc
    _ = (μ.prod (μ.map S)).map F := by
      rw [← hp', Measure.map_map mF MeasurableEquiv.finTwoArrow.measurable]
      rfl
    _ = (μ.prod μ).map (F ∘ Prod.map id S) := by
      conv_lhs => rw [show μ = μ.map id by rw [Measure.map_id],
        Measure.map_prod_map _ _ measurable_id mS, Measure.map_map mF (measurable_id.prodMap mS)]
      rw [Measure.map_id]
    _ = (μ.prod μ).map D := by
      congr 1
      funext p
      ext u
      simp [F, D, S, div_eq_mul_inv]
      ring

/-- The strict lower-wall survival probability, from `brownian_chamber_bridge_ratio`
and `ch_bridge_pair_centered_difference_law` (Corwin–Hammond Lemma 2.11). -/
theorem ch_centered_bridge_strict_survival (T : ℝ≥0) (hT : (0 : ℝ) < T) (a : ℝ) (ha : 0 < a) :
    (brownianBridgeLaw hT 0 0 standardWienerPathLaw : Measure C(Set.Icc (0 : ℝ) (T : ℝ), ℝ))
      {p | ∀ t, -a < p t} = ENNReal.ofReal (1 - Real.exp (-2 * a ^ 2 / T)) := by
  let d := Real.sqrt 2 * a
  let μ := (Measure.pi fun i : Fin 2 => (brownianBridgeLaw hT (![0,d] i) (![0,d] i)
    standardWienerPathLaw : Measure C(Set.Icc (0 : ℝ) (T : ℝ), ℝ)))
  let F := fun X : Fin 2 → C(Set.Icc (0 : ℝ) (T : ℝ), ℝ) =>
    (1 / Real.sqrt 2 : ℝ) • (X 1 - X 0) - ContinuousMap.const _ (d / Real.sqrt 2)
  -- The endpoint pair is ordered, and compactness makes strict survival open.
  have hd : 0 < d := mul_pos (Real.sqrt_pos.2 (by norm_num)) ha
  have hx : StrictMono (![0,d] : Fin 2 → ℝ) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all
  have hm : MeasurableSet {p : C(Set.Icc (0 : ℝ) (T : ℝ), ℝ) | ∀ t, -a < p t} := by
    apply IsOpen.measurableSet
    simpa [Set.range_subset_iff] using
      (ContinuousMap.isOpen_setOfPred_range_subset (X := Set.Icc (0 : ℝ) (T : ℝ))
        (show IsOpen (Set.Ioi (-a)) from isOpen_Ioi))
  have hs : d / Real.sqrt 2 = a := by
    dsimp [d]; field_simp
  -- The normalized difference pulls strict lower-wall survival back to ordering.
  have hpre : F ⁻¹' {p | ∀ t, -a < p t} =
      {X | ∀ t, StrictMono (fun i => X i t)} := by
    ext X
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, F, ContinuousMap.sub_apply,
      ContinuousMap.smul_apply, ContinuousMap.const_apply, smul_eq_mul, hs]
    constructor
    · intro h t i j hij
      have hp := h t
      have hr : 0 < (1 / Real.sqrt 2 : ℝ) := by positivity
      have h01 : X 0 t < X 1 t := by nlinarith
      fin_cases i <;> fin_cases j <;> simp_all
    · intro h t
      have hp := h t (show (0 : Fin 2) < 1 by decide)
      have hr : 0 < (1 / Real.sqrt 2 : ℝ) := by positivity
      nlinarith
  -- Transfer survival to the chamber ratio and cancel the positive density.
  have hr := brownian_chamber_bridge_ratio T hT (![0,d]) (![0,d]) hx hx
  change μ {X | ∀ t, StrictMono (fun i => X i t)} = _ at hr
  have hmap := ch_bridge_pair_centered_difference_law T hT d
  change μ.map F = _ at hmap
  rw [← hmap, Measure.map_apply (by fun_prop : Measurable F) hm, hpre, hr]
  have hpos : 0 < gaussianPDFReal 0 T 0 := gaussianPDFReal_pos 0 T 0 (by exact_mod_cast hT.ne')
  simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [show gaussianPDFReal d T d = gaussianPDFReal 0 T 0 by simp [gaussianPDFReal_def]]
  change ENNReal.ofReal (Matrix.det (Matrix.of fun i j : Fin 2 => gaussianPDFReal (![0, Real.sqrt 2
    * a] i) T (![0, Real.sqrt 2 * a] j))) / _ = _
  rw [ch_bridge_maximum_two_row_det]
  rw [ENNReal.ofReal_mul (sq_nonneg _)]
  rw [show gaussianPDFReal 0 T 0 * gaussianPDFReal 0 T 0 = (gaussianPDFReal 0 T 0) ^ 2 by ring]
  rw [ENNReal.div_eq_inv_mul, ← mul_assoc, ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr
    (sq_pos_of_pos hpos)).ne' ENNReal.ofReal_ne_top, one_mul]


/-- Strict crossing and crossing with equality have equal mass, by
`centered_bridge_drift_no_touch` (Corwin–Hammond Corollary 2.9). -/
theorem ch_centered_bridge_strict_crossing_eq (T : ℝ≥0) (hT : (0 : ℝ) < T) (a : ℝ) (ha : 0 < a) :
    (brownianBridgeLaw hT 0 0 standardWienerPathLaw : Measure C(Set.Icc (0 : ℝ) (T : ℝ), ℝ))
      {p | ∃ t, p t < -a} =
    (brownianBridgeLaw hT 0 0 standardWienerPathLaw : Measure C(Set.Icc (0 : ℝ) (T : ℝ), ℝ))
      {p | ¬ ∀ t, -a < p t} := by
  let W := (standardWienerPathLaw : Measure NonnegativePath)
  let B := brownianBridgePath hT 0 0
  have hs : MeasurableSet {p : C(Set.Icc (0 : ℝ) (T : ℝ), ℝ) | ∃ t, p t < -a} := by
    apply IsOpen.measurableSet
    simp only [Set.ofPred_exists]
    exact isOpen_iUnion fun t => isOpen_lt (continuous_eval_const t) continuous_const
  have hm : MeasurableSet {p : C(Set.Icc (0 : ℝ) (T : ℝ), ℝ) | ¬ ∀ t, -a < p t} := by
    apply MeasurableSet.compl
    change MeasurableSet {p : C(Set.Icc (0 : ℝ) (T : ℝ), ℝ) | ∀ t, -a < p t}
    apply IsOpen.measurableSet
    simpa [Set.range_subset_iff] using
      (ContinuousMap.isOpen_setOfPred_range_subset (X := Set.Icc (0 : ℝ) (T : ℝ))
        (show IsOpen (Set.Ioi (-a)) from isOpen_Ioi))
  change W.map B _ = W.map B _
  rw [Measure.map_apply (measurable_brownianBridgePath hT 0 0) hs,
    Measure.map_apply (measurable_brownianBridgePath hT 0 0) hm]
  apply measure_congr
  -- A bridge above the negative wall -a can touch it only on a null event.
  have hn := centered_bridge_drift_no_touch T hT (ContinuousMap.const _ a) 1 one_pos
  have hne : ∀ᵐ w ∂W, ¬ ((∀ u, 0 ≤ a + B w u) ∧
      ∃ u : Set.Icc (0 : ℝ) (T : ℝ), 0 < (u : ℝ) ∧ (u : ℝ) < T ∧ a + B w u = 0) := by
    apply ae_iff.mpr
    simpa only [W, B, ContinuousMap.const_apply, one_mul, not_not] using hn
  filter_upwards [hne, standardWienerPathLaw_isBrownian.eval_zero_ae_eq_zero] with w hw hw0
  simp only [Set.mem_preimage, Set.mem_ofPred_eq]
  apply propext
  constructor
  · rintro ⟨t, ht⟩ h
    exact (not_lt_of_ge (le_of_lt (h t))) ht
  · intro h
    by_contra hn'
    have hnon : ∀ u, 0 ≤ a + B w u := by
      intro u
      have hbound : -a ≤ B w u := le_of_not_gt (fun hh => hn' ⟨u, hh⟩)
      linarith
    have hex : ∃ u, B w u ≤ -a := by simpa only [not_forall, not_lt] using h
    obtain ⟨u, hu⟩ := hex
    have heq : a + B w u = 0 := by have := hnon u; linarith
    -- The sampled bridge has zero endpoints, so contact is interior.
    have h0 : (u : ℝ) ≠ 0 := by
      intro hu0
      have : B w u = 0 := by
        have hu : u = ⟨0, by exact ⟨le_rfl, hT.le⟩⟩ := Subtype.ext hu0
        subst u
        exact brownianBridgePath_start hT 0 0 w hw0
      linarith
    have hT' : (u : ℝ) ≠ T := by
      intro huT
      have : B w u = 0 := by
        have hu : u = ⟨T, by exact ⟨T.2, le_rfl⟩⟩ := Subtype.ext huT
        subst u
        exact brownianBridgePath_end hT 0 0 w
      linarith
    exact hw ⟨hnon, u, lt_of_le_of_ne u.property.1 (Ne.symm h0),
      lt_of_le_of_ne u.property.2 hT', heq⟩


/-- The strict maximum tail of a centered bridge, from
`ch_centered_bridge_strict_survival` and `centered_bridge_drift_no_touch`
(Corwin–Hammond Lemma 2.11). -/
theorem ch_centered_bridge_maximum_tail (T : ℝ≥0) (hT : (0 : ℝ) < T) (a : ℝ) (ha : 0 < a) :
    (brownianBridgeLaw hT 0 0 standardWienerPathLaw : Measure C(Set.Icc (0 : ℝ) (T : ℝ), ℝ))
      {p | ∃ t, a < p t} = ENNReal.ofReal (Real.exp (-2 * a ^ 2 / T)) := by
  let μ : Measure C(Set.Icc (0 : ℝ) (T : ℝ), ℝ) := brownianBridgeLaw hT 0 0 standardWienerPathLaw
  have hs : MeasurableSet {p : C(Set.Icc (0 : ℝ) (T : ℝ), ℝ) | ∃ t, p t < -a} := by
    apply IsOpen.measurableSet
    simp only [Set.ofPred_exists]
    exact isOpen_iUnion fun t => isOpen_lt (continuous_eval_const t) continuous_const
  have hm : MeasurableSet {p : C(Set.Icc (0 : ℝ) (T : ℝ), ℝ) | ∀ t, -a < p t} := by
    apply IsOpen.measurableSet
    simpa [Set.range_subset_iff] using
      (ContinuousMap.isOpen_setOfPred_range_subset (X := Set.Icc (0 : ℝ) (T : ℝ))
        (show IsOpen (Set.Ioi (-a)) from isOpen_Ioi))
  -- Negation converts lower crossings into the requested upper maximum.
  have hneg := ch_centered_bridge_negation T hT
  change μ.map (fun p => -p) = μ at hneg
  have hsym : μ {p | ∃ t, a < p t} = μ {p | ∃ t, p t < -a} := by
    rw [← hneg, Measure.map_apply (by fun_prop) hs]
    congr 1
    ext p
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, ContinuousMap.neg_apply]
    constructor <;> rintro ⟨t, ht⟩ <;> exact ⟨t, by linarith⟩
  change μ _ = _
  -- Complement survival and simplify the exponential probability.
  rw [hsym, ch_centered_bridge_strict_crossing_eq T hT a ha]
  change μ ({p | ∀ t, -a < p t}ᶜ) = _
  rw [measure_compl hm (measure_ne_top μ _), measure_univ, ch_centered_bridge_strict_survival T hT a
    ha]
  rw [ENNReal.ofReal_sub 1 (Real.exp_nonneg _), ENNReal.ofReal_one]
  rw [ENNReal.sub_sub_cancel (by simp) ?_]
  exact ENNReal.ofReal_le_one.mpr (Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (sq_nonneg a)) hT.le))

/-- The height `sqrt T` maximum tail in Corwin–Hammond Lemma 2.11,
by `ch_centered_bridge_maximum_tail`. -/
theorem ch_centered_bridge_maximum_tail_sqrt (T : ℝ≥0) (hT : (0 : ℝ) < T) :
    (brownianBridgeLaw hT 0 0 standardWienerPathLaw : Measure C(Set.Icc (0 : ℝ) (T : ℝ), ℝ))
      {p | ∃ t, Real.sqrt T < p t} = ENNReal.ofReal (Real.exp (-2)) := by
  rw [ch_centered_bridge_maximum_tail T hT (Real.sqrt T) (Real.sqrt_pos.2 hT),
    Real.sq_sqrt hT.le]
  congr 2
  field_simp

end PathLaws.DL
