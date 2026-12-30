/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianMixedRectangleMGF
import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianWrongExitProbability
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic

/-!
# Wrong exits on the coupled Brownian rectangle

Brownian tail route, Step 3, using the stationary rectangle
`eq:BDPstatcoupling` and the two-boundary comparison of EJS `PGeoInStep`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped BigOperators NNReal

namespace PathLaws.DL

/-- Divide the vertical inputs by a positive rate, keeping every Brownian
coordinate fixed (Brownian tail route, Step 3; `eq:BDPstatcoupling`). -/
noncomputable def rectangleVerticalRescaling (n : ℕ+) (b : ℝ) (_hb : 0 < b)
    (eg : (Fin n.val → ℝ) × (Fin (n.val + 1) → C(ℝ≥0, ℝ))) :=
  (fun i => eg.1 i / b, eg.2)

/-- The horizontal maximum is the accepted last-passage readout on the
same weak tuples, with drift adjusted on row zero (`eq:BDPstatcoupling`). -/
noncomputable def rectangleHorizontalValue (n : ℕ+) (a : ℝ) (T : ℝ≥0)
    (g : Fin (n.val + 1) → C(ℝ≥0, ℝ)) : ℝ :=
  lastPassage (rateOneHorizontalProfiles n (rectangleDriftInputs n a g))
    (horizontalInterval T T.val_nonneg)

/-- The vertical maximum uses exactly the nonempty set of accepted forward
prefix branches and positive-row profiles (`eq:BDPstatcoupling`). -/
noncomputable def rectangleVerticalValue (n : ℕ+) (b : ℝ) (_hb : 0 < b) (T : ℝ≥0)
    (eg : (Fin n.val → ℝ) × (Fin (n.val + 1) → C(ℝ≥0, ℝ))) : ℝ :=
  sSup (Set.range fun q : {q : Fin (n.val + 1) // q < Fin.last n.val} =>
    (∑ i : Fin (n.val - q.val.val), eg.1 ⟨i.val, by omega⟩ / b) +
      lastPassage (rateOneVerticalProfiles n eg.2 q.val) (horizontalInterval T T.val_nonneg))

/-- The actual two-rate rectangle on the common rate-one input
(Brownian tail route, Step 3). -/
noncomputable def coupledRectangleValue (n : ℕ+) (a b : ℝ) (hb : 0 < b) (T : ℝ≥0)
    (eg : (Fin n.val → ℝ) × (Fin (n.val + 1) → C(ℝ≥0, ℝ))) : ℝ :=
  rateRectangleValue n a T (rectangleVerticalRescaling n b hb eg)

private theorem vertical_nonempty (n : ℕ+) :
    Nonempty {q : Fin (n.val + 1) // q < Fin.last n.val} :=
  ⟨⟨0, by change 0 < n.val; exact n.pos⟩⟩

/-- Vertical-only rescaling is measurable (Brownian tail route, Step 3). -/
theorem measurable_rectangleVerticalRescaling (n : ℕ+) (b : ℝ) (hb : 0 < b) :
    Measurable (rectangleVerticalRescaling n b hb) := by
  apply Measurable.prodMk
  · apply measurable_pi_iff.mpr
    intro i
    have he : Measurable (fun e : Fin n.val → ℝ => e i) := measurable_pi_apply i
    exact (he.comp measurable_fst).div_const b
  · exact measurable_snd

/-- Measurability of the horizontal readout follows from profile evaluations,
without choosing maximizing paths (`eq:BDPstatcoupling`). -/
theorem measurable_rectangleHorizontalValue (n : ℕ+) (a : ℝ) (T : ℝ≥0) :
    Measurable (rectangleHorizontalValue n a T) := by
  have hd : Continuous (rectangleDriftInputs n a) :=
    continuous_pi fun i => (continuous_apply i).add continuous_const
  have hh : Continuous (rateOneHorizontalProfiles n) := by
    apply continuous_pi
    intro i
    exact ((ContinuousMap.continuous_precomp
      ⟨Real.toNNReal, continuous_real_toNNReal⟩).comp (continuous_apply i)).add
        continuous_const
  exact (measurable_lastPassage_profiles _).comp (hh.comp hd).measurable

/-- The finite vertical maximum is measurable through its accepted profile
readouts, including rank one (`eq:BDPstatcoupling`). -/
theorem measurable_rectangleVerticalValue (n : ℕ+) (b : ℝ) (hb : 0 < b) (T : ℝ≥0) :
    Measurable (rectangleVerticalValue n b hb T) := by
  classical
  have := vertical_nonempty n
  let f := fun (q : {q : Fin (n.val + 1) // q < Fin.last n.val})
    (eg : (Fin n.val → ℝ) × (Fin (n.val + 1) → C(ℝ≥0, ℝ))) =>
      (∑ i : Fin (n.val - q.val.val), eg.1 ⟨i.val, by omega⟩ / b) +
        lastPassage (rateOneVerticalProfiles n eg.2 q.val) (horizontalInterval T T.val_nonneg)
  have hf (q) : Measurable (f q) := by
    have hv : Continuous (fun g => rateOneVerticalProfiles n g q.val) := by
      apply continuous_pi
      intro j
      exact (ContinuousMap.continuous_precomp
        ⟨Real.toNNReal, continuous_real_toNNReal⟩).comp (continuous_apply _)
    change Measurable (fun eg : (Fin n.val → ℝ) × (Fin (n.val + 1) → C(ℝ≥0, ℝ)) =>
      (∑ i : Fin (n.val - q.val.val),
      eg.1 ⟨i.val, by omega⟩ / b) + _)
    apply Measurable.add
    · apply Finset.measurable_sum
      intro i _
      have hx : Measurable (fun eg : (Fin n.val → ℝ) × (Fin (n.val + 1) → C(ℝ≥0, ℝ)) =>
          eg.1 (⟨i.val, by omega⟩ : Fin n.val)) :=
        (measurable_pi_apply _).comp measurable_fst
      exact hx.div_const b
    · exact (measurable_lastPassage_profiles _).comp (hv.measurable.comp measurable_snd)
  have he : rectangleVerticalValue n b hb T = Finset.univ.sup' Finset.univ_nonempty f := by
    funext eg
    rw [Finset.sup'_apply, Finset.sup'_eq_csSup_image]
    simp only [rectangleVerticalValue, Finset.coe_univ, Set.image_univ, f]
  rw [he]
  exact Finset.measurable_sup' _ (fun q _ => hf q)

/-- The common-input rectangle is measurable (Brownian tail route, Step 3). -/
theorem measurable_coupledRectangleValue (n : ℕ+) (a b : ℝ) (hb : 0 < b) (T : ℝ≥0) :
    Measurable (coupledRectangleValue n a b hb T) :=
  (measurable_rateRectangleValue n a T).comp (measurable_rectangleVerticalRescaling n b hb)

private theorem verticalProfiles_drift (n : ℕ+) (a : ℝ)
    (g : Fin (n.val + 1) → C(ℝ≥0, ℝ))
    (q : {q : Fin (n.val + 1) // q < Fin.last n.val}) :
    rateOneVerticalProfiles n (rectangleDriftInputs n a g) q.val =
      rateOneVerticalProfiles n g q.val := by
  funext j
  have hi : (⟨n.val - q.val.val + j.val, by omega⟩ : Fin (n.val + 1)) ≠ 0 := by
    intro h
    have := congrArg Fin.val h
    have hq : q.val.val < n.val := q.property
    simp only [Fin.val_zero] at this
    omega
  simp only [rateOneVerticalProfiles, rectangleDriftInputs, hi, ite_false, add_zero]

/-- The literal rectangle maximum splits into its horizontal and vertical
parts; vertical branches do not depend on horizontal drift
(`eq:BDPstatcoupling`; Brownian tail route, Step 3). -/
theorem coupledRectangleValue_eq_max (n : ℕ+) (a b : ℝ) (hb : 0 < b) (T : ℝ≥0)
    (eg : (Fin n.val → ℝ) × (Fin (n.val + 1) → C(ℝ≥0, ℝ))) :
    coupledRectangleValue n a b hb T eg =
      max (rectangleHorizontalValue n a T eg.2) (rectangleVerticalValue n b hb T eg) := by
  have := vertical_nonempty n
  unfold coupledRectangleValue rateRectangleValue rateOneRectangleValue
  simp only [rectangleVerticalRescaling, verticalProfiles_drift]
  exact csSup_insert (Set.finite_range _).bddAbove (Set.range_nonempty _)

private theorem endpoint_nonneg {k : ℕ} (T : ℝ≥0)
    (γ : jumpSimplex k (horizontalInterval T T.val_nonneg)) (j : Fin (k + 2)) :
    0 ≤ Simplex.withEndpoints k 0 (T : ℝ) γ.val j := by
  refine Fin.cases ?_ (fun i => ?_) j
  · simp only [Simplex.withEndpoints, Fin.cons_zero, le_refl]
  · refine Fin.lastCases ?_ (fun i => ?_) i
    · simpa only [Simplex.withEndpoints, Fin.cons_succ, Fin.snoc_last] using (NNReal.coe_nonneg T)
    · simpa only [Simplex.withEndpoints, Fin.cons_succ, Fin.snoc_castSucc,
        horizontalInterval] using γ.property.1.1 i

/-- Increasing horizontal drift increases the literal horizontal maximum:
row zero is used for a nonnegative duration on each weak tuple
(`eq:BDPstatcoupling`; Brownian tail route, Step 3). -/
theorem rectangleHorizontalValue_mono (n : ℕ+) (T : ℝ≥0)
    (g : Fin (n.val + 1) → C(ℝ≥0, ℝ)) {a c : ℝ} (hac : a ≤ c) :
    rectangleHorizontalValue n a T g ≤ rectangleHorizontalValue n c T g := by
  -- Compare each path on the same weak tuple, without selecting a maximizer.
  have hl (γ : jumpSimplex n.val (horizontalInterval T T.val_nonneg)) :
      pathLength (rateOneHorizontalProfiles n (rectangleDriftInputs n a g))
        (horizontalInterval T T.val_nonneg) γ ≤
      pathLength (rateOneHorizontalProfiles n (rectangleDriftInputs n c g))
        (horizontalInterval T T.val_nonneg) γ := by
    apply Finset.sum_le_sum
    intro j _
    change (rateOneHorizontalProfiles n (rectangleDriftInputs n a g) j
      (Simplex.withEndpoints n.val 0 (T : ℝ) γ.val j.succ) -
      rateOneHorizontalProfiles n (rectangleDriftInputs n a g) j
      (Simplex.withEndpoints n.val 0 (T : ℝ) γ.val j.castSucc)) ≤
      (rateOneHorizontalProfiles n (rectangleDriftInputs n c g) j
      (Simplex.withEndpoints n.val 0 (T : ℝ) γ.val j.succ) -
      rateOneHorizontalProfiles n (rectangleDriftInputs n c g) j
      (Simplex.withEndpoints n.val 0 (T : ℝ) γ.val j.castSucc))
    simp only [rateOneHorizontalProfiles, rectangleDriftInputs,
      add_apply, ContinuousMap.comp_apply, ContinuousMap.coe_mk]
    by_cases hj : j = 0
    · subst j
      simp only [ite_true, ContinuousMap.coe_mk, ContinuousMap.id_apply,
        Simplex.withEndpoints, Fin.castSucc_zero, Fin.cons_zero,
        Real.toNNReal_zero, NNReal.coe_zero, mul_zero, add_zero]
      have ht := endpoint_nonneg T γ (0 : Fin (n.val + 1)).succ
      simp only [Simplex.withEndpoints] at ht
      rw [Real.coe_toNNReal _ ht]
      nlinarith only [mul_nonneg (sub_nonneg.mpr hac) ht]
    · simp only [hj, ite_false, zero_apply, add_zero, le_refl]
  -- Compactness bounds both ranges, so their real suprema preserve this order.
  exact csSup_le (pathLength_range_compact_bounded_ordinary _ _).1 (by
    rintro _ ⟨γ, rfl⟩
    exact (hl γ).trans (le_csSup (pathLength_range_compact_bounded_ordinary _ _).2.2.1
      (Set.mem_range_self γ)))

/-- With nonnegative exponential inputs, increasing the positive vertical
rate decreases every forward-prefix branch and its maximum
(`eq:BDPstatcoupling`; Brownian tail route, Step 3). -/
theorem rectangleVerticalValue_antitone (n : ℕ+) (T : ℝ≥0)
    (eg : (Fin n.val → ℝ) × (Fin (n.val + 1) → C(ℝ≥0, ℝ)))
    (he : ∀ i, 0 ≤ eg.1 i) {b c : ℝ} (hb : 0 < b) (hc : 0 < c) (hbc : b ≤ c) :
    rectangleVerticalValue n c hc T eg ≤ rectangleVerticalValue n b hb T eg := by
  have := vertical_nonempty n
  apply csSup_le (Set.range_nonempty _)
  rintro _ ⟨q, rfl⟩
  apply le_trans (b := (∑ i : Fin (n.val - q.val.val),
    eg.1 ⟨i.val, by omega⟩ / b) +
      lastPassage (rateOneVerticalProfiles n eg.2 q.val) (horizontalInterval T T.val_nonneg))
  · exact add_le_add (Finset.sum_le_sum (fun i _ =>
      div_le_div_of_nonneg_left (he _) hb hbc)) le_rfl
  · exact le_csSup (Set.finite_range _).bddAbove (Set.mem_range_self q)

/-- Vertical rescaling alone changes the exponential rate and fixes the
Brownian factor. This is the first marginal of the accepted product dilation
at equal rates (Brownian tail route, Step 3). -/
theorem rectangle_input_map_verticalRescaling (n : ℕ+) (b : ℝ) (hb : 0 < b)
    (P : Measure (StationaryOCY.LastPassageModel n.val)) [IsProbabilityMeasure P]
    (hB : ∀ i, PathLaws.IsTwoSidedBrownianReal (fun M => M.val i) P)
    (hind : iIndepFun (fun i => fun M : StationaryOCY.LastPassageModel n.val => M.val i) P) :
    ((Measure.pi (fun _ : Fin n.val => expMeasure 1)).prod
      (rectangleBrownianInputLaw n P)).map (rectangleVerticalRescaling n b hb) =
    (Measure.pi (fun _ : Fin n.val => expMeasure b)).prod (rectangleBrownianInputLaw n P) := by
  let ν := rectangleBrownianInputLaw n P
  have : IsProbabilityMeasure ν := isProbabilityMeasure_rectangleBrownianInputLaw n P hB hind
  have := isProbabilityMeasure_expMeasure (show (0 : ℝ) < 1 by norm_num)
  let E : (Fin n.val → ℝ) → (Fin n.val → ℝ) := fun e i => e i / b
  have hE : Measurable E := by
    apply measurable_pi_iff.mpr
    intro i
    have hx : Measurable (fun e : Fin n.val → ℝ => e i) := measurable_pi_apply i
    exact hx.div_const b
  -- Take the first marginal of the full parabolic dilation.
  have hd : ((Measure.pi (fun _ : Fin n.val => expMeasure 1)).prod ν).map
      (rectangleInputDilation n b hb) = (Measure.pi (fun _ : Fin n.val => expMeasure b)).prod ν
        := by
    simpa only [ν, rectangleBrownianInputLaw, div_self hb.ne'] using
      rectangle_input_map_dilate n b b hb hb P hB hind
  have hm := congrArg (fun m => m.map Prod.fst) hd
  rw [Measure.map_map measurable_fst (measurable_rectangleInputDilation n b hb),
    Measure.map_fst_prod, measure_univ, one_smul] at hm
  change ((Measure.pi (fun _ : Fin n.val => expMeasure 1)).prod ν).map
    (E ∘ Prod.fst) = _ at hm
  rw [← Measure.map_map hE measurable_fst, Measure.map_fst_prod,
    measure_univ, one_smul] at hm
  -- Reassemble with the identity on the unchanged Brownian coordinates.
  change ((Measure.pi (fun _ : Fin n.val => expMeasure 1)).prod ν).map (Prod.map E id) = _
  rw [← Measure.map_prod_map _ _ hE measurable_id, hm, Measure.map_id]

/-- The first marginal of the common input has nonnegative exponential
coordinates (Brownian tail route, Step 3). -/
theorem rectangle_input_ae_nonneg (n : ℕ+)
    (P : Measure (StationaryOCY.LastPassageModel n.val)) [IsProbabilityMeasure P]
    (hB : ∀ i, PathLaws.IsTwoSidedBrownianReal (fun M => M.val i) P)
    (hind : iIndepFun (fun i => fun M : StationaryOCY.LastPassageModel n.val => M.val i) P) :
    ∀ᵐ eg ∂(Measure.pi (fun _ : Fin n.val => expMeasure 1)).prod
      (rectangleBrownianInputLaw n P), ∀ i, 0 ≤ eg.1 i := by
  have : IsProbabilityMeasure (rectangleBrownianInputLaw n P) :=
    isProbabilityMeasure_rectangleBrownianInputLaw n P hB hind
  have := isProbabilityMeasure_expMeasure (show (0 : ℝ) < 1 by norm_num)
  have hs : ∀ᵐ x ∂expMeasure 1, 0 ≤ x := by
    apply (ae_withDensity_iff (measurable_gammaPDFReal 1 1).ennreal_ofReal).mpr
    exact Filter.Eventually.of_forall fun x hx => le_of_not_gt (fun hn =>
      hx (gammaPDF_of_neg hn))
  have hp : ∀ᵐ e ∂Measure.pi (fun _ : Fin n.val => expMeasure 1), ∀ i, 0 ≤ e i := by
    apply ae_all_iff.mpr
    intro i
    exact (measurePreserving_eval (fun _ : Fin n.val => expMeasure 1) i).quasiMeasurePreserving.ae
      hs
  exact measurePreserving_fst.quasiMeasurePreserving.ae hp

/-- The integrated Brownian tail rate between positive endpoints. -/
theorem brownian_rate_integral (T m : ℝ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    IntervalIntegrable (fun u : ℝ => T * u + m / u) volume a b ∧
    (∫ u in a..b, T * u + m / u) =
      T / 2 * (b ^ 2 - a ^ 2) + m * Real.log (b / a) := by
  refine ⟨PathLaws.LastPassage.brownian_rate_intervalIntegrable T m ha hb, ?_⟩
  -- Integrate u and 1/u only on positive endpoints.
  have hi : IntervalIntegrable (fun u : ℝ => u) volume a b :=
    continuous_id.intervalIntegrable a b
  have hc : ContinuousOn (fun u : ℝ => u⁻¹) (Set.uIcc a b) :=
    continuousOn_id.inv₀ (fun u hu => ne_of_gt (lt_of_lt_of_le (lt_min ha hb) hu.1))
  have hj := hc.intervalIntegrable (μ := (volume : Measure ℝ))
  change (∫ u in a..b, T * u + m * u⁻¹) = _
  rw [intervalIntegral.integral_add (hi.const_mul T) (hj.const_mul m),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_id, integral_inv_of_pos ha hb]
  ring

private theorem coupled_moment (n : ℕ+) (T : ℝ≥0) (a b : ℝ) (ha : 0 < a) (hb : 0 < b)
    (P : Measure (StationaryOCY.LastPassageModel n.val)) [IsProbabilityMeasure P]
    (hB : ∀ i, PathLaws.IsTwoSidedBrownianReal (fun M => M.val i) P)
    (hind : iIndepFun (fun i => fun M : StationaryOCY.LastPassageModel n.val => M.val i) P) :
    let μ₁ := (Measure.pi (fun _ : Fin n.val => expMeasure 1)).prod (rectangleBrownianInputLaw n P)
    IntervalIntegrable (fun u : ℝ => (T : ℝ) * u + (n.val : ℝ) / u) volume a b ∧
    Integrable (fun eg => Real.exp ((b - a) * coupledRectangleValue n a b hb T eg)) μ₁ ∧
      (∫ eg, Real.exp ((b - a) * coupledRectangleValue n a b hb T eg) ∂μ₁) =
        Real.exp (∫ u in a..b, (T : ℝ) * u + (n.val : ℝ) / u) := by
  -- Transport the exact signed MGF, including its integrability.
  have hm := integrable_integral_log_exp_rateRectangleValue n T a b ha hb P hB hind
  have hmap := rectangle_input_map_verticalRescaling n b hb P hB hind
  have hf : Measurable (fun eg => Real.exp ((b - a) * rateRectangleValue n a T eg)) :=
    ((measurable_rateRectangleValue n a T).const_mul (b - a)).exp
  have hint : Integrable (fun eg => Real.exp ((b - a) * coupledRectangleValue n a b hb T eg))
      ((Measure.pi (fun _ : Fin n.val => expMeasure 1)).prod (rectangleBrownianInputLaw n P)) := by
    apply (integrable_map_measure hf.aestronglyMeasurable
      (measurable_rectangleVerticalRescaling n b hb).aemeasurable).mp
    rw [hmap]
    exact hm.1
  refine ⟨(brownian_rate_integral (T : ℝ) (n.val : ℝ) ha hb).1, hint, ?_⟩
  unfold coupledRectangleValue
  rw [← integral_map (measurable_rectangleVerticalRescaling n b hb).aemeasurable
    hf.aestronglyMeasurable, hmap, hm.2.1, (brownian_rate_integral _ _ ha hb).2]

/-- On a horizontal win, increasing the drift and weakening the vertical
boundary preserves the same horizontal maximum, with ties included
(Brownian tail route, Step 3; EJS `PGeoInStep`). -/
theorem coupledRectangleValue_agree_horizontal (n : ℕ+) (T : ℝ≥0)
    (eg : (Fin n.val → ℝ) × (Fin (n.val + 1) → C(ℝ≥0, ℝ)))
    (he : ∀ i, 0 ≤ eg.1 i) {r a b : ℝ} (hr : 0 < r) (hb : 0 < b)
    (hra : r ≤ a) (hrb : r ≤ b)
    (hwin : rectangleVerticalValue n r hr T eg ≤ rectangleHorizontalValue n r T eg.2) :
    coupledRectangleValue n a b hb T eg = coupledRectangleValue n a r hr T eg := by
  have hh := rectangleHorizontalValue_mono n T eg.2 hra
  have hv := rectangleVerticalValue_antitone n T eg he hr hb hrb
  rw [coupledRectangleValue_eq_max, coupledRectangleValue_eq_max,
    max_eq_left (hv.trans (hwin.trans hh)), max_eq_left (hwin.trans hh)]

/-- On a vertical win, lowering the horizontal drift and strengthening the
vertical boundary preserves the same vertical maximum, with ties included
(Brownian tail route, Step 3; EJS `PGeoInStep`). -/
theorem coupledRectangleValue_agree_vertical (n : ℕ+) (T : ℝ≥0)
    (eg : (Fin n.val → ℝ) × (Fin (n.val + 1) → C(ℝ≥0, ℝ)))
    (he : ∀ i, 0 ≤ eg.1 i) {r a b : ℝ} (hr : 0 < r) (hb : 0 < b)
    (har : a ≤ r) (hbr : b ≤ r)
    (hwin : rectangleHorizontalValue n r T eg.2 ≤ rectangleVerticalValue n r hr T eg) :
    coupledRectangleValue n a b hb T eg = coupledRectangleValue n r b hb T eg := by
  have hh := rectangleHorizontalValue_mono n T eg.2 har
  have hv := rectangleVerticalValue_antitone n T eg he hb hr hbr
  rw [coupledRectangleValue_eq_max, coupledRectangleValue_eq_max,
    max_eq_right (hh.trans (hwin.trans hv)), max_eq_right (hwin.trans hv)]

private theorem characteristic (n : ℕ+) (T : ℝ≥0) (hT : 0 < T) :
    0 < Real.sqrt ((n.val : ℝ) / (T : ℝ)) ∧
      (T : ℝ) * Real.sqrt ((n.val : ℝ) / (T : ℝ)) ^ 2 = (n.val : ℝ) := by
  have hn : 0 < (n.val : ℝ) := by exact_mod_cast n.pos
  have ht : 0 < (T : ℝ) := hT
  refine ⟨Real.sqrt_pos.2 (div_pos hn ht), ?_⟩
  rw [Real.sq_sqrt (div_pos hn ht).le, mul_div_cancel₀ _ ht.ne']

/-- Below the characteristic rate, a horizontal win on the actual Brownian
rectangle has the cubic probability bound, including ties
(Brownian tail route, Step 3; EJS `PGeoInStep`). -/
theorem brownian_concrete_wrong_exit_probability_below (n : ℕ+) (T : ℝ≥0) (hT : 0 < T)
    (P : Measure (StationaryOCY.LastPassageModel n.val)) [IsProbabilityMeasure P]
    (hB : ∀ i, PathLaws.IsTwoSidedBrownianReal (fun M => M.val i) P)
    (hind : iIndepFun (fun i => fun M : StationaryOCY.LastPassageModel n.val => M.val i) P)
    (δ : ℝ) (hδ : 0 < δ) (hδα : δ ≤ Real.sqrt ((n.val : ℝ) / (T : ℝ)) / 2) :
    let α := Real.sqrt ((n.val : ℝ) / (T : ℝ))
    let r := α - δ
    let hr : 0 < r := by exact sub_pos.mpr (hδα.trans_lt (half_lt_self (characteristic n T hT).1))
    let μ₁ := (Measure.pi (fun _ : Fin n.val => expMeasure 1)).prod (rectangleBrownianInputLaw n P)
    μ₁.real {eg | rectangleVerticalValue n r hr T eg ≤ rectangleHorizontalValue n r T eg.2} ≤
      Real.exp (-(T : ℝ) * δ ^ 3 / (128 * α)) := by
  dsimp only
  let α := Real.sqrt ((n.val : ℝ) / (T : ℝ))
  change δ ≤ α / 2 at hδα
  obtain ⟨hα, hchar⟩ := characteristic n T hT
  change 0 < α at hα
  change (T : ℝ) * α ^ 2 = (n.val : ℝ) at hchar
  let r := α - δ
  let ℓ := δ / 4
  have hr : 0 < r := by dsimp [r]; linarith only [hα, hδα]
  have hℓ : 0 < ℓ := by dsimp [ℓ]; positivity
  have ha : 0 < r + ℓ := by linarith only [hr, hℓ]
  have hb : 0 < r + 2 * ℓ := by linarith only [hr, hℓ]
  let μ₁ := (Measure.pi (fun _ : Fin n.val => expMeasure 1)).prod (rectangleBrownianInputLaw n P)
  have : IsProbabilityMeasure (rectangleBrownianInputLaw n P) :=
    isProbabilityMeasure_rectangleBrownianInputLaw n P hB hind
  have := isProbabilityMeasure_expMeasure (show (0 : ℝ) < 1 by norm_num)
  let E := {eg | rectangleVerticalValue n r hr T eg ≤ rectangleHorizontalValue n r T eg.2}
  have hE : MeasurableSet E := measurableSet_le (measurable_rectangleVerticalValue n r hr T)
    ((measurable_rectangleHorizontalValue n r T).comp measurable_snd)
  let A := coupledRectangleValue n (r + ℓ) (r + 2 * ℓ) hb T
  let B := coupledRectangleValue n (r + ℓ) r hr T
  -- The winning horizontal branch survives both boundary comparisons, also on ties.
  have hAB : A =ᵐ[μ₁.restrict E] B := by
    filter_upwards [ae_restrict_of_ae (rectangle_input_ae_nonneg n P hB hind),
      ae_restrict_mem hE] with eg he hwin
    exact coupledRectangleValue_agree_horizontal n T eg he hr hb
      (by linarith only [hℓ]) (by linarith only [hℓ]) hwin
  -- The two exact MGF tilts have opposite signs on this common input.
  have hA := coupled_moment n T (r + ℓ) (r + 2 * ℓ) ha hb P hB hind
  have hB' := coupled_moment n T (r + ℓ) r ha hr P hB hind
  have hpos : r + 2 * ℓ - (r + ℓ) = ℓ := by ring
  have hneg : r - (r + ℓ) = -ℓ := by ring
  rw [hpos, ← hchar] at hA
  rw [hneg, ← hchar, intervalIntegral.integral_symm r (r + ℓ)] at hB'
  -- The accepted adjacent-rate estimate supplies the exact constant 1/128.
  exact (PathLaws.LastPassage.brownian_wrong_exit_probability_below μ₁ hE A B
    hT hα hδ hδα hAB hA.2.1 hB'.2.1 hA.2.2.le hB'.2.2.le).2.2

/-- Above the characteristic rate, a vertical win on the actual Brownian
rectangle has the cubic probability bound, including ties
(Brownian tail route, Step 3; EJS `PGeoInStep`). -/
theorem brownian_concrete_wrong_exit_probability_above (n : ℕ+) (T : ℝ≥0) (hT : 0 < T)
    (P : Measure (StationaryOCY.LastPassageModel n.val)) [IsProbabilityMeasure P]
    (hB : ∀ i, PathLaws.IsTwoSidedBrownianReal (fun M => M.val i) P)
    (hind : iIndepFun (fun i => fun M : StationaryOCY.LastPassageModel n.val => M.val i) P)
    (δ : ℝ) (hδ : 0 < δ) (hδα : δ ≤ Real.sqrt ((n.val : ℝ) / (T : ℝ)) / 2) :
    let α := Real.sqrt ((n.val : ℝ) / (T : ℝ))
    let r := α + δ
    let hr : 0 < r := by exact add_pos (characteristic n T hT).1 hδ
    let μ₁ := (Measure.pi (fun _ : Fin n.val => expMeasure 1)).prod (rectangleBrownianInputLaw n P)
    μ₁.real {eg | rectangleHorizontalValue n r T eg.2 ≤ rectangleVerticalValue n r hr T eg} ≤
      Real.exp (-(T : ℝ) * δ ^ 3 / (128 * α)) := by
  dsimp only
  let α := Real.sqrt ((n.val : ℝ) / (T : ℝ))
  change δ ≤ α / 2 at hδα
  obtain ⟨hα, hchar⟩ := characteristic n T hT
  change 0 < α at hα
  change (T : ℝ) * α ^ 2 = (n.val : ℝ) at hchar
  let r := α + δ
  let ℓ := δ / 4
  have hr : 0 < r := by dsimp [r]; linarith only [hα, hδ]
  have hℓ : 0 < ℓ := by dsimp [ℓ]; positivity
  have ha : 0 < r - 2 * ℓ := by dsimp [r, ℓ]; linarith only [hα, hδ]
  have hb : 0 < r - ℓ := by linarith only [ha, hℓ]
  let μ₁ := (Measure.pi (fun _ : Fin n.val => expMeasure 1)).prod (rectangleBrownianInputLaw n P)
  have : IsProbabilityMeasure (rectangleBrownianInputLaw n P) :=
    isProbabilityMeasure_rectangleBrownianInputLaw n P hB hind
  have := isProbabilityMeasure_expMeasure (show (0 : ℝ) < 1 by norm_num)
  let E := {eg | rectangleHorizontalValue n r T eg.2 ≤ rectangleVerticalValue n r hr T eg}
  have hE : MeasurableSet E := measurableSet_le
    ((measurable_rectangleHorizontalValue n r T).comp measurable_snd)
    (measurable_rectangleVerticalValue n r hr T)
  let A := coupledRectangleValue n (r - 2 * ℓ) (r - ℓ) hb T
  let B := coupledRectangleValue n r (r - ℓ) hb T
  -- The strengthened vertical branch dominates both decreased horizontal parts.
  have hAB : A =ᵐ[μ₁.restrict E] B := by
    filter_upwards [ae_restrict_of_ae (rectangle_input_ae_nonneg n P hB hind),
      ae_restrict_mem hE] with eg he hwin
    exact coupledRectangleValue_agree_vertical n T eg he hr hb
      (by linarith only [hℓ]) (by linarith only [hℓ]) hwin
  -- Preserve +ℓ for A and -ℓ for B, reversing only the latter rate integral.
  have hA := coupled_moment n T (r - 2 * ℓ) (r - ℓ) ha hb P hB hind
  have hB' := coupled_moment n T r (r - ℓ) hr hb P hB hind
  have hpos : r - ℓ - (r - 2 * ℓ) = ℓ := by ring
  have hneg : r - ℓ - r = -ℓ := by ring
  rw [hpos, ← hchar] at hA
  rw [hneg, ← hchar, intervalIntegral.integral_symm (r - ℓ) r] at hB'
  exact (PathLaws.LastPassage.brownian_wrong_exit_probability_above μ₁ hE A B
    hT hα hδ hδα hAB hA.2.1 hB'.2.1 hA.2.2.le hB'.2.2.le).2.2

end PathLaws.DL

end
