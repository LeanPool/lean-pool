/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianRectangleLaw
public import Mathlib.Probability.CDF
public import Mathlib.Algebra.Order.GroupWithZero.OrderIso

/-! # Brownian rectangle rate dilation -/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped BigOperators NNReal

namespace PathLaws.DL

/-- Adjust only row zero before applying the accepted unit-drift readout
(`eq:BDPstatcoupling`). -/
noncomputable def rectangleDriftInputs (n : ℕ+) (a : ℝ)
    (g : Fin (n.val + 1) → C(ℝ≥0, ℝ)) : Fin (n.val + 1) → C(ℝ≥0, ℝ) :=
  fun i => g i + if i = 0 then
    ⟨fun t => (a - 1) * (t : ℝ), continuous_const.mul NNReal.continuous_coe⟩ else 0

/-- The literal finite rectangle with horizontal drift `a`, retaining the
accepted interval, maximum, and forward vertical prefixes (`eq:BDPstatcoupling`). -/
noncomputable def rateRectangleValue (n : ℕ+) (a : ℝ) (T : ℝ≥0)
    (eg : (Fin n.val → ℝ) × (Fin (n.val + 1) → C(ℝ≥0, ℝ))) : ℝ :=
  rateOneRectangleValue n T (eg.1, rectangleDriftInputs n a eg.2)

/-- The drift adjustment and finite rectangle readout are Borel measurable
(`eq:BDPstatcoupling`). -/
theorem measurable_rateRectangleValue (n : ℕ+) (a : ℝ) (T : ℝ≥0) :
    Measurable (rateRectangleValue n a T) := by
  have hc : Continuous (rectangleDriftInputs n a) :=
    continuous_pi fun i => (continuous_apply i).add continuous_const
  exact (measurable_rateOneRectangleValue n T).comp
    (measurable_fst.prodMk (hc.measurable.comp measurable_snd))

/-- Unit drift recovers the accepted rectangle pointwise (`eq:BDPstatcoupling`). -/
theorem rateRectangleValue_one (n : ℕ+) (T : ℝ≥0)
    (eg : (Fin n.val → ℝ) × (Fin (n.val + 1) → C(ℝ≥0, ℝ))) :
    rateRectangleValue n 1 T eg = rateOneRectangleValue n T eg := by
  have he : rectangleDriftInputs n 1 eg.2 = eg.2 := by
    funext i
    ext t
    simp only [rectangleDriftInputs, add_apply]
    split_ifs <;> simp
  unfold rateRectangleValue
  rw [he]

/-- Continuous-path parabolic dilation, with time factor `A²` and amplitude
`1/a` (scaling following `eq:BDPstatcoupling`). -/
noncomputable def rectanglePathDilation (a : ℝ) (ha : 0 < a)
    (w : C(ℝ≥0, ℝ)) : C(ℝ≥0, ℝ) :=
  a⁻¹ • w.comp ⟨fun t => (NNReal.mk a ha.le) ^ 2 * t,
    continuous_const.mul continuous_id⟩

/-- Dilation of the entire accepted exponential/path input pair (scaling
following `eq:BDPstatcoupling`). -/
noncomputable def rectangleInputDilation (n : ℕ+) (a : ℝ) (ha : 0 < a)
    (eg : (Fin n.val → ℝ) × (Fin (n.val + 1) → C(ℝ≥0, ℝ))) :=
  (fun i => eg.1 i / a, fun i => rectanglePathDilation a ha (eg.2 i))

/-- Evaluation of the literal continuous-path dilation (scaling following
`eq:BDPstatcoupling`). -/
theorem rectanglePathDilation_apply (a : ℝ) (ha : 0 < a)
    (w : C(ℝ≥0, ℝ)) (t : ℝ≥0) :
    rectanglePathDilation a ha w t = w ((NNReal.mk a ha.le) ^ 2 * t) / a := by
  change a⁻¹ * _ = _
  rw [div_eq_mul_inv, mul_comm]
  rfl

private theorem continuous_rectanglePathDilation (a : ℝ) (ha : 0 < a) :
    Continuous (rectanglePathDilation a ha) :=
  (ContinuousMap.continuous_precomp
    ⟨fun t => (NNReal.mk a ha.le) ^ 2 * t,
      continuous_const.mul continuous_id⟩).const_smul a⁻¹

/-- The whole input dilation is measurable (scaling following
`eq:BDPstatcoupling`). -/
theorem measurable_rectangleInputDilation (n : ℕ+) (a : ℝ) (ha : 0 < a) :
    Measurable (rectangleInputDilation n a ha) := by
  apply Measurable.prodMk
  · apply measurable_pi_iff.mpr
    intro i
    have he : Measurable (fun e : Fin n.val → ℝ => e i) := measurable_pi_apply i
    exact (he.comp measurable_fst).div_const a
  · apply measurable_pi_iff.mpr
    intro i
    exact (continuous_rectanglePathDilation a ha).measurable.comp
      ((measurable_pi_apply i).comp measurable_snd)

private noncomputable def dilateJumpSimplex {k : ℕ} (c T : ℝ≥0) (hc : 0 < c) :
    jumpSimplex k (horizontalInterval T T.val_nonneg) ≃
      jumpSimplex k (horizontalInterval (c * T) (c * T).val_nonneg) where
  toFun γ := ⟨fun i => (c : ℝ) * γ.val i, by
    refine ⟨⟨fun i => mul_nonneg c.val_nonneg (γ.property.1.1 i), ?_⟩, ?_⟩
    · exact fun i => mul_le_mul_of_nonneg_left (γ.property.1.2 i) c.val_nonneg
    · exact fun i j hij => mul_le_mul_of_nonneg_left (γ.property.2 hij) c.val_nonneg⟩
  invFun γ := ⟨fun i => γ.val i / (c : ℝ), by
    have hc' : (0 : ℝ) < c := hc
    refine ⟨⟨fun i => div_nonneg (γ.property.1.1 i) c.val_nonneg, ?_⟩, ?_⟩
    · intro i
      apply (div_le_iff₀ hc').2
      change γ.val i ≤ (T : ℝ) * c
      simpa only [horizontalInterval, mul_comm] using γ.property.1.2 i
    · exact fun i j hij => div_le_div_of_nonneg_right (γ.property.2 hij) c.val_nonneg⟩
  left_inv γ := by
    apply Subtype.ext
    funext i
    exact mul_div_cancel_left₀ _ (show (c : ℝ) ≠ 0 from ne_of_gt hc)
  right_inv γ := by
    apply Subtype.ext
    funext i
    exact mul_div_cancel₀ _ (show (c : ℝ) ≠ 0 from ne_of_gt hc)

private theorem withEndpoints_dilate {k : ℕ} (c T : ℝ≥0) (hc : 0 < c)
    (γ : jumpSimplex k (horizontalInterval T T.val_nonneg)) (j : Fin (k + 2)) :
    Simplex.withEndpoints k 0 ((c * T : ℝ≥0) : ℝ) (dilateJumpSimplex c T hc γ).val j =
      (c : ℝ) * Simplex.withEndpoints k 0 (T : ℝ) γ.val j := by
  -- This also handles the empty tuple: only its two endpoints remain.
  refine Fin.cases ?_ (fun i => ?_) j
  · simp only [Simplex.withEndpoints, Fin.cons_zero, mul_zero]
  · refine Fin.lastCases ?_ (fun i => ?_) i
    · simp only [Simplex.withEndpoints, Fin.cons_succ, Fin.snoc_last, NNReal.coe_mul]
    · simp only [Simplex.withEndpoints, Fin.cons_succ, Fin.snoc_castSucc,
        dilateJumpSimplex, Equiv.coe_fn_mk]

private theorem endpoint_nonneg {k : ℕ} (T : ℝ≥0)
    (γ : jumpSimplex k (horizontalInterval T T.val_nonneg)) (j : Fin (k + 2)) :
    0 ≤ Simplex.withEndpoints k 0 (T : ℝ) γ.val j := by
  refine Fin.cases ?_ (fun i => ?_) j
  · exact le_rfl
  · refine Fin.lastCases ?_ (fun i => ?_) i
    · simpa only [Simplex.withEndpoints, Fin.cons_succ, Fin.snoc_last] using
        (NNReal.coe_nonneg T)
    · simpa only [Simplex.withEndpoints, Fin.cons_succ, Fin.snoc_castSucc,
        horizontalInterval] using γ.property.1.1 i

private theorem sSup_image_div (a : ℝ) (ha : 0 < a) (S : Set ℝ)
    (hne : S.Nonempty) (hb : BddAbove S) :
    sSup ((fun x => x / a) '' S) = sSup S / a :=
  ((OrderIso.divRight₀ a ha).isLUB_image'.2 (isLUB_csSup hne hb)).sSup_eq
    (hne.image _)

private theorem lastPassage_dilate {k : ℕ} (c T : ℝ≥0) (hc : 0 < c)
    (a : ℝ) (ha : 0 < a) (f g : RowProfiles k)
    (h : ∀ i t, 0 ≤ t → f i t = g i ((c : ℝ) * t) / a) :
    lastPassage f (horizontalInterval T T.val_nonneg) =
      lastPassage g (horizontalInterval (c * T) (c * T).val_nonneg) / a := by
  -- Transport the same weak tuple, and divide each row increment by a.
  have hl (γ : jumpSimplex k (horizontalInterval T T.val_nonneg)) :
      pathLength f (horizontalInterval T T.val_nonneg) γ =
        pathLength g (horizontalInterval (c * T) (c * T).val_nonneg)
          (dilateJumpSimplex c T hc γ) / a := by
    unfold pathLength
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro j _
    change f j (Simplex.withEndpoints k 0 (T : ℝ) γ.val j.succ) -
      f j (Simplex.withEndpoints k 0 (T : ℝ) γ.val j.castSucc) =
        (g j (Simplex.withEndpoints k 0 ((c * T : ℝ≥0) : ℝ)
          (dilateJumpSimplex c T hc γ).val j.succ) -
        g j (Simplex.withEndpoints k 0 ((c * T : ℝ≥0) : ℝ)
          (dilateJumpSimplex c T hc γ).val j.castSucc)) / a
    rw [h j _ (endpoint_nonneg T γ j.succ),
      h j _ (endpoint_nonneg T γ j.castSucc)]
    rw [withEndpoints_dilate, withEndpoints_dilate, sub_div]
  -- The tuple equivalence identifies the two literal ranges of lengths.
  have hr : Set.range (pathLength f (horizontalInterval T T.val_nonneg)) =
      (fun x => x / a) '' Set.range
        (pathLength g (horizontalInterval (c * T) (c * T).val_nonneg)) := by
    ext x
    constructor
    · rintro ⟨γ, rfl⟩
      exact ⟨_, ⟨dilateJumpSimplex c T hc γ, rfl⟩, (hl γ).symm⟩
    · rintro ⟨_, ⟨γ, rfl⟩, rfl⟩
      refine ⟨(dilateJumpSimplex c T hc).symm γ, ?_⟩
      rw [hl, Equiv.apply_symm_apply]
  -- Compact extrema supply nonemptiness and boundedness, even when T=0.
  obtain ⟨hne, _, hb, _⟩ := pathLength_range_compact_bounded_ordinary g
    (horizontalInterval (c * T) (c * T).val_nonneg)
  unfold lastPassage
  rw [hr, sSup_image_div a ha _ hne hb]

/-- Profilewise last-passage dilation (scaling following `eq:BDPstatcoupling`). -/
theorem lastPassage_dilate_of_profiles {k : ℕ} (c T : ℝ≥0) (hc : 0 < c)
    (a : ℝ) (ha : 0 < a) (f g : RowProfiles k)
    (h : ∀ i t, 0 ≤ t → f i t = g i ((c : ℝ) * t) / a) :
    lastPassage f (horizontalInterval T T.val_nonneg) =
      lastPassage g (horizontalInterval (c * T) (c * T).val_nonneg) / a :=
  lastPassage_dilate c T hc a ha f g h

/-- Pointwise parabolic dilation of the accepted finite rectangle, for every
real vertical vector and continuous path input (scaling following
`eq:BDPstatcoupling`). -/
theorem rateRectangleValue_dilate (n : ℕ+) (a : ℝ) (ha : 0 < a) (T : ℝ≥0)
    (eg : (Fin n.val → ℝ) × (Fin (n.val + 1) → C(ℝ≥0, ℝ))) :
    rateRectangleValue n a T (rectangleInputDilation n a ha eg) =
      rateOneRectangleValue n ((NNReal.mk a ha.le) ^ 2 * T) eg / a := by
  classical
  let c : ℝ≥0 := (NNReal.mk a ha.le) ^ 2
  have hc : 0 < c := pow_pos ha 2
  have hnn (t : ℝ) :
      Real.toNNReal ((c : ℝ) * t) = c * Real.toNNReal t := by
    simpa only [Real.toNNReal_coe] using
      (Real.toNNReal_mul (NNReal.coe_nonneg c) (q := t))
  have hh : lastPassage (rateOneHorizontalProfiles n
      (rectangleDriftInputs n a (rectangleInputDilation n a ha eg).2))
        (horizontalInterval T T.val_nonneg) =
      lastPassage (rateOneHorizontalProfiles n eg.2)
        (horizontalInterval (c * T) (c * T).val_nonneg) / a := by
    apply lastPassage_dilate c T hc a ha
    intro i t ht
    simp only [rateOneHorizontalProfiles, rectangleDriftInputs, rectangleInputDilation,
      add_apply, ContinuousMap.comp_apply, ContinuousMap.coe_mk,
      rectanglePathDilation_apply, hnn t]
    split_ifs <;> simp only [ContinuousMap.coe_mk, ContinuousMap.id_apply,
      zero_apply, Real.coe_toNNReal t ht]
    · dsimp only [c]
      simp only [NNReal.coe_pow, NNReal.coe_mk]
      field_simp
      ring
    · ring
  have hv (q : {q : Fin (n.val + 1) // q < Fin.last n.val}) :
      lastPassage (rateOneVerticalProfiles n
        (rectangleDriftInputs n a (rectangleInputDilation n a ha eg).2) q.val)
          (horizontalInterval T T.val_nonneg) =
        lastPassage (rateOneVerticalProfiles n eg.2 q.val)
          (horizontalInterval (c * T) (c * T).val_nonneg) / a := by
    apply lastPassage_dilate c T hc a ha
    intro i t ht
    have hi : (⟨n.val - q.val.val + i.val, by omega⟩ : Fin (n.val + 1)) ≠ 0 := by
      intro he
      have he' := congrArg Fin.val he
      have hq : q.val.val < n.val := q.property
      simp only [Fin.val_zero] at he'
      omega
    simp only [rateOneVerticalProfiles, rectangleDriftInputs, rectangleInputDilation,
      ContinuousMap.comp_apply, ContinuousMap.coe_mk,
      hi, ite_false, add_zero, rectanglePathDilation_apply,
      hnn t]
    rfl
  -- Every full or partial prefix divides by the same positive constant.
  have hbranch (q : {q : Fin (n.val + 1) // q < Fin.last n.val}) :
      (∑ i : Fin (n.val - q.val.val),
        (rectangleInputDilation n a ha eg).1 ⟨i.val, by omega⟩) +
      lastPassage (rateOneVerticalProfiles n
        (rectangleDriftInputs n a (rectangleInputDilation n a ha eg).2) q.val)
          (horizontalInterval T T.val_nonneg) =
      ((∑ i : Fin (n.val - q.val.val), eg.1 ⟨i.val, by omega⟩) +
        lastPassage (rateOneVerticalProfiles n eg.2 q.val)
          (horizontalInterval (c * T) (c * T).val_nonneg)) / a := by
    rw [hv q]
    dsimp only [rectangleInputDilation]
    rw [← Finset.sum_div, add_div]
  unfold rateRectangleValue rateOneRectangleValue
  rw [hh]
  have hbranches := congrArg Set.range (funext hbranch)
  rw [hbranches]
  let S := insert
    (lastPassage (rateOneHorizontalProfiles n eg.2) (horizontalInterval (c * T) (c * T).val_nonneg))
    (Set.range fun q : {q : Fin (n.val + 1) // q < Fin.last n.val} =>
      (∑ i : Fin (n.val - q.val.val), eg.1 ⟨i.val, by omega⟩) +
        lastPassage (rateOneVerticalProfiles n eg.2 q.val)
          (horizontalInterval (c * T) (c * T).val_nonneg))
  have he : insert
      (lastPassage (rateOneHorizontalProfiles n eg.2)
        (horizontalInterval (c * T) (c * T).val_nonneg) / a)
      (Set.range fun q : {q : Fin (n.val + 1) // q < Fin.last n.val} =>
        ((∑ i : Fin (n.val - q.val.val), eg.1 ⟨i.val, by omega⟩) +
          lastPassage (rateOneVerticalProfiles n eg.2 q.val)
            (horizontalInterval (c * T) (c * T).val_nonneg)) / a) =
        (fun x => x / a) '' S := by
    simp only [S, Set.image_insert_eq, ← Set.range_comp, Function.comp_def]
  rw [he]
  exact sSup_image_div a ha S (Set.insert_nonempty _ _) (Set.Finite.bddAbove
    ((Set.finite_range _).insert _))

/-- The same-input boundary difference scales pointwise with the rectangle
(scaling following `eq:BDPstatcoupling`). -/
theorem rateRectangleValue_dilate_sub_boundarySum (n : ℕ+) (a : ℝ) (ha : 0 < a)
    (T : ℝ≥0) (eg : (Fin n.val → ℝ) × (Fin (n.val + 1) → C(ℝ≥0, ℝ))) :
    rateRectangleValue n a T (rectangleInputDilation n a ha eg) -
        ∑ i : Fin n.val, (rectangleInputDilation n a ha eg).1 i =
      (rateOneRectangleValue n ((NNReal.mk a ha.le) ^ 2 * T) eg -
        ∑ i : Fin n.val, eg.1 i) / a := by
  rw [rateRectangleValue_dilate]
  simp only [rectangleInputDilation, ← Finset.sum_div, sub_div]

private theorem expMeasure_map_div (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    (expMeasure (b / a)).map (fun x => x / a) = expMeasure b := by
  have := isProbabilityMeasure_expMeasure (div_pos hb ha)
  have := isProbabilityMeasure_expMeasure hb
  have hm : Measurable (fun x : ℝ => x / a) := measurable_id.div_const a
  have : IsProbabilityMeasure ((expMeasure (b / a)).map (fun x => x / a)) :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 inferInstance
  -- CDF comparison includes the negative half-line and the endpoint zero.
  apply Measure.eq_of_cdf
  ext r
  have he : (fun x : ℝ => x / a) ⁻¹' Set.Iic r = Set.Iic (a * r) := by
    ext x
    simp only [Set.mem_preimage, Set.mem_Iic, div_le_iff₀ ha, mul_comm]
  calc
    cdf ((expMeasure (b / a)).map (fun x => x / a)) r =
        cdf (expMeasure (b / a)) (a * r) := by
      rw [cdf_eq_real, map_measureReal_apply hm measurableSet_Iic, he,
        cdf_eq_real]
    _ = cdf (expMeasure b) r := by
      simp only [cdf_expMeasure_eq (div_pos hb ha), cdf_expMeasure_eq hb,
        mul_nonneg_iff_of_pos_left ha]
      congr 2
      field_simp

private theorem rectangleBrownianInput_map_dilate (n : ℕ+) (a : ℝ) (ha : 0 < a)
    (P : Measure (StationaryOCY.LastPassageModel n.val))
    (hB : ∀ i, PathLaws.IsTwoSidedBrownianReal (fun M => M.val i) P)
    (i : Fin (n.val + 1)) :
    (P.map (fun M => rectangleBrownianInput M i)).map (rectanglePathDilation a ha) =
      P.map (fun M => rectangleBrownianInput M i) := by
  -- Scale the actual two-sided row on its original probability space.
  have hd := (isTwoSidedBrownianReal_iff_drift_one_zero_provider P _).mp (hB i.rev)
  have hs := is_two_sided_brownian_with_drift_rescale_provider P _ 1 0 hd
    (a ^ 2) a⁻¹ (pow_ne_zero 2 ha.ne') (inv_ne_zero ha.ne')
  have hv : a⁻¹ ^ 2 * |a ^ 2| * 1 = 1 := by
    rw [abs_of_nonneg (sq_nonneg a)]
    field_simp
  have hscaled : IsTwoSidedBrownianReal
      (fun M => rescaleBrownianPath (a ^ 2) a⁻¹ (M.val i.rev)) P :=
    (isTwoSidedBrownianReal_iff_drift_one_zero_provider P _).mpr
      (by simpa only [hv, mul_zero] using hs)
  let R : C(ℝ, ℝ) → C(ℝ≥0, ℝ) := fun w =>
    if i = 0 then -reversedIncrementHalfPath 0 w else reversedIncrementHalfPath 0 w
  have hR : Measurable R := by
    dsimp only [R]
    split_ifs
    · exact (continuous_reversedIncrementHalfPath 0).neg.measurable
    · exact (continuous_reversedIncrementHalfPath 0).measurable
  have hcomm (w : C(ℝ, ℝ)) :
      rectanglePathDilation a ha (R w) = R (rescaleBrownianPath (a ^ 2) a⁻¹ w) := by
    -- Reversed increments at zero, including the row-zero sign, commute with dilation.
    ext t
    simp only [rectanglePathDilation_apply, R]
    split_ifs <;> simp only [neg_apply, reversedIncrementHalfPath_apply,
      rescaleBrownianPath, ContinuousMap.coe_mk, zero_sub, mul_zero, NNReal.coe_mul,
      NNReal.coe_pow, NNReal.coe_mk, mul_neg, div_eq_mul_inv] <;> ring
  have hi := (hscaled.identDistrib_provider (hB i.rev)).comp hR
  have hmeas : AEMeasurable (fun M => rectangleBrownianInput M i) P :=
    hR.comp_aemeasurable (hB i.rev).aemeasurable_and_zero_provider.1
  rw [AEMeasurable.map_map_of_aemeasurable
    (continuous_rectanglePathDilation a ha).measurable.aemeasurable hmeas]
  calc
    P.map (rectanglePathDilation a ha ∘ fun M => rectangleBrownianInput M i) =
        P.map (fun M => R (rescaleBrownianPath (a ^ 2) a⁻¹ (M.val i.rev))) := by
      congr 1
      funext M
      exact hcomm (M.val i.rev)
    _ = P.map (fun M => rectangleBrownianInput M i) := hi.map_eq

/-- Dilation transports the whole independent input law from rate `b/a` to
rate `b`, with the exact original Brownian marginals (scaling following
`eq:BDPstatcoupling`). -/
theorem rectangle_input_map_dilate (n : ℕ+) (a b : ℝ) (ha : 0 < a) (hb : 0 < b)
    (P : Measure (StationaryOCY.LastPassageModel n.val)) [IsProbabilityMeasure P]
    (hB : ∀ i, PathLaws.IsTwoSidedBrownianReal (fun M => M.val i) P)
    (hind : iIndepFun (fun i => fun M : StationaryOCY.LastPassageModel n.val => M.val i) P) :
    ((Measure.pi (fun _ : Fin n.val => expMeasure (b / a))).prod
      (Measure.pi (fun i : Fin (n.val + 1) =>
        P.map (fun M => rectangleBrownianInput M i)))).map
          (rectangleInputDilation n a ha) =
      (Measure.pi (fun _ : Fin n.val => expMeasure b)).prod
        (Measure.pi (fun i : Fin (n.val + 1) =>
          P.map (fun M => rectangleBrownianInput M i))) := by
  obtain ⟨_, _, hG, _⟩ := rectangle_input_law n P hB hind
  -- Probability and s-finiteness come from the actual coordinate laws.
  have := isProbabilityMeasure_expMeasure (div_pos hb ha)
  have (i : Fin (n.val + 1)) :
      IsProbabilityMeasure (P.map (fun M => rectangleBrownianInput M i)) :=
    (Measure.isProbabilityMeasure_map_iff
      (brownian_continuousPath_aemeasurable P _ (hG i))).2 inferInstance
  let E : (Fin n.val → ℝ) → (Fin n.val → ℝ) := fun e i => e i / a
  let G : (Fin (n.val + 1) → C(ℝ≥0, ℝ)) →
      (Fin (n.val + 1) → C(ℝ≥0, ℝ)) := fun g i => rectanglePathDilation a ha (g i)
  have hE : Measurable E := by
    apply measurable_pi_iff.mpr
    intro i
    have he : Measurable (fun e : Fin n.val → ℝ => e i) := measurable_pi_apply i
    exact he.div_const a
  have hGm : Measurable G := measurable_pi_iff.mpr fun i =>
    (continuous_rectanglePathDilation a ha).measurable.comp (measurable_pi_apply i)
  change ((Measure.pi _).prod (Measure.pi _)).map (Prod.map E G) = _
  rw [← Measure.map_prod_map _ _ hE hGm]
  -- Assemble the two independent finite products coordinate by coordinate.
  have he : (Measure.pi (fun _ : Fin n.val => expMeasure (b / a))).map E =
      Measure.pi (fun _ : Fin n.val => expMeasure b) := by
    rw [Measure.pi_map_pi (f := fun _ : Fin n.val => fun x : ℝ => x / a)
      (fun _ => (measurable_id.div_const a).aemeasurable)]
    simp_rw [expMeasure_map_div a b ha hb]
  have hg : (Measure.pi (fun i : Fin (n.val + 1) =>
      P.map (fun M => rectangleBrownianInput M i))).map G =
      Measure.pi (fun i : Fin (n.val + 1) =>
        P.map (fun M => rectangleBrownianInput M i)) := by
    rw [Measure.pi_map_pi (fun _ =>
      (continuous_rectanglePathDilation a ha).measurable.aemeasurable)]
    simp_rw [rectangleBrownianInput_map_dilate n a ha P hB]
  rw [he, hg]

/-- The drift-`a` rectangle law at time `T` is the divided unit-drift law
at time `a²T`, with vertical input rate `b/a` (scaling following
`eq:BDPstatcoupling`). -/
theorem rateRectangleValue_map_eq (n : ℕ+) (a b : ℝ) (ha : 0 < a) (hb : 0 < b)
    (P : Measure (StationaryOCY.LastPassageModel n.val)) [IsProbabilityMeasure P]
    (hB : ∀ i, PathLaws.IsTwoSidedBrownianReal (fun M => M.val i) P)
    (hind : iIndepFun (fun i => fun M : StationaryOCY.LastPassageModel n.val => M.val i) P)
    (T : ℝ≥0) :
    ((Measure.pi (fun _ : Fin n.val => expMeasure b)).prod
      (Measure.pi (fun i : Fin (n.val + 1) =>
        P.map (fun M => rectangleBrownianInput M i)))).map (rateRectangleValue n a T) =
      ((Measure.pi (fun _ : Fin n.val => expMeasure (b / a))).prod
        (Measure.pi (fun i : Fin (n.val + 1) =>
          P.map (fun M => rectangleBrownianInput M i)))).map
            (fun eg => rateOneRectangleValue n (NNReal.mk a ha.le ^ 2 * T) eg / a) := by
  rw [← rectangle_input_map_dilate n a b ha hb P hB hind,
    Measure.map_map (measurable_rateRectangleValue n a T)
      (measurable_rectangleInputDilation n a ha)]
  congr 1
  funext eg
  exact rateRectangleValue_dilate n a ha T eg

/-- At equal horizontal and vertical rate, subtracting the full boundary
sum inside the same input has Gaussian mean `aT` and variance `T`, also at
zero duration (`eq:BDPstatdecomp`, `eq:BDPstatcoupling`, and scaling). -/
theorem rateRectangleValue_sub_boundarySum_hasLaw (n : ℕ+) (a : ℝ) (ha : 0 < a)
    (P : Measure (StationaryOCY.LastPassageModel n.val)) [IsProbabilityMeasure P]
    (hB : ∀ i, PathLaws.IsTwoSidedBrownianReal (fun M => M.val i) P)
    (hind : iIndepFun (fun i => fun M : StationaryOCY.LastPassageModel n.val => M.val i) P)
    (T : ℝ≥0) :
    HasLaw (fun eg => rateRectangleValue n a T eg - ∑ i : Fin n.val, eg.1 i)
      (gaussianReal (a * (T : ℝ)) T)
      ((Measure.pi (fun _ : Fin n.val => expMeasure a)).prod
        (Measure.pi (fun i : Fin (n.val + 1) =>
          P.map (fun M => rectangleBrownianInput M i)))) := by
  let μ := (Measure.pi (fun _ : Fin n.val => expMeasure a)).prod
    (Measure.pi (fun i : Fin (n.val + 1) => P.map (fun M => rectangleBrownianInput M i)))
  let μ₁ := (Measure.pi (fun _ : Fin n.val => expMeasure 1)).prod
    (Measure.pi (fun i : Fin (n.val + 1) => P.map (fun M => rectangleBrownianInput M i)))
  let T' : ℝ≥0 := NNReal.mk a ha.le ^ 2 * T
  let d := fun eg => rateRectangleValue n a T eg - ∑ i : Fin n.val, eg.1 i
  have hd : Measurable d := (measurable_rateRectangleValue n a T).sub
    (Finset.measurable_sum _ (fun i _ => (measurable_pi_apply i).comp measurable_fst))
  -- Divide the accepted unit-rate Gaussian difference, preserving its input pair.
  have h := gaussianReal_div_const
    (rateOneRectangleValue_sub_boundarySum_hasLaw n P hB hind T') a
  have hm : (T' : ℝ) / a = a * T := by
    simp only [T', NNReal.coe_mul, NNReal.coe_pow, NNReal.coe_mk]
    field_simp
  have hv : T' / NNReal.mk (a ^ 2) (sq_nonneg a) = T := by
    apply NNReal.eq
    simp only [T', NNReal.coe_div, NNReal.coe_mul, NNReal.coe_pow, NNReal.coe_mk]
    field_simp
  rw [hm, hv] at h
  have hinput : HasLaw (rectangleInputDilation n a ha) μ μ₁ := by
    refine ⟨(measurable_rectangleInputDilation n a ha).aemeasurable, ?_⟩
    simpa only [div_self ha.ne'] using rectangle_input_map_dilate n a a ha ha P hB hind
  have hcomp : HasLaw (fun eg => d (rectangleInputDilation n a ha eg))
      (gaussianReal (a * (T : ℝ)) T) μ₁ := by
    exact h.congr (Filter.Eventually.of_forall
      (rateRectangleValue_dilate_sub_boundarySum n a ha T))
  -- Transport this measurable difference through the full product-law identity.
  exact HasLaw.comp_of_hasLaw_comp hd.aemeasurable hinput (HasLaw.id (μ := μ)) hcomp

end PathLaws.DL

end
