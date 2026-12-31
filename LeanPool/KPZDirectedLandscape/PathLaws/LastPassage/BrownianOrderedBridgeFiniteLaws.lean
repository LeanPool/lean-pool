/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianOrderedBridgeSuffixLaw

/-! # Finite ordered Brownian bridge laws -/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped BigOperators NNReal ENNReal

namespace PathLaws.DL

/-- The empty observation history of the actual ordered bridge is the canonical
unit mass at the empty vector, by `orderedBrownianBridgeKernel_isMarkov`. -/
theorem orderedBrownianBridgeKernel_empty_history {n : ℕ} (T : ℝ≥0)
    (hT : (0 : ℝ) < T) (x : Fin n → ℝ) (hx : StrictMono x)
    (y : {y : Fin n → ℝ // StrictMono y}) :
    (orderedBrownianBridgeKernel T hT x y).map
      (fun _ => (Fin.elim0 : Fin 0 → (Fin n → ℝ))) = Measure.dirac Fin.elim0 := by
  -- The actual ordered bridge has mass one; its empty observation is constant.
  let : IsProbabilityMeasure (orderedBrownianBridgeKernel T hT x y) :=
    (orderedBrownianBridgeKernel_isMarkov T hT x hx).isProbabilityMeasure y
  ext s hs
  rw [Measure.map_apply measurable_const hs, Measure.dirac_apply' _ hs]
  by_cases h : (Fin.elim0 : Fin 0 → Fin n → ℝ) ∈ s <;> simp [h, Set.indicator]

/-- The one-observation law has its determinant density against chamber volume,
by `orderedBrownianBridgeKernel_interior_density`. -/
theorem orderedBrownianBridgeKernel_one_lintegral {n : ℕ} (T s : ℝ≥0)
    (hT : (0 : ℝ) < T) (hs : (0 : ℝ) < s) (hsT : s < T)
    (x : Fin n → ℝ) (hx : StrictMono x)
    (y : {y : Fin n → ℝ // StrictMono y})
    (F : (Fin n → ℝ) → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ X, F (fun i => X i ⟨s, s.coe_nonneg, hsT.le⟩)
      ∂orderedBrownianBridgeKernel T hT x y) =
    ∫⁻ z in {z : Fin n → ℝ | StrictMono z},
      ENNReal.ofReal
        (Matrix.det (fun i j => gaussianPDFReal (x i) s (z j)) *
          Matrix.det (fun i j => gaussianPDFReal (z i) (T - s) (y.val j)) /
          Matrix.det (fun i j => gaussianPDFReal (x i) T (y.val j))) * F z ∂volume := by
  -- Transfer the test through the evaluation map and the accepted density.
  have he : Measurable (fun X : Fin n → C(Set.Icc (0 : ℝ) (T : ℝ), ℝ) =>
      fun i => X i ⟨s, s.coe_nonneg, hsT.le⟩) := .of_eval fun i =>
    (ContinuousMap.measurable_eval _).comp (measurable_pi_apply i)
  have hd : Measurable (fun z : Fin n → ℝ => ENNReal.ofReal
      (Matrix.det (fun i j => gaussianPDFReal (x i) s (z j)) *
        Matrix.det (fun i j => gaussianPDFReal (z i) (T - s) (y.val j)) /
        Matrix.det (fun i j => gaussianPDFReal (x i) T (y.val j)))) := by
    apply Measurable.ennreal_ofReal
    unfold gaussianPDFReal
    fun_prop
  have hC : MeasurableSet {z : Fin n → ℝ | StrictMono z} := by
    change MeasurableSet {z : Fin n → ℝ | ∀ i j, i < j → z i < z j}
    simp_rw [Set.ofPred_forall]
    exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun j =>
      MeasurableSet.iInter fun _ => measurableSet_lt (measurable_pi_apply i) (measurable_pi_apply j)
  rw [← lintegral_map hF he,
    (orderedBrownianBridgeKernel_interior_density T s hT hs hsT x hx y).1,
    restrict_withDensity hC, lintegral_withDensity_eq_lintegral_mul _ hd hF]
  rfl


/-- Evaluation of the shortened bridge on the unit clock occurs at the
physical time `(T - s) * u`, by `BrownianBridgeGibbs.bridgeTimeChange`. -/
theorem orderedBridge_timeChange_shifted_eval {T s : ℝ≥0} (hsT : s < T)
    (hq : (0 : ℝ) < (T - s : ℝ≥0))
    (X : C(Set.Icc (0 : ℝ) (T - s : ℝ≥0), ℝ)) (u : Set.Icc (0 : ℝ) 1) :
    BrownianBridgeGibbs.bridgeTimeChange hq X u =
      X ⟨((T : ℝ) - s) * u.val,
        mul_nonneg (sub_pos.mpr (show (s : ℝ) < T from hsT)).le u.property.1,
        by rw [NNReal.coe_sub hsT.le]; nlinarith [mul_nonneg (sub_pos.mpr (show (s : ℝ) < T from
          hsT)).le (sub_nonneg.mpr u.property.2)]⟩ := by
  -- The affine unit clock on the shortened interval has zero initial time.
  change X (BrownianBridgeGibbs.bridgeUnitTime hq u) = X _
  congr 1
  apply Subtype.ext
  simp only [BrownianBridgeGibbs.bridgeUnitTime, ContinuousMap.coe_mk,
    NNReal.coe_sub hsT.le, zero_add, sub_zero]

open BrownianBridgeGibbs
/-- A finite family of later evaluations transfers through the actual suffix cut,
by `orderedBrownianBridgeKernel_cut_suffix`. -/
theorem orderedBrownianBridgeKernel_cut_finite_evaluations {n k : ℕ} (T s : ℝ≥0) (hT : (0 : ℝ) < T)
  (hs : (0 : ℝ) < s)
    (hsT : s < T) (x : Fin n → ℝ) (hx : StrictMono x)
    (y : {y : Fin n → ℝ // StrictMono y}) (u : Fin k → Set.Icc (0 : ℝ) 1)
    (F : (Fin n → ℝ) × (Fin k → Fin n → ℝ) → ℝ≥0∞) (hF : Measurable F) :
    let hq : (0 : ℝ) < (T - s : ℝ≥0) := by
      exact_mod_cast tsub_pos_iff_lt.mpr hsT
    (∫⁻ X, F (fun i => X i ⟨s, s.coe_nonneg, hsT.le⟩,
      fun j i => X i ⟨(bridgeUnitTime (show (s : ℝ) < T from hsT) (u j)).val,
        s.coe_nonneg.trans (bridgeUnitTime (show (s : ℝ) < T from hsT) (u j)).property.1,
        (bridgeUnitTime (show (s : ℝ) < T from hsT) (u j)).property.2⟩)
      ∂orderedBrownianBridgeKernel T hT x y) =
    ∫⁻ z : {z : Fin n → ℝ // StrictMono z},
      ∫⁻ X, F (z.val, fun j i => X i (bridgeUnitTime hq (u j)))
        ∂orderedBrownianBridgeKernel (T - s) hq z.val y
      ∂(((volume.withDensity (fun z : Fin n → ℝ => ENNReal.ofReal
        (Matrix.det (fun i j => gaussianPDFReal (x i) s (z j)) *
          Matrix.det (fun i j => gaussianPDFReal (z i) (T - s) (y.val j)) /
          Matrix.det (fun i j => gaussianPDFReal (x i) T (y.val j))))).restrict
            {z | StrictMono z}).comap Subtype.val) := by
  intro hq
  -- Pull every later observation back to the common unit-clock path.
  let G : (Fin n → ℝ) × (Fin n → C(Set.Icc (0 : ℝ) 1, ℝ)) → ℝ≥0∞ :=
    fun p => F (p.1, fun j i => p.2 i (u j))
  have hG : Measurable G := by
    apply hF.comp
    refine measurable_fst.prodMk ?_
    apply Measurable.of_eval
    intro j
    apply Measurable.of_eval
    intro i
    exact (ContinuousMap.measurable_eval (u j)).comp ((measurable_pi_apply i).comp measurable_snd)
  -- Transfer the resulting measurable test through the accepted suffix cut.
  simpa only [G, bridgeTimeChange, bridgeSuffix, ContinuousMap.comp_apply,
    ContinuousMap.coe_mk] using orderedBrownianBridgeKernel_cut_suffix T s hT hs hsT x hx y G hG

/-- The meeting-point determinant cancels the shorter bridge normalization,
by `brownian_chamber_det_pos`. -/
theorem orderedBridge_density_cancel {n : ℕ} (T s : ℝ≥0)
    (hT : (0 : ℝ) < T) (hs : (0 : ℝ) < s) (hsT : s < T)
    (x z y : Fin n → ℝ) (hx : StrictMono x) (hz : StrictMono z)
    (hy : StrictMono y) (P : ℝ) :
    ENNReal.ofReal
      (Matrix.det (fun i j => gaussianPDFReal (x i) s (z j)) *
        Matrix.det (fun i j => gaussianPDFReal (z i) (T - s) (y j)) /
        Matrix.det (fun i j => gaussianPDFReal (x i) T (y j))) *
    ENNReal.ofReal (P / Matrix.det (fun i j => gaussianPDFReal (z i) (T - s) (y j))) =
    ENNReal.ofReal
      (Matrix.det (fun i j => gaussianPDFReal (x i) s (z j)) * P /
        Matrix.det (fun i j => gaussianPDFReal (x i) T (y j))) := by
  -- The three transition determinants are positive on the ascending chamber.
  have hq : (0 : ℝ) < (T - s : ℝ≥0) := by
    exact_mod_cast tsub_pos_iff_lt.mpr hsT
  have ha := brownian_chamber_det_pos s hs x z hx hz
  have hb := brownian_chamber_det_pos (T - s) hq z y hz hy
  have hd := brownian_chamber_det_pos T hT x y hx hy
  -- Combine the nonnegative density factors and cancel the positive denominator.
  rw [← ENNReal.ofReal_mul (div_nonneg (mul_nonneg ha.le hb.le) hd.le)]
  congr 1
  field_simp [ne_of_gt hb, ne_of_gt hd]

/-- The unit clock for a physical time `t` evaluates the shorter bridge at
`t - s`, using `BrownianBridgeGibbs.bridgeTimeChange` and
`orderedBridge_timeChange_shifted_eval`. -/
theorem orderedBridge_timeChange_at_physical_time {T s : ℝ≥0} (hsT : s < T)
    (t : ℝ) (hst : (s : ℝ) ≤ t) (htT : t ≤ T)
    (hq : (0 : ℝ) < (T - s : ℝ≥0))
    (X : C(Set.Icc (0 : ℝ) (T - s : ℝ≥0), ℝ)) :
    let u : Set.Icc (0 : ℝ) 1 := ⟨(t - s) / ((T : ℝ) - s),
      div_nonneg (sub_nonneg.mpr hst) (sub_pos.mpr (show (s : ℝ) < T from hsT)).le,
      (div_le_one (sub_pos.mpr (show (s : ℝ) < T from hsT))).mpr (sub_le_sub_right htT s)⟩
    bridgeTimeChange hq X u =
      X ⟨t - s, sub_nonneg.mpr hst, by rw [NNReal.coe_sub hsT.le]; linarith⟩ := by
  intro u
  -- The normalized elapsed time maps to the same elapsed physical time.
  rw [orderedBridge_timeChange_shifted_eval hsT hq X u]
  congr 1
  apply Subtype.ext
  change ((T : ℝ) - s) * ((t - s) / ((T : ℝ) - s)) = t - s
  field_simp [ne_of_gt (sub_pos.mpr (show (s : ℝ) < T from hsT))]

/-- Product volume separates the first observation from the remaining finite
history, by `volume_preserving_piFinSuccAbove` and `lintegral_prod`. -/
theorem lintegral_observation_volume_cons {n k : ℕ}
    (F : (Fin (k + 1) → Fin n → ℝ) → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ z, F z ∂volume) = ∫⁻ a, ∫⁻ b, F (Fin.cons a b) ∂volume ∂volume := by
  -- Identify a history with its first observation and its remaining coordinates.
  let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) => Fin n → ℝ) 0).symm
  have he : ∀ p : (Fin n → ℝ) × (Fin k → Fin n → ℝ), e p = Fin.cons p.1 p.2 := by
    intro p
    ext i
    simp only [e, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv,
      Fin.insertNth_zero, Equiv.coe_fn_mk, cast_eq]
  have hp := (volume_preserving_piFinSuccAbove (fun _ : Fin (k + 1) => Fin n → ℝ) 0).symm
  have hm : Measurable (fun p : (Fin n → ℝ) × (Fin k → Fin n → ℝ) => F (Fin.cons p.1 p.2)) := by
    have h := hF.comp e.measurable
    simpa only [Function.comp_def, he] using h
  -- Transport product volume along the equivalence, then apply Tonelli.
  rw [← hp.lintegral_comp hF]
  change (∫⁻ p, F (e p) ∂volume) = _
  simp_rw [he]
  change (∫⁻ p, F (Fin.cons p.1 p.2) ∂(volume.prod volume)) = _
  exact lintegral_prod _ hm.aemeasurable

/-- The chamber restriction for a finite vector of observations is measurable,
by the coordinate inequalities used in `orderedBrownianBridgeKernel_interior_density`. -/
theorem measurableSet_finite_ascending_observations {n k : ℕ} :
    MeasurableSet {z : Fin k → Fin n → ℝ | ∀ j, StrictMono (z j)} := by
  -- Express every order condition through measurable coordinate evaluations.
  change MeasurableSet {z : Fin k → Fin n → ℝ | ∀ j i l, i < l → z j i < z j l}
  simp_rw [Set.ofPred_forall]
  exact MeasurableSet.iInter fun j => MeasurableSet.iInter fun i =>
    MeasurableSet.iInter fun l => MeasurableSet.iInter fun _ =>
      measurableSet_lt ((measurable_pi_apply i).comp (measurable_pi_apply j))
        ((measurable_pi_apply l).comp (measurable_pi_apply j))

/-- Finite physical observations after a cut are observations at `t j - s`
of the actual shorter ordered bridge, using `orderedBrownianBridgeKernel_cut_suffix` and
`orderedBrownianBridgeKernel_cut_finite_evaluations`. -/
theorem orderedBrownianBridgeKernel_cut_physical_evaluations {n k : ℕ}
    (T s : ℝ≥0) (hT : (0 : ℝ) < T) (hs : (0 : ℝ) < s) (hsT : s < T)
    (x : Fin n → ℝ) (hx : StrictMono x)
    (y : {y : Fin n → ℝ // StrictMono y})
    (t : Fin k → ℝ) (hst : ∀ j, (s : ℝ) ≤ t j) (htT : ∀ j, t j ≤ T)
    (F : (Fin n → ℝ) × (Fin k → Fin n → ℝ) → ℝ≥0∞) (hF : Measurable F) :
    let hq : (0 : ℝ) < (T - s : ℝ≥0) := by
      exact_mod_cast tsub_pos_iff_lt.mpr hsT
    (∫⁻ X, F (fun i => X i ⟨s, s.coe_nonneg, hsT.le⟩,
      fun j i => X i ⟨t j, s.coe_nonneg.trans (hst j), htT j⟩)
      ∂orderedBrownianBridgeKernel T hT x y) =
    ∫⁻ z : {z : Fin n → ℝ // StrictMono z},
      ∫⁻ X, F (z.val, fun j i => X i ⟨t j - s, sub_nonneg.mpr (hst j),
        by rw [NNReal.coe_sub hsT.le]; exact sub_le_sub_right (htT j) s⟩)
        ∂orderedBrownianBridgeKernel (T - s) hq z.val y
      ∂(((volume.withDensity (fun z : Fin n → ℝ => ENNReal.ofReal
        (Matrix.det (fun i j => gaussianPDFReal (x i) s (z j)) *
          Matrix.det (fun i j => gaussianPDFReal (z i) (T - s) (y.val j)) /
          Matrix.det (fun i j => gaussianPDFReal (x i) T (y.val j))))).restrict
            {z | StrictMono z}).comap Subtype.val) := by
  intro hq
  -- Normalize each later physical time to the common unit clock.
  let u : Fin k → Set.Icc (0 : ℝ) 1 := fun j =>
    ⟨(t j - s) / ((T : ℝ) - s),
      div_nonneg (sub_nonneg.mpr (hst j))
        (sub_pos.mpr (show (s : ℝ) < T from hsT)).le,
      (div_le_one (sub_pos.mpr (show (s : ℝ) < T from hsT))).mpr
        (sub_le_sub_right (htT j) s)⟩
  have hclock (j : Fin k) :
      (bridgeUnitTime (show (s : ℝ) < T from hsT) (u j)).val = t j := by
    change (s : ℝ) + ((T : ℝ) - s) * ((t j - s) / ((T : ℝ) - s)) = t j
    field_simp [ne_of_gt (sub_pos.mpr (show (s : ℝ) < T from hsT))]
    ring
  have hshift (j : Fin k) : bridgeUnitTime hq (u j) =
      ⟨t j - s, sub_nonneg.mpr (hst j),
        by rw [NNReal.coe_sub hsT.le]; exact sub_le_sub_right (htT j) s⟩ := by
    -- The shortened bridge starts at zero, so its physical clock is elapsed time.
    apply Subtype.ext
    simp only [bridgeUnitTime, ContinuousMap.coe_mk, u, sub_zero, zero_add,
      NNReal.coe_sub hsT.le]
    field_simp [ne_of_gt (sub_pos.mpr (show (s : ℝ) < T from hsT))]
  -- Apply the accepted cut law and replace both clocks by physical evaluations.
  simpa only [hclock, hshift] using
    orderedBrownianBridgeKernel_cut_finite_evaluations T s hT hs hsT x hx y u F hF

/-- The empty-history determinant density integrates against the canonical
empty product volume, by `orderedBrownianBridgeKernel_empty_history` and
`brownian_chamber_det_pos`. -/
theorem orderedBrownianBridgeKernel_empty_lintegral {n : ℕ} (T : ℝ≥0) (hT : (0 : ℝ) < T)
    (x : Fin n → ℝ) (hx : StrictMono x)
    (y : {y : Fin n → ℝ // StrictMono y})
    (F : (Fin 0 → Fin n → ℝ) → ℝ≥0∞) :
    (∫⁻ _X, F Fin.elim0 ∂orderedBrownianBridgeKernel T hT x y) =
    ∫⁻ z in {z : Fin 0 → Fin n → ℝ | ∀ j, StrictMono (z j)},
      ENNReal.ofReal
        (Matrix.det (fun i j => gaussianPDFReal (x i) T (y.val j)) /
          Matrix.det (fun i j => gaussianPDFReal (x i) T (y.val j))) * F z ∂volume := by
  -- The actual bridge has total mass one, including in rank zero.
  let : IsProbabilityMeasure (orderedBrownianBridgeKernel T hT x y) :=
    (orderedBrownianBridgeKernel_isMarkov T hT x hx).isProbabilityMeasure y
  -- The single endpoint transition cancels its positive normalization.
  have hd := brownian_chamber_det_pos T hT x y.val hx y.property
  -- The chamber condition is vacuous for an empty history.
  have hC : {z : Fin 0 → Fin n → ℝ | ∀ j, StrictMono (z j)} = Set.univ := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    exact fun j => Fin.elim0 j
  -- Empty product volume is the canonical unit mass at the empty vector.
  have hF : ∀ z : Fin 0 → Fin n → ℝ, F z = F Fin.elim0 := fun z =>
    congrArg F (Subsingleton.elim z Fin.elim0)
  simp only [hC, Measure.restrict_univ, div_self (ne_of_gt hd), ENNReal.ofReal_one,
    one_mul, hF, lintegral_const, measure_univ, mul_one]
  change F Fin.elim0 = F Fin.elim0 * (volume : Measure (Fin 0 → Fin n → ℝ)) Set.univ
  rw [Measure.volume_pi_eq_dirac Fin.elim0, measure_univ, mul_one]

/-- The ascending-chamber restriction separates at the first observation by
`volume_preserving_piFinSuccAbove` and `lintegral_prod`, via
`lintegral_observation_volume_cons`. -/
theorem lintegral_ascending_observation_volume_cons {n k : ℕ} (F : (Fin (k + 1) → Fin n → ℝ) → ℝ≥0∞)
  (hF : Measurable F) :
    (∫⁻ z in {z : Fin (k+1) → Fin n → ℝ | ∀ j, StrictMono (z j)}, F z ∂volume) =
    ∫⁻ a in {a : Fin n → ℝ | StrictMono a},
      ∫⁻ b in {b : Fin k → Fin n → ℝ | ∀ j, StrictMono (b j)}, F (Fin.cons a b) ∂volume ∂volume
        := by
  -- Express the chamber as a measurable indicator before splitting volume.
  let A : Set (Fin (k+1) → Fin n → ℝ) := {z | ∀ j, StrictMono (z j)}
  let B : Set (Fin k → Fin n → ℝ) := {z | ∀ j, StrictMono (z j)}
  let C : Set (Fin n → ℝ) := {z | StrictMono z}
  have hA : MeasurableSet A := measurableSet_finite_ascending_observations
  have hB : MeasurableSet B := measurableSet_finite_ascending_observations
  have hC : MeasurableSet C := by
    change MeasurableSet {z : Fin n → ℝ | ∀ i j, i < j → z i < z j}
    simp_rw [Set.ofPred_forall]
    exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun j =>
      MeasurableSet.iInter fun _ => measurableSet_lt (measurable_pi_apply i) (measurable_pi_apply j)
  have hm : Measurable (A.indicator F) := hF.indicator hA
  rw [← lintegral_indicator hA, lintegral_observation_volume_cons _ hm, ← lintegral_indicator hC]
  -- The chamber of a cons history is the product of the two chambers.
  apply lintegral_congr
  intro a
  by_cases ha : a ∈ C
  · simp only [Set.indicator_of_mem ha]
    rw [← lintegral_indicator hB]
    apply lintegral_congr
    intro b
    by_cases hb : b ∈ B
    · have hab : Fin.cons a b ∈ A := by
        intro j
        refine Fin.cases ?_ ?_ j
        · change StrictMono a at ha; simpa using ha
        · intro i
          simpa using hb i
      simp [hab, hb]
    · have hab : Fin.cons a b ∉ A := by
        intro h
        apply hb
        intro i
        simpa using h i.succ
      simp [hab, hb]
  · simp only [Set.indicator_of_notMem ha]
    rw [← lintegral_zero]
    apply lintegral_congr
    intro b
    have hab : Fin.cons a b ∉ A := by
      intro h
      apply ha
      change StrictMono a
      simpa using h 0
    simp [hab]

private theorem orderedBridge_transition_product_unshifted {n k : ℕ} (T s : ℝ≥0) (t : Fin k → ℝ≥0)
    (x z y : Fin n → ℝ) (w : Fin k → Fin n → ℝ) :
    (∏ j : Fin (k + 2), Matrix.det (fun a b => gaussianPDFReal
      ((Fin.snoc (Fin.cons x (Fin.cons z w)) y : Fin (k + 3) → Fin n → ℝ) j.castSucc a)
      ((Fin.snoc (Fin.cons 0 (Fin.cons s t)) T : Fin (k + 3) → ℝ≥0) j.succ -
       (Fin.snoc (Fin.cons 0 (Fin.cons s t)) T : Fin (k + 3) → ℝ≥0) j.castSucc)
      ((Fin.snoc (Fin.cons x (Fin.cons z w)) y : Fin (k + 3) → Fin n → ℝ) j.succ b))) =
    Matrix.det (fun a b => gaussianPDFReal (x a) s (z b)) *
    ∏ j : Fin (k + 1), Matrix.det (fun a b => gaussianPDFReal
      ((Fin.snoc (Fin.cons z w) y : Fin (k + 2) → Fin n → ℝ) j.castSucc a)
      ((Fin.snoc (Fin.cons s t) T : Fin (k + 2) → ℝ≥0) j.succ - (Fin.snoc (Fin.cons s t) T : Fin (k
        + 2) → ℝ≥0) j.castSucc)
      ((Fin.snoc (Fin.cons z w) y : Fin (k + 2) → Fin n → ℝ) j.succ b)) := by
  -- Separate the entering transition from the tail factors.
  rw [Fin.prod_univ_succ]
  simp only [← Fin.cons_snoc_eq_snoc_cons, Fin.castSucc_zero, Fin.castSucc_succ,
    Fin.cons_zero, Fin.cons_succ, tsub_zero]

private theorem orderedBridge_transition_product_shift {n k : ℕ} (T s : ℝ≥0) (t : Fin k → ℝ≥0) (hst
  : ∀ i, s ≤ t i)
    (z y : Fin n → ℝ) (w : Fin k → Fin n → ℝ) :
    (∏ j : Fin (k + 1), Matrix.det (fun a b => gaussianPDFReal
      ((Fin.snoc (Fin.cons z w) y : Fin (k + 2) → Fin n → ℝ) j.castSucc a)
      ((Fin.snoc (Fin.cons 0 (fun i => t i - s)) (T - s) : Fin (k + 2) → ℝ≥0) j.succ -
       (Fin.snoc (Fin.cons 0 (fun i => t i - s)) (T - s) : Fin (k + 2) → ℝ≥0) j.castSucc)
      ((Fin.snoc (Fin.cons z w) y : Fin (k + 2) → Fin n → ℝ) j.succ b))) =
    ∏ j : Fin (k + 1), Matrix.det (fun a b => gaussianPDFReal
      ((Fin.snoc (Fin.cons z w) y : Fin (k + 2) → Fin n → ℝ) j.castSucc a)
      ((Fin.snoc (Fin.cons s t) T : Fin (k + 2) → ℝ≥0) j.succ -
       (Fin.snoc (Fin.cons s t) T : Fin (k + 2) → ℝ≥0) j.castSucc)
      ((Fin.snoc (Fin.cons z w) y : Fin (k + 2) → Fin n → ℝ) j.succ b)) := by
  -- Every shortened clock time is the original time minus the cut.
  have ht : (Fin.snoc (Fin.cons 0 (fun i => t i - s)) (T - s) : Fin (k + 2) → ℝ≥0) =
      fun i => (Fin.snoc (Fin.cons s t) T : Fin (k + 2) → ℝ≥0) i - s := by
    funext i
    refine Fin.lastCases ?_ ?_ i
    · simp only [Fin.snoc_last]
    · intro j
      simp only [Fin.snoc_castSucc]
      refine Fin.cases ?_ ?_ j
      · simp only [Fin.cons_zero, tsub_self]
      · intro j
        simp only [Fin.cons_succ]
  -- Subtracting a common cut leaves each tail increment unchanged.
  rw [ht]
  apply Finset.prod_congr rfl
  intro j _
  have hj : s ≤ (Fin.snoc (Fin.cons s t) T : Fin (k + 2) → ℝ≥0) j.castSucc := by
    rw [Fin.snoc_castSucc]
    refine Fin.cases ?_ ?_ j
    · simp only [Fin.cons_zero, le_refl]
    · intro i
      simpa only [Fin.cons_succ] using hst i
  simp only [tsub_tsub_tsub_cancel_right hj]

/-- The transition determinant product splits at its first cut, with the tail
clock shifted to zero, by `Fin.prod_univ_succ` and
`tsub_tsub_tsub_cancel_right`. -/
theorem orderedBridge_transition_product_first_cut {n k : ℕ} (T s : ℝ≥0)
    (t : Fin k → ℝ≥0) (hst : ∀ i, s ≤ t i)
    (x z y : Fin n → ℝ) (w : Fin k → Fin n → ℝ) :
    (∏ j : Fin (k + 2), Matrix.det (fun a b => gaussianPDFReal
      ((Fin.snoc (Fin.cons x (Fin.cons z w)) y : Fin (k + 3) → Fin n → ℝ) j.castSucc a)
      ((Fin.snoc (Fin.cons 0 (Fin.cons s t)) T : Fin (k + 3) → ℝ≥0) j.succ -
       (Fin.snoc (Fin.cons 0 (Fin.cons s t)) T : Fin (k + 3) → ℝ≥0) j.castSucc)
      ((Fin.snoc (Fin.cons x (Fin.cons z w)) y : Fin (k + 3) → Fin n → ℝ) j.succ b))) =
    Matrix.det (fun a b => gaussianPDFReal (x a) s (z b)) *
    ∏ j : Fin (k + 1), Matrix.det (fun a b => gaussianPDFReal
      ((Fin.snoc (Fin.cons z w) y : Fin (k + 2) → Fin n → ℝ) j.castSucc a)
      ((Fin.snoc (Fin.cons 0 (fun i => t i - s)) (T - s) : Fin (k + 2) → ℝ≥0) j.succ -
       (Fin.snoc (Fin.cons 0 (fun i => t i - s)) (T - s) : Fin (k + 2) → ℝ≥0) j.castSucc)
      ((Fin.snoc (Fin.cons z w) y : Fin (k + 2) → Fin n → ℝ) j.succ b)) := by
  -- Split off the first transition, then express the tail in elapsed time.
  rw [orderedBridge_transition_product_unshifted T s t x z y w,
    orderedBridge_transition_product_shift T s t hst z y w]

private theorem measurable_orderedBridge_history_density {n k : ℕ} (T : ℝ≥0) (t : Fin k → ℝ≥0)
    (y : Fin n → ℝ) :
    Measurable (fun p : (Fin n → ℝ) × (Fin k → Fin n → ℝ) =>
      ENNReal.ofReal
        ((∏ j : Fin (k + 1), Matrix.det (fun a b => gaussianPDFReal
          ((Fin.snoc (Fin.cons p.1 p.2) y : Fin (k + 2) → Fin n → ℝ) j.castSucc a)
          ((Fin.snoc (Fin.cons 0 t) T : Fin (k + 2) → ℝ≥0) j.succ -
           (Fin.snoc (Fin.cons 0 t) T : Fin (k + 2) → ℝ≥0) j.castSucc)
          ((Fin.snoc (Fin.cons p.1 p.2) y : Fin (k + 2) → Fin n → ℝ) j.succ b))) /
          Matrix.det (fun a b => gaussianPDFReal (p.1 a) T (y b)))) := by
  -- Each endpoint or history coordinate is measurable.
  have hv (i : Fin (k + 2)) (a : Fin n) : Measurable (fun p :
      (Fin n → ℝ) × (Fin k → Fin n → ℝ) => (Fin.snoc (Fin.cons p.1 p.2) y : Fin (k + 2) → Fin n
        → ℝ) i a) := by
    refine Fin.lastCases ?_ ?_ i
    · simpa only [Fin.snoc_last] using
        (measurable_const : Measurable (fun _ : (Fin n → ℝ) × (Fin k → Fin n → ℝ) => y a))
    · intro j
      simp only [Fin.snoc_castSucc]
      refine Fin.cases ?_ ?_ j
      · simp only [Fin.cons_zero]
        exact (measurable_pi_apply a).comp measurable_fst
      · intro l
        simpa only [Fin.cons_succ, Function.comp_def] using
          (measurable_pi_apply a).comp ((measurable_pi_apply l).comp measurable_snd)
  -- Gaussian entries, determinants, products and real normalization are measurable.
  apply Measurable.ennreal_ofReal
  unfold gaussianPDFReal
  fun_prop

/-- The actual ordered bridge has the normalized product of transition determinants
as its finite observation density. The induction builds on
`orderedBrownianBridgeKernel_cut_suffix` using
`orderedBrownianBridgeKernel_empty_lintegral`,
`orderedBrownianBridgeKernel_cut_physical_evaluations`, and
`orderedBridge_transition_product_first_cut`. -/
theorem orderedBrownianBridgeKernel_finite_lintegral {n k : ℕ} (T : ℝ≥0) (hT : (0 : ℝ) < T)
    (x : Fin n → ℝ) (hx : StrictMono x)
    (y : {y : Fin n → ℝ // StrictMono y})
    (t : Fin k → ℝ≥0) (ht0 : ∀ j, (0 : ℝ) < t j)
    (ht : StrictMono t) (htT : ∀ j, t j < T)
    (F : (Fin k → Fin n → ℝ) → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ X, F (fun j i => X i ⟨t j, (t j).coe_nonneg, (htT j).le⟩)
      ∂orderedBrownianBridgeKernel T hT x y) =
    ∫⁻ z in {z : Fin k → Fin n → ℝ | ∀ j, StrictMono (z j)},
      ENNReal.ofReal
        ((∏ j : Fin (k + 1), Matrix.det (fun a b => gaussianPDFReal
          ((Fin.snoc (Fin.cons x z) y.val : Fin (k + 2) → Fin n → ℝ) j.castSucc a)
          ((Fin.snoc (Fin.cons 0 t) T : Fin (k + 2) → ℝ≥0) j.succ -
           (Fin.snoc (Fin.cons 0 t) T : Fin (k + 2) → ℝ≥0) j.castSucc)
          ((Fin.snoc (Fin.cons x z) y.val : Fin (k + 2) → Fin n → ℝ) j.succ b))) /
          Matrix.det (fun a b => gaussianPDFReal (x a) T (y.val b))) * F z ∂volume := by
  -- Induct on the number of interior observations.
  induction k generalizing T x with
  | zero =>
    -- Empty history has the canonical unit mass and its endpoint normalization.
    have he : ∀ X : Fin n → C(Set.Icc (0 : ℝ) (T : ℝ), ℝ),
        (fun j i => X i ⟨t j, (t j).coe_nonneg, (htT j).le⟩) = Fin.elim0 :=
      fun _ => Subsingleton.elim _ _
    simp only [he]
    convert orderedBrownianBridgeKernel_empty_lintegral T hT x hx y F using 1
    simp [Fin.snoc, Fin.cons]
  | succ k ih =>
    -- Cut at the first observation; the remaining elapsed times stay ordered.
    let s := t 0
    let u : Fin k → ℝ≥0 := fun j => t j.succ
    have hs : (0 : ℝ) < s := ht0 0
    have hsT : s < T := htT 0
    have hsu : ∀ j, s < u j := fun j => ht ((show (0 : Fin (k + 1)) < j.succ from Nat.zero_lt_succ
      _))
    have huT : ∀ j, u j < T := fun j => htT j.succ
    have hshift0 : ∀ j, (0 : ℝ) < (u j - s : ℝ≥0) := by
      intro j
      exact_mod_cast (tsub_pos_iff_lt.mpr (hsu j))
    have hshiftT : ∀ j, u j - s < T - s := by
      intro j
      exact tsub_lt_tsub_right_of_le (hsu j).le (huT j)
    have hshiftmono : StrictMono (fun j => u j - s) := by
      intro i j hij
      exact tsub_lt_tsub_right_of_le (hsu i).le (ht (Fin.succ_lt_succ_iff.mpr hij))
    have hq : (0 : ℝ) < (T - s : ℝ≥0) := by
      exact_mod_cast tsub_pos_iff_lt.mpr hsT
    -- Test the physical cut against the first point and the remaining history.
    have hG : Measurable (fun p : (Fin n → ℝ) × (Fin k → Fin n → ℝ) =>
        F (Fin.cons p.1 p.2)) := by
      apply hF.comp
      apply Measurable.of_eval
      intro i
      refine Fin.cases ?_ ?_ i
      · simpa using measurable_fst
      · intro j
        simpa only [Function.comp_def, Fin.cons_succ] using (measurable_pi_apply j).comp
          measurable_snd
    have hcut := orderedBrownianBridgeKernel_cut_physical_evaluations T s hT hs hsT x hx y
      (fun j => (u j : ℝ)) (fun j => (hsu j).le) (fun j => (huT j).le) _ hG
    -- At each chamber point, normalize the shorter history by induction.
    have hind (z : {z : Fin n → ℝ // StrictMono z}) :=
      ih (T - s) hq z.val z.property (fun j => u j - s) hshift0 hshiftmono hshiftT
        (fun w => F (Fin.cons z.val w)) (hF.comp (by
          apply Measurable.of_eval
          intro j
          refine Fin.cases ?_ ?_ j
          · simpa only [Fin.cons_zero] using (measurable_const : Measurable (fun _ : Fin k → Fin n
            → ℝ => z.val))
          · intro i
            simpa using (measurable_pi_apply i : Measurable (fun w : Fin k → Fin n → ℝ => w i))))
    -- Name the first density and the shorter history density.
    let d : (Fin n → ℝ) → ℝ≥0∞ := fun z => ENNReal.ofReal
      (Matrix.det (fun a b => gaussianPDFReal (x a) s (z b)) *
        Matrix.det (fun a b => gaussianPDFReal (z a) (T - s) (y.val b)) /
        Matrix.det (fun a b => gaussianPDFReal (x a) T (y.val b)))
    let R : (Fin n → ℝ) → (Fin k → Fin n → ℝ) → ℝ≥0∞ := fun z w => ENNReal.ofReal
      ((∏ j : Fin (k + 1), Matrix.det (fun a b => gaussianPDFReal
        ((Fin.snoc (Fin.cons z w) y.val : Fin (k + 2) → Fin n → ℝ) j.castSucc a)
        ((Fin.snoc (Fin.cons 0 (fun i => u i - s)) (T - s) : Fin (k + 2) → ℝ≥0) j.succ -
         (Fin.snoc (Fin.cons 0 (fun i => u i - s)) (T - s) : Fin (k + 2) → ℝ≥0) j.castSucc)
        ((Fin.snoc (Fin.cons z w) y.val : Fin (k + 2) → Fin n → ℝ) j.succ b))) /
        Matrix.det (fun a b => gaussianPDFReal (z a) (T - s) (y.val b)))
    let D : (Fin (k + 1) → Fin n → ℝ) → ℝ≥0∞ := fun z => ENNReal.ofReal
      ((∏ j : Fin (k + 2), Matrix.det (fun a b => gaussianPDFReal
        ((Fin.snoc (Fin.cons x z) y.val : Fin (k + 3) → Fin n → ℝ) j.castSucc a)
        ((Fin.snoc (Fin.cons 0 t) T : Fin (k + 3) → ℝ≥0) j.succ -
         (Fin.snoc (Fin.cons 0 t) T : Fin (k + 3) → ℝ≥0) j.castSucc)
        ((Fin.snoc (Fin.cons x z) y.val : Fin (k + 3) → Fin n → ℝ) j.succ b))) /
        Matrix.det (fun a b => gaussianPDFReal (x a) T (y.val b)))
    let I : (Fin n → ℝ) → ℝ≥0∞ := fun z =>
      ∫⁻ w in {w : Fin k → Fin n → ℝ | ∀ j, StrictMono (w j)}, R z w * F (Fin.cons z w) ∂volume
    -- Measurable Gaussian densities give a measurable shorter-history integral.
    have hd : Measurable d := by
      apply Measurable.ennreal_ofReal
      unfold gaussianPDFReal
      fun_prop
    have hR : Measurable (Function.uncurry R) :=
      measurable_orderedBridge_history_density (T - s) (fun i => u i - s) y.val
    have hpair : Measurable (fun z : Fin (k + 1) → Fin n → ℝ => (x, z)) :=
      measurable_const.prodMk measurable_id
    have hD : Measurable D := by
      simpa only [Function.comp_def] using (measurable_orderedBridge_history_density T t y.val).comp
        hpair
    have hRF : Measurable (fun p : (Fin n → ℝ) × (Fin k → Fin n → ℝ) =>
        R p.1 p.2 * F (Fin.cons p.1 p.2)) := hR.mul hG
    have hI : Measurable I := hRF.lintegral_prod_right
    have hC : MeasurableSet {z : Fin n → ℝ | StrictMono z} := by
      change MeasurableSet {z : Fin n → ℝ | ∀ i j, i < j → z i < z j}
      simp_rw [Set.ofPred_forall]
      exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun j =>
        MeasurableSet.iInter fun _ => measurableSet_lt (measurable_pi_apply i) (measurable_pi_apply
          j)
    -- Identify the physical cut observations with the original and shifted grids.
    have htime (j : Fin k) : ((u j - s : ℝ≥0) : ℝ) = (u j : ℝ) - s :=
      NNReal.coe_sub (hsu j).le
    simp_rw [← htime] at hcut
    have hobs (X : Fin n → C(Set.Icc (0 : ℝ) (T : ℝ), ℝ)) :
        Fin.cons (fun i => X i ⟨s, s.coe_nonneg, hsT.le⟩)
          (fun j i => X i ⟨(u j : ℝ), s.coe_nonneg.trans (show (s : ℝ) ≤ u j from (hsu j).le),
            (huT j).le⟩) =
        (fun j i => X i ⟨t j, (t j).coe_nonneg, (htT j).le⟩) := by
      ext j i
      refine Fin.cases ?_ ?_ j
      · rfl
      · intro l; rfl
    simp_rw [hobs] at hcut
    change _ = ∫⁻ z in {z : Fin (k + 1) → Fin n → ℝ | ∀ j, StrictMono (z j)}, D z * F z ∂volume
    calc
      _ = ∫⁻ z : {z : Fin n → ℝ // StrictMono z}, I z.val
          ∂(((volume.withDensity d).restrict {z | StrictMono z}).comap Subtype.val) :=
        hcut.trans (lintegral_congr fun z => hind z)
      -- Transfer subtype chamber volume and its density to ordinary restricted volume.
      _ = ∫⁻ z in {z : Fin n → ℝ | StrictMono z}, d z * I z ∂volume := by
        refine (lintegral_subtype_comap (μ := (volume.withDensity d).restrict {z | StrictMono z}) hC
          I).trans ?_
        rw [Measure.restrict_restrict hC, Set.inter_self,
          restrict_withDensity hC, lintegral_withDensity_eq_lintegral_mul _ hd hI]
        rfl
      -- Extract the first density and cancel the shorter positive heat determinant.
      _ = ∫⁻ z in {z : Fin n → ℝ | StrictMono z},
          ∫⁻ w in {w : Fin k → Fin n → ℝ | ∀ j, StrictMono (w j)},
            D (Fin.cons z w) * F (Fin.cons z w) ∂volume ∂volume := by
        apply setLIntegral_congr_fun hC
        intro z hz
        dsimp only [I]
        have hRFz : Measurable (fun w => R z w * F (Fin.cons z w)) := by
          simpa only [Function.comp_def] using hRF.comp
            (measurable_const.prodMk measurable_id : Measurable (fun w : Fin k → Fin n → ℝ => (z,
              w)))
        rw [← lintegral_const_mul (d z) hRFz]
        apply lintegral_congr
        intro w
        -- Split the full determinant product and cancel the positive tail normalizer.
        have hdens : d z * R z w = D (Fin.cons z w) := by
          dsimp only [d, R, D]
          have htcons : Fin.cons s u = t := Fin.cons_self_tail t
          rw [← htcons, orderedBridge_transition_product_first_cut T s u (fun j => (hsu j).le)]
          exact orderedBridge_density_cancel T s hT hs hsT x z y.val hx hz y.property _
        rw [← mul_assoc, hdens]
      -- Reassemble the first and remaining chamber volumes into the full history.
      _ = _ := (lintegral_ascending_observation_volume_cons _ (hD.mul hF)).symm

end PathLaws.DL
