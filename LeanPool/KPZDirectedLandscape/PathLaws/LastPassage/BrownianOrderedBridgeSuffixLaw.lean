/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianOrderedBridgeInteriorDensity

/-! # Ordered bridge suffix laws -/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

namespace PathLaws.DL

/-- The conditional suffix product and the bridge product started at the cut
have the same unit-clock law, by `productSuffixKernel_apply` and
`BrownianBridgeGibbs.map_bridgeTimeChange_brownianBridgeLaw`. -/
theorem map_productSuffixKernel_bridgeTimeChange {n : ℕ} {T s : ℝ≥0}
    (hs : s < T) (y : Fin n → ℝ)
    (p : Fin n → C(Icc (0 : ℝ) (s : ℝ), ℝ)) :
    let hq : (0 : ℝ) < (T - s : ℝ≥0) := by
      exact_mod_cast tsub_pos_iff_lt.mpr hs
    (productSuffixKernel hs y p).map
      (fun X i => BrownianBridgeGibbs.bridgeTimeChange (show (s : ℝ) < T from hs) (X i)) =
      (Measure.pi fun i => (brownianBridgeLaw hq
        (p i ⟨s, s.coe_nonneg, le_rfl⟩) (y i) standardWienerPathLaw :
          Measure C(Icc (0 : ℝ) ((T - s : ℝ≥0) : ℝ), ℝ))).map
        (fun X i => BrownianBridgeGibbs.bridgeTimeChange hq (X i)) := by
  intro hq
  -- Map both coordinate products to the common unit interval.
  rw [productSuffixKernel_apply]
  simp_rw [BrownianBridgeGibbs.suffixKernel_apply]
  rw [Measure.pi_map_pi (fun _ =>
    (BrownianBridgeGibbs.continuous_bridgeTimeChange _).measurable.aemeasurable),
    Measure.pi_map_pi (fun _ =>
      (BrownianBridgeGibbs.continuous_bridgeTimeChange _).measurable.aemeasurable)]
  congr 1
  funext i
  -- The scalar affine bridge laws have the same duration and endpoints.
  rw [BrownianBridgeGibbs.map_bridgeTimeChange_brownianBridgeLaw,
    BrownianBridgeGibbs.map_bridgeTimeChange_brownianBridgeLaw]
  congr 2
  apply Subtype.ext
  simp only [NNReal.coe_sub hs.le, sub_zero]

-- An affine clock visits every point of the physical bridge interval.
private theorem ordered_timeChange_iff {n : ℕ} {a b : ℝ} (h : a < b)
    (X : Fin n → C(Icc a b, ℝ)) :
    (∀ u, StrictMono (fun i => BrownianBridgeGibbs.bridgeTimeChange h (X i) u)) ↔
      (∀ u, StrictMono (fun i => X i u)) := by
  constructor
  · intro hX u
    -- Pull a physical time back to its unit-clock coordinate.
    let v : Icc (0 : ℝ) 1 := ⟨(u.val - a) / (b - a),
      div_nonneg (sub_nonneg.mpr u.property.1) (sub_pos.mpr h).le,
      (div_le_one (sub_pos.mpr h)).mpr (sub_le_sub_right u.property.2 a)⟩
    have hv : BrownianBridgeGibbs.bridgeUnitTime h v = u := by
      apply Subtype.ext
      change a + (b - a) * ((u.val - a) / (b - a)) = u.val
      rw [mul_div_cancel₀ _ (sub_pos.mpr h).ne']
      exact add_sub_cancel a u.val
    simpa only [BrownianBridgeGibbs.bridgeTimeChange, ContinuousMap.comp_apply, hv] using hX v
  · -- Each unit-clock time maps into the physical interval.
    intro hX u
    exact hX (BrownianBridgeGibbs.bridgeUnitTime h u)

/-- Restricting the conditional suffix product to survival gives, on a common
unit clock, the restricted bridge law from the cut value. This follows from
`map_productSuffixKernel_bridgeTimeChange` and `orderedBridgeRestricted`. -/
theorem map_restrict_productSuffixKernel_bridgeTimeChange {n : ℕ} {T s : ℝ≥0}
    (hs : s < T) (y : Fin n → ℝ)
    (p : Fin n → C(Icc (0 : ℝ) (s : ℝ), ℝ)) :
    let hq : (0 : ℝ) < (T - s : ℝ≥0) := by
      exact_mod_cast tsub_pos_iff_lt.mpr hs
    ((productSuffixKernel hs y p).restrict
      {X | ∀ u, StrictMono (fun i => X i u)}).map
        (fun X i => BrownianBridgeGibbs.bridgeTimeChange (show (s : ℝ) < T from hs) (X i)) =
      (orderedBridgeRestricted (T - s) hq
        (fun i => p i ⟨s, s.coe_nonneg, le_rfl⟩) y).map
          (fun X i => BrownianBridgeGibbs.bridgeTimeChange hq (X i)) := by
  intro hq
  let U := {X : Fin n → C(Icc (0 : ℝ) 1, ℝ) | ∀ u, StrictMono (fun i => X i u)}
  have hU : MeasurableSet U := measurableSet_ordered_paths
  have hm {a b : ℝ} (h : a < b) : Measurable
      (fun X : Fin n → C(Icc a b, ℝ) =>
        fun i => BrownianBridgeGibbs.bridgeTimeChange h (X i)) :=
    .of_eval fun i => (BrownianBridgeGibbs.continuous_bridgeTimeChange h).measurable.comp
      (measurable_pi_apply i)
  have hp {a b : ℝ} (h : a < b) :
      (fun X : Fin n → C(Icc a b, ℝ) =>
        fun i => BrownianBridgeGibbs.bridgeTimeChange h (X i)) ⁻¹' U =
        {X | ∀ u, StrictMono (fun i => X i u)} := by
    ext X
    exact ordered_timeChange_iff h X
  -- Both physical survival events are preimages of the same unit-clock event.
  rw [← hp (show (s : ℝ) < T from hs), ← Measure.restrict_map (hm _) hU]
  change _ = ((Measure.pi fun i => (brownianBridgeLaw hq
    (p i ⟨s, s.coe_nonneg, le_rfl⟩) (y i) standardWienerPathLaw :
      Measure C(Icc (0 : ℝ) ((T - s : ℝ≥0) : ℝ), ℝ))).restrict _).map _
  rw [← hp hq, ← Measure.restrict_map (hm _) hU]
  -- Restrict the common unconditioned law to that event.
  rw [map_productSuffixKernel_bridgeTimeChange hs y p]

/-- At an ascending cut, the surviving suffix is its survival mass times
`orderedBrownianBridgeKernel`, by `map_restrict_productSuffixKernel_bridgeTimeChange`
and `orderedBrownianBridgeKernel_smul`. -/
theorem map_restrict_productSuffixKernel_eq_ordered {n : ℕ} {T s : ℝ≥0}
    (hs : s < T) (y : Fin n → ℝ) (hy : StrictMono y)
    (p : Fin n → C(Icc (0 : ℝ) (s : ℝ), ℝ))
    (hp : StrictMono (fun i => p i ⟨s, s.coe_nonneg, le_rfl⟩)) :
    let hq : (0 : ℝ) < (T - s : ℝ≥0) := by
      exact_mod_cast tsub_pos_iff_lt.mpr hs
    ((productSuffixKernel hs y p).restrict
      {X | ∀ u, StrictMono (fun i => X i u)}).map
        (fun X i => BrownianBridgeGibbs.bridgeTimeChange (show (s : ℝ) < T from hs) (X i)) =
      (productSuffixKernel hs y p {X | ∀ u, StrictMono (fun i => X i u)}) •
        (orderedBrownianBridgeKernel (T - s) hq
          (fun i => p i ⟨s, s.coe_nonneg, le_rfl⟩) ⟨y, hy⟩).map
            (fun X i => BrownianBridgeGibbs.bridgeTimeChange hq (X i)) := by
  intro hq
  let z := fun i => p i ⟨s, s.coe_nonneg, le_rfl⟩
  let S := {X : Fin n → C(Icc (s : ℝ) (T : ℝ), ℝ) |
    ∀ u, StrictMono (fun i => X i u)}
  have hclock {a b : ℝ} (h : a < b) : Measurable
      (fun X : Fin n → C(Icc a b, ℝ) =>
        fun i => BrownianBridgeGibbs.bridgeTimeChange h (X i)) :=
    .of_eval fun i => (BrownianBridgeGibbs.continuous_bridgeTimeChange h).measurable.comp
      (measurable_pi_apply i)
  -- The common-clock restricted laws have the same total mass.
  have hmass : productSuffixKernel hs y p S =
      orderedBridgeRestricted (T - s) hq z y univ := by
    have h := congrArg (fun μ => μ univ)
      (map_restrict_productSuffixKernel_bridgeTimeChange hs y p)
    rw [Measure.map_apply (hclock _) MeasurableSet.univ,
      Measure.map_apply (hclock _) MeasurableSet.univ] at h
    simpa only [Set.preimage_univ, Measure.restrict_apply_univ, S, z] using h
  -- Positive survival cancels the normalization of the literal ordered kernel.
  rw [map_restrict_productSuffixKernel_bridgeTimeChange hs y p, hmass,
    ← Measure.map_smul (hf := (hclock hq).aemeasurable),
    orderedBrownianBridgeKernel_smul (T - s) hq z hp ⟨y, hy⟩]

/-- The restricted bridge product is measurable in its starting vector, by
`continuous_brownianBridgePath_joint_provider`. -/
theorem measurable_orderedBridgeRestricted_start {n : ℕ} (T : ℝ≥0)
    (hT : (0 : ℝ) < T) (y : Fin n → ℝ) :
    Measurable (fun x : Fin n → ℝ => orderedBridgeRestricted T hT x y) := by
  let A := {X : Fin n → C(Icc (0 : ℝ) (T : ℝ), ℝ) |
    ∀ u, StrictMono (fun i => X i u)}
  let S := fun q : (Fin n → ℝ) × (Fin n → NonnegativePath) =>
    fun i => brownianBridgePath hT (q.1 i) (y i) (q.2 i)
  have hA : MeasurableSet A := measurableSet_ordered_paths
  have hS : Measurable S := by
    apply Measurable.of_eval
    intro i
    have hi : Measurable (fun q : (Fin n → ℝ) × (Fin n → NonnegativePath) =>
        ((q.1 i, y i), q.2 i)) :=
      (((measurable_pi_apply i).comp measurable_fst).prodMk measurable_const).prodMk
        ((measurable_pi_apply i).comp measurable_snd)
    exact (continuous_brownianBridgePath_joint_provider hT).measurable.comp hi
  -- Test the measure-valued map on measurable events.
  apply Measure.measurable_of_measurable_coe
  intro E hE
  have hm := ((measurable_const : Measurable (fun _ : Fin n → C(Icc (0 : ℝ) (T : ℝ), ℝ) =>
    (1 : ℝ≥0∞))).indicator (hE.inter hA)).comp hS
  have hi := hm.lintegral_prod_right'
    (ν := Measure.pi fun _ : Fin n => (standardWienerPathLaw : Measure NonnegativePath))
  convert hi using 1
  funext x
  -- The common Wiener product maps to the independent bridge product.
  have hx : Measurable (fun w : Fin n → NonnegativePath =>
      fun i => brownianBridgePath hT (x i) (y i) (w i)) :=
    hS.comp (measurable_const.prodMk measurable_id)
  change (Measure.pi fun i => (brownianBridgeLaw hT (x i) (y i) standardWienerPathLaw :
    Measure C(Icc (0 : ℝ) (T : ℝ), ℝ))).restrict A E = _
  rw [Measure.restrict_apply hE, ← lintegral_indicator_one (hE.inter hA)]
  change (∫⁻ a, (E ∩ A).indicator (fun _ => (1 : ℝ≥0∞)) a ∂_) =
    ∫⁻ (w : Fin n → NonnegativePath), (E ∩ A).indicator (fun _ => (1 : ℝ≥0∞))
      (fun i => brownianBridgePath hT (x i) (y i) (w i)) ∂_
  rw [← lintegral_map (measurable_const.indicator (hE.inter hA)) hx]
  congr 1
  rw [Measure.pi_map_pi (fun i => (measurable_brownianBridgePath hT (x i) (y i)).aemeasurable)]
  rfl

/-- The literal ordered bridge probability law is measurable in an ascending
starting vector, by `measurable_orderedBridgeRestricted_start`. -/
theorem measurable_orderedBrownianBridgeKernel_start {n : ℕ} (T : ℝ≥0)
    (hT : (0 : ℝ) < T) (y : {y : Fin n → ℝ // StrictMono y}) :
    Measurable (fun x : {x : Fin n → ℝ // StrictMono x} =>
      orderedBrownianBridgeKernel T hT x.val y) := by
  have hm : Measurable (fun x : {x : Fin n → ℝ // StrictMono x} =>
      orderedBridgeRestricted T hT x.val y.val) :=
    (measurable_orderedBridgeRestricted_start T hT y.val).comp measurable_subtypeVal
  -- Both the survival mass and the restricted law depend measurably on the start.
  apply Measure.measurable_of_measurable_coe
  intro E hE
  change Measurable (fun x : {x : Fin n → ℝ // StrictMono x} =>
    (orderedBridgeRestricted T hT x.val y.val univ)⁻¹ *
      orderedBridgeRestricted T hT x.val y.val E)
  exact ((Measure.measurable_coe MeasurableSet.univ).comp hm).inv.mul
    ((Measure.measurable_coe hE).comp hm)

/-- The joint prefix-suffix law of the surviving bridge is the independent
bridge compProd restricted to survival on both intervals, by
`ordered_bridge_paths_split` and `map_vector_prefix_suffix_brownianBridge_product`. -/
theorem map_orderedBridgeRestricted_prefix_suffix {n : ℕ} (T s : ℝ≥0)
    (hT : (0 : ℝ) < T) (hs : s < T) (x y : Fin n → ℝ) :
    (orderedBridgeRestricted T hT x y).map
      (fun X => (fun i => prefixPath hs.le (X i),
        fun i => BrownianBridgeGibbs.bridgeSuffix (c := s) (X i))) =
    ((Measure.pi fun i => (brownianBridgeLaw hT (x i) (y i) standardWienerPathLaw :
      Measure C(Icc (0 : ℝ) (T : ℝ), ℝ)).map (prefixPath hs.le)) ⊗ₘ
        productSuffixKernel hs y).restrict
          ({p | ∀ u, StrictMono (fun i => p i u)} ×ˢ
            {q | ∀ u, StrictMono (fun i => q i u)}) := by
  let P := fun X : Fin n → C(Icc (0 : ℝ) (T : ℝ), ℝ) =>
    fun i => prefixPath hs.le (X i)
  let S := fun X : Fin n → C(Icc (0 : ℝ) (T : ℝ), ℝ) =>
    fun i => BrownianBridgeGibbs.bridgeSuffix (c := s) (X i)
  let A := {p : Fin n → C(Icc (0 : ℝ) (s : ℝ), ℝ) |
    ∀ u, StrictMono (fun i => p i u)}
  let B := {q : Fin n → C(Icc (s : ℝ) (T : ℝ), ℝ) |
    ∀ u, StrictMono (fun i => q i u)}
  have hP : Measurable P := .of_eval fun i =>
    (BrownianBridgeGibbs.measurable_prefixPath hs.le).comp (measurable_pi_apply i)
  have hS : Measurable S := .of_eval fun i =>
    BrownianBridgeGibbs.measurable_bridgeSuffix.comp (measurable_pi_apply i)
  have hA : MeasurableSet A := measurableSet_ordered_paths
  have hB : MeasurableSet B := measurableSet_ordered_paths
  -- Splitting survival identifies the preimage of the product event.
  have hsplit : (fun X => (P X, S X)) ⁻¹' (A ×ˢ B) =
      {X | ∀ u, StrictMono (fun i => X i u)} := by
    ext X
    exact (ordered_bridge_paths_split T s hs X).symm
  change ((Measure.pi fun i => (brownianBridgeLaw hT (x i) (y i) standardWienerPathLaw :
    Measure C(Icc (0 : ℝ) (T : ℝ), ℝ))).restrict _).map (fun X => (P X, S X)) = _
  rw [← hsplit, ← Measure.restrict_map (hP.prodMk hS) (hA.prod hB)]
  -- Apply the joint unconditioned bridge law before restricting.
  rw [map_vector_prefix_suffix_brownianBridge_product T s hT hs x y]

/-- Integrating a joint prefix and unit-clock suffix test under the surviving
bridge splits over both survival events, by
`map_orderedBridgeRestricted_prefix_suffix` and `Measure.setLIntegral_compProd`. -/
theorem lintegral_orderedBridgeRestricted_prefix_suffix {n : ℕ} (T s : ℝ≥0)
    (hT : (0 : ℝ) < T) (hs : s < T) (x y : Fin n → ℝ)
    (F : (Fin n → C(Icc (0 : ℝ) (s : ℝ), ℝ)) ×
      (Fin n → C(Icc (0 : ℝ) 1, ℝ)) → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ X, F (fun i => prefixPath hs.le (X i),
      fun i => BrownianBridgeGibbs.bridgeTimeChange (show (s : ℝ) < T from hs)
        (BrownianBridgeGibbs.bridgeSuffix (c := s) (X i)))
      ∂orderedBridgeRestricted T hT x y) =
    ∫⁻ p in {p | ∀ u, StrictMono (fun i => p i u)},
      ∫⁻ q in {q | ∀ u, StrictMono (fun i => q i u)},
        F (p, fun i => BrownianBridgeGibbs.bridgeTimeChange
          (show (s : ℝ) < T from hs) (q i)) ∂productSuffixKernel hs y p
      ∂(Measure.pi fun i => (brownianBridgeLaw hT (x i) (y i) standardWienerPathLaw :
        Measure C(Icc (0 : ℝ) (T : ℝ), ℝ)).map (prefixPath hs.le)) := by
  let P := fun X : Fin n → C(Icc (0 : ℝ) (T : ℝ), ℝ) =>
    fun i => prefixPath hs.le (X i)
  let S := fun X : Fin n → C(Icc (0 : ℝ) (T : ℝ), ℝ) =>
    fun i => BrownianBridgeGibbs.bridgeSuffix (c := s) (X i)
  let U := fun q : Fin n → C(Icc (s : ℝ) (T : ℝ), ℝ) =>
    fun i => BrownianBridgeGibbs.bridgeTimeChange (show (s : ℝ) < T from hs) (q i)
  let G := fun v : (Fin n → C(Icc (0 : ℝ) (s : ℝ), ℝ)) ×
      (Fin n → C(Icc (s : ℝ) (T : ℝ), ℝ)) => F (v.1, U v.2)
  have hP : Measurable P := .of_eval fun i =>
    (BrownianBridgeGibbs.measurable_prefixPath hs.le).comp (measurable_pi_apply i)
  have hS : Measurable S := .of_eval fun i =>
    BrownianBridgeGibbs.measurable_bridgeSuffix.comp (measurable_pi_apply i)
  have hU : Measurable U := .of_eval fun i =>
    (BrownianBridgeGibbs.continuous_bridgeTimeChange _).measurable.comp (measurable_pi_apply i)
  have hG : Measurable G := hF.comp (measurable_fst.prodMk (hU.comp measurable_snd))
  -- Map the whole bridge to its pair of physical prefix and suffix paths.
  change (∫⁻ X, G (P X, S X) ∂orderedBridgeRestricted T hT x y) = _
  rw [← lintegral_map hG (hP.prodMk hS),
    map_orderedBridgeRestricted_prefix_suffix T s hT hs x y]
  -- Integrate the compProd with survival imposed on each component.
  exact Measure.setLIntegral_compProd hG measurableSet_ordered_paths measurableSet_ordered_paths

/-- A jointly measurable cut-vector and suffix test remains measurable after
integration against the actual ordered kernel, by
`measurable_orderedBrownianBridgeKernel_start`. -/
theorem measurable_orderedBrownianBridgeKernel_start_lintegral {n : ℕ} (T : ℝ≥0)
    (hT : (0 : ℝ) < T) (y : {y : Fin n → ℝ // StrictMono y})
    (F : (Fin n → ℝ) × (Fin n → C(Icc (0 : ℝ) 1, ℝ)) → ℝ≥0∞)
    (hF : Measurable F) :
    Measurable (fun x : {x : Fin n → ℝ // StrictMono x} =>
      ∫⁻ X, F (x.val, fun i => BrownianBridgeGibbs.bridgeTimeChange hT (X i))
        ∂orderedBrownianBridgeKernel T hT x.val y) := by
  let K : Kernel {x : Fin n → ℝ // StrictMono x}
      (Fin n → C(Icc (0 : ℝ) (T : ℝ), ℝ)) :=
    ⟨fun x => orderedBrownianBridgeKernel T hT x.val y,
      measurable_orderedBrownianBridgeKernel_start T hT y⟩
  have : IsMarkovKernel K := ⟨fun x =>
    (orderedBrownianBridgeKernel_isMarkov T hT x.val x.property).isProbabilityMeasure y⟩
  have hU : Measurable (fun X : Fin n → C(Icc (0 : ℝ) (T : ℝ), ℝ) =>
      fun i => BrownianBridgeGibbs.bridgeTimeChange hT (X i)) :=
    .of_eval fun i => (BrownianBridgeGibbs.continuous_bridgeTimeChange hT).measurable.comp
      (measurable_pi_apply i)
  have hG : Measurable (fun p : {x : Fin n → ℝ // StrictMono x} ×
      (Fin n → C(Icc (0 : ℝ) (T : ℝ), ℝ)) =>
      F (p.1.val, fun i => BrownianBridgeGibbs.bridgeTimeChange hT (p.2 i))) :=
    hF.comp ((measurable_subtypeVal.comp measurable_fst).prodMk (hU.comp measurable_snd))
  -- Integrate the jointly measurable test against the measurable law.
  exact hG.lintegral_kernel_prod_right' (κ := K)

/-- The surviving bridge disintegrates at its ordered cut vector against the
actual ordered suffix law, by `lintegral_orderedBridgeRestricted_prefix_suffix`,
`map_restrict_productSuffixKernel_eq_ordered`, and
`map_orderedBridgeRestricted_prefix`. -/
theorem lintegral_orderedBridgeRestricted_cut_suffix {n : ℕ} (T s : ℝ≥0)
    (hT : (0 : ℝ) < T) (hs : s < T) (x : Fin n → ℝ)
    (y : {y : Fin n → ℝ // StrictMono y})
    (F : (Fin n → ℝ) × (Fin n → C(Icc (0 : ℝ) 1, ℝ)) → ℝ≥0∞)
    (hF : Measurable F) :
    let hq : (0 : ℝ) < (T - s : ℝ≥0) := by
      exact_mod_cast tsub_pos_iff_lt.mpr hs
    (∫⁻ X, F (fun i => X i ⟨s, s.coe_nonneg, hs.le⟩,
      fun i => BrownianBridgeGibbs.bridgeTimeChange (show (s : ℝ) < T from hs)
        (BrownianBridgeGibbs.bridgeSuffix (c := s) (X i)))
      ∂orderedBridgeRestricted T hT x y.val) =
    ∫⁻ z : {z : Fin n → ℝ // StrictMono z},
      ∫⁻ X, F (z.val, fun i => BrownianBridgeGibbs.bridgeTimeChange hq (X i))
        ∂orderedBrownianBridgeKernel (T - s) hq z.val y
      ∂(((orderedBridgeRestricted T hT x y.val).map
        (fun X => fun i => X i ⟨s, s.coe_nonneg, hs.le⟩)).comap Subtype.val) := by
  classical
  intro hq
  let C : Set (Fin n → ℝ) := {z | StrictMono z}
  let A := {p : Fin n → C(Icc (0 : ℝ) (s : ℝ), ℝ) |
    ∀ u, StrictMono (fun i => p i u)}
  let B := {q : Fin n → C(Icc (s : ℝ) (T : ℝ), ℝ) |
    ∀ u, StrictMono (fun i => q i u)}
  let e := fun p : Fin n → C(Icc (0 : ℝ) (s : ℝ), ℝ) =>
    fun i => p i ⟨s, s.coe_nonneg, le_rfl⟩
  let P := fun X : Fin n → C(Icc (0 : ℝ) (T : ℝ), ℝ) =>
    fun i => prefixPath hs.le (X i)
  let M := Measure.pi fun i => (brownianBridgeLaw hT (x i) (y.val i) standardWienerPathLaw :
    Measure C(Icc (0 : ℝ) (T : ℝ), ℝ)).map (prefixPath hs.le)
  let w := fun p => productSuffixKernel hs y.val p B
  let g := fun z : C => ∫⁻ X, F (z.val, fun i =>
    BrownianBridgeGibbs.bridgeTimeChange hq (X i))
      ∂orderedBrownianBridgeKernel (T - s) hq z.val y
  let G := Function.extend (Subtype.val : C → Fin n → ℝ) g (fun _ => 0)
  have hC : MeasurableSet C := by
    change MeasurableSet {z : Fin n → ℝ | ∀ i j, i < j → z i < z j}
    simp_rw [Set.ofPred_forall]
    exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun j =>
      MeasurableSet.iInter fun _ => measurableSet_lt (measurable_pi_apply i) (measurable_pi_apply j)
  have hA : MeasurableSet A := measurableSet_ordered_paths
  have hB : MeasurableSet B := measurableSet_ordered_paths
  have he : Measurable e := .of_eval fun i =>
    (ContinuousMap.measurable_eval _).comp (measurable_pi_apply i)
  have hP : Measurable P := .of_eval fun i =>
    (BrownianBridgeGibbs.measurable_prefixPath hs.le).comp (measurable_pi_apply i)
  have hw : Measurable w := (productSuffixKernel hs y.val).measurable_coe hB
  have hg : Measurable g := measurable_orderedBrownianBridgeKernel_start_lintegral _ hq y F hF
  have hG : Measurable G := (MeasurableEmbedding.subtypeVal hC).measurable_extend hg
    measurable_const
  have hF' : Measurable (fun v : (Fin n → C(Icc (0 : ℝ) (s : ℝ), ℝ)) ×
      (Fin n → C(Icc (0 : ℝ) 1, ℝ)) => F (e v.1, v.2)) :=
    hF.comp ((he.comp measurable_fst).prodMk measurable_snd)
  -- Split the restricted whole bridge into prefix and suffix survival.
  have hsplit := lintegral_orderedBridgeRestricted_prefix_suffix T s hT hs x y.val _ hF'
  change (∫⁻ X, F (e (P X), _) ∂orderedBridgeRestricted T hT x y.val) = _ at hsplit
  change (∫⁻ X, F (e (P X), _) ∂orderedBridgeRestricted T hT x y.val) = _
  rw [hsplit]
  -- On surviving prefixes, the cut is ordered and the suffix identity applies.
  have hinner : ∀ᵐ p ∂M.restrict A,
      (∫⁻ q in B, F (e p, fun i => BrownianBridgeGibbs.bridgeTimeChange
        (show (s : ℝ) < T from hs) (q i)) ∂productSuffixKernel hs y.val p) = w p * G (e p) := by
    filter_upwards [ae_restrict_mem (μ := M) hA] with p hp
    have hz : StrictMono (e p) := hp ⟨s, s.coe_nonneg, le_rfl⟩
    have hval : G (e p) = g ⟨e p, hz⟩ :=
      Subtype.val_injective.extend_apply g (fun _ => 0) ⟨e p, hz⟩
    have hU : Measurable (fun q : Fin n → C(Icc (s : ℝ) (T : ℝ), ℝ) =>
      fun i => BrownianBridgeGibbs.bridgeTimeChange (show (s : ℝ) < T from hs) (q i)) :=
      .of_eval fun i => (BrownianBridgeGibbs.continuous_bridgeTimeChange _).measurable.comp
        (measurable_pi_apply i)
    have hV : Measurable (fun q : Fin n → C(Icc (0 : ℝ) ((T - s : ℝ≥0) : ℝ), ℝ) =>
      fun i => BrownianBridgeGibbs.bridgeTimeChange hq (q i)) :=
      .of_eval fun i => (BrownianBridgeGibbs.continuous_bridgeTimeChange _).measurable.comp
        (measurable_pi_apply i)
    have hFp : Measurable (fun q => F (e p, q)) := hF.comp (measurable_const.prodMk measurable_id)
    rw [← lintegral_map hFp hU,
        map_restrict_productSuffixKernel_eq_ordered hs y.val y.property p hz,
      lintegral_smul_measure, lintegral_map hFp hV, hval]
    rfl
  calc
    _ = ∫⁻ p, w p * G (e p) ∂M.restrict A := lintegral_congr_ae hinner
    _ = ∫⁻ p, G (e p) ∂(M.restrict A).withDensity w := by
      symm
      exact lintegral_withDensity_eq_lintegral_mul _ hw (hG.comp he)
    _ = ∫⁻ p, G (e p) ∂(orderedBridgeRestricted T hT x y.val).map P := by
      rw [map_orderedBridgeRestricted_prefix T s hT hs x y.val]
    _ = ∫⁻ z, G z ∂(orderedBridgeRestricted T hT x y.val).map (e ∘ P) :=
      (lintegral_map hG he).symm.trans (by rw [Measure.map_map he hP])
    _ = ∫⁻ z : C, g z ∂(((orderedBridgeRestricted T hT x y.val).map (e ∘
        P)).comap Subtype.val) := by
      have hsupport : ∀ᵐ z ∂(orderedBridgeRestricted T hT x y.val).map (e ∘ P), z ∈ C := by
        apply (ae_map_iff (he.comp hP).aemeasurable hC).2
        filter_upwards [ae_restrict_mem (μ := Measure.pi fun i =>
          (brownianBridgeLaw hT (x i) (y.val i) standardWienerPathLaw :
            Measure C(Icc (0 : ℝ) (T : ℝ), ℝ))) measurableSet_ordered_paths] with X hX
        exact hX ⟨s, s.coe_nonneg, hs.le⟩
      conv_lhs => rw [← Measure.restrict_eq_self_of_ae_mem hsupport]
      rw [← lintegral_subtype_comap hC G]
      apply lintegral_congr
      intro z
      exact Subtype.val_injective.extend_apply g (fun _ => 0) z

/-- The joint cut vector and unit-clock suffix of the actual ordered bridge
have the exact interior density mixed with the actual ordered suffix kernel,
by `lintegral_orderedBridgeRestricted_cut_suffix` and
`orderedBrownianBridgeKernel_interior_density`. -/
theorem orderedBrownianBridgeKernel_cut_suffix {n : ℕ} (T s : ℝ≥0)
    (hT : (0 : ℝ) < T) (hs : (0 : ℝ) < s) (hsT : s < T)
    (x : Fin n → ℝ) (hx : StrictMono x)
    (y : {y : Fin n → ℝ // StrictMono y})
    (F : (Fin n → ℝ) × (Fin n → C(Icc (0 : ℝ) 1, ℝ)) → ℝ≥0∞)
    (hF : Measurable F) :
    let hq : (0 : ℝ) < (T - s : ℝ≥0) := by
      exact_mod_cast tsub_pos_iff_lt.mpr hsT
    (∫⁻ X, F (fun i => X i ⟨s, s.coe_nonneg, hsT.le⟩,
      fun i => BrownianBridgeGibbs.bridgeTimeChange (show (s : ℝ) < T from hsT)
        (BrownianBridgeGibbs.bridgeSuffix (c := s) (X i)))
      ∂orderedBrownianBridgeKernel T hT x y) =
    ∫⁻ z : {z : Fin n → ℝ // StrictMono z},
      ∫⁻ X, F (z.val, fun i => BrownianBridgeGibbs.bridgeTimeChange hq (X i))
        ∂orderedBrownianBridgeKernel (T - s) hq z.val y
      ∂(((volume.withDensity (fun z : Fin n → ℝ => ENNReal.ofReal
        (Matrix.det (fun i j => gaussianPDFReal (x i) s (z j)) *
          Matrix.det (fun i j => gaussianPDFReal (z i) (T - s) (y.val j)) /
          Matrix.det (fun i j => gaussianPDFReal (x i) T (y.val j))))).restrict
            {z | StrictMono z}).comap Subtype.val) := by
  intro hq
  let e := fun X : Fin n → C(Icc (0 : ℝ) (T : ℝ), ℝ) =>
    fun i => X i ⟨s, s.coe_nonneg, hsT.le⟩
  have he : Measurable e := .of_eval fun i =>
    (ContinuousMap.measurable_eval _).comp (measurable_pi_apply i)
  -- Replace the determinant density by the exact normalized interior law.
  rw [← (orderedBrownianBridgeKernel_interior_density T s hT hs hsT x hx y).1]
  change (∫⁻ X, F (e X, _) ∂((orderedBridgeRestricted T hT x y.val univ)⁻¹ •
      orderedBridgeRestricted T hT x y.val)) =
    ∫⁻ z : {z : Fin n → ℝ // StrictMono z},
      ∫⁻ X, F (z.val, fun i => BrownianBridgeGibbs.bridgeTimeChange hq (X i))
        ∂orderedBrownianBridgeKernel (T - s) hq z.val y
      ∂((((orderedBridgeRestricted T hT x y.val univ)⁻¹ •
        orderedBridgeRestricted T hT x y.val).map e).comap Subtype.val)
  -- Move the common normalization through the marginal and its comap.
  rw [Measure.map_smul (hf := he.aemeasurable), Measure.comap_smul,
    lintegral_smul_measure, lintegral_smul_measure]
  congr 1
  -- The unnormalized joint identity already includes the exact suffix law.
  exact lintegral_orderedBridgeRestricted_cut_suffix T s hT hsT x y F hF

end PathLaws.DL
