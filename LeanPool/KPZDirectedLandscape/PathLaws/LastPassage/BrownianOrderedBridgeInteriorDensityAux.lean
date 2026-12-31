/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianBridgeSurvivalContinuityAux
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianOrderedBridgeLaw
public import LeanPool.KPZDirectedLandscape.PathLaws.Brownian.BridgeDisintegration
public import LeanPool.KPZDirectedLandscape.PathLaws.Brownian.BridgeOccupationAux
public import LeanPool.KPZDirectedLandscape.PathLaws.BrownianBridgeGibbs.NormalizedSuffix
public import LeanPool.KPZDirectedLandscape.PathLaws.Probability.ProductKernel

/-! # Ordered bridge interior density prerequisites -/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

namespace PathLaws.DL

/-- The Gaussian determinant is strictly positive between ordered endpoints,
by `brownian_chamber_bridge_ratio` and `ordered_bridge_paths_pos`. -/
theorem brownian_chamber_det_pos {n : ℕ} (T : ℝ≥0) (hT : (0 : ℝ) < T)
    (x y : Fin n → ℝ) (hx : StrictMono x) (hy : StrictMono y) :
    0 < Matrix.det (fun i j => gaussianPDFReal (x i) T (y j)) := by
  -- Positive bridge survival and the pointwise ratio force a positive numerator.
  have hp := ordered_bridge_paths_pos T hT x y hx hy
  rw [brownian_chamber_bridge_ratio T hT x y hx hy] at hp
  by_contra h
  have hz : ENNReal.ofReal (Matrix.det (fun i j => gaussianPDFReal (x i) T (y j))) = 0 :=
    ENNReal.ofReal_of_nonpos (le_of_not_gt h)
  rw [hz] at hp
  rw [div_eq_mul_inv, zero_mul] at hp
  exact (lt_irrefl 0) hp

/-- The proposed chamber density is measurable, by continuity of the Gaussian
transition determinant in `continuous_brownian_chamber_det`. -/
theorem measurable_ordered_bridge_interior_density {n : ℕ} (s q T : ℝ≥0)
    (x y : Fin n → ℝ) :
    Measurable (Set.indicator {z : Fin n → ℝ | StrictMono z}
      (fun z => ENNReal.ofReal
        (Matrix.det (fun i j => gaussianPDFReal (x i) s (z j)) *
         Matrix.det (fun i j => gaussianPDFReal (z i) q (y j)) /
         Matrix.det (fun i j => gaussianPDFReal (x i) T (y j))))) := by
  -- The chamber is a finite intersection of coordinate inequalities.
  have hc : MeasurableSet {z : Fin n → ℝ | StrictMono z} := by
    change MeasurableSet {z : Fin n → ℝ | ∀ i j, i < j → z i < z j}
    simp_rw [Set.ofPred_forall]
    exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun j =>
      MeasurableSet.iInter fun _ => measurableSet_lt (measurable_pi_apply i) (measurable_pi_apply j)
  -- Both determinants are continuous in the interior vector.
  have hd : Continuous (fun z : Fin n → ℝ =>
      Matrix.det (fun i j => gaussianPDFReal (z i) q (y j))) := by
    unfold gaussianPDFReal
    fun_prop
  exact (ENNReal.measurable_ofReal.comp
    (((continuous_brownian_chamber_det s x).mul hd).div_const _).measurable).indicator hc

/-- The proposed interior density is strictly positive in the chamber, by
`brownian_chamber_det_pos`, itself obtained from the accepted survival ratio. -/
theorem ordered_bridge_interior_density_pos {n : ℕ} (s q T : ℝ≥0)
    (hs : (0 : ℝ) < s) (hq : (0 : ℝ) < q) (hT : (0 : ℝ) < T)
    (x z y : Fin n → ℝ) (hx : StrictMono x) (hz : StrictMono z)
    (hy : StrictMono y) :
    0 < ENNReal.ofReal
      (Matrix.det (fun i j => gaussianPDFReal (x i) s (z j)) *
       Matrix.det (fun i j => gaussianPDFReal (z i) q (y j)) /
       Matrix.det (fun i j => gaussianPDFReal (x i) T (y j))) := by
  -- Apply positive survival separately to the two pieces and the whole bridge.
  have hp := brownian_chamber_det_pos s hs x z hx hz
  have hq' := brownian_chamber_det_pos q hq z y hz hy
  have hd := brownian_chamber_det_pos T hT x y hx hy
  -- The positive real quotient remains positive under ENNReal.ofReal.
  exact ENNReal.ofReal_pos.mpr (div_pos (mul_pos hp hq') hd)

/-- The independent bridge product has the coordinatewise prefix density of
`map_prefixPath_brownianBridgeLaw_eq_withDensity_provider`, including rank zero. -/
theorem map_prefix_brownianBridge_product {n : ℕ} (T s : ℝ≥0)
    (hT : (0 : ℝ) < T) (hs : s < T) (x y : Fin n → ℝ) :
    (Measure.pi fun i => (brownianBridgeLaw hT (x i) (y i) standardWienerPathLaw :
      Measure C(Set.Icc (0 : ℝ) (T : ℝ), ℝ))).map
        (fun X i => prefixPath hs.le (X i)) =
    Measure.pi (fun i =>
      ((standardWienerPathLaw : Measure NonnegativePath).map
        (brownianSegment s (x i))).withDensity
          (fun X => ENNReal.ofReal
            (gaussianPDFReal (X ⟨s, s.coe_nonneg, le_rfl⟩) (T - s) (y i) /
              gaussianPDFReal (x i) T (y i)))) := by
  -- A coordinatewise map preserves the finite independent product.
  rw [Measure.pi_map_pi (fun i =>
    (BrownianBridgeGibbs.measurable_prefixPath hs.le).aemeasurable)]
  congr 1
  funext i
  -- Apply the scalar prefix density to each unit-variance bridge.
  simpa only [BridgeOccupationAux.scaledPathLaw_one, one_mul] using
    map_prefixPath_brownianBridgeLaw_eq_withDensity_provider standardWienerPathLaw
      standardWienerPathLaw_isBrownian 1 T s zero_lt_one hT hs (x i) (y i)

/-- Strict order on a compact bridge interval splits into strict order on
its prefix and suffix, using `prefixPath` and `BrownianBridgeGibbs.bridgeSuffix`. -/
theorem ordered_bridge_paths_split {n : ℕ} (T s : ℝ≥0) (hs : s < T)
    (X : Fin n → C(Set.Icc (0 : ℝ) (T : ℝ), ℝ)) :
    (∀ u, StrictMono (fun i => X i u)) ↔
      (∀ u, StrictMono (fun i => prefixPath hs.le (X i) u)) ∧
      (∀ u, StrictMono (fun i => BrownianBridgeGibbs.bridgeSuffix (c := s) (X i) u)) := by
  constructor
  · -- Restrict an ordered path to either part of the interval.
    intro h
    constructor
    · intro u
      exact h ⟨u.val, u.property.1, u.property.2.trans (show (s : ℝ) ≤ T from hs.le)⟩
    · intro u
      exact h ⟨u.val, s.coe_nonneg.trans u.property.1, u.property.2⟩
  · -- Every time is in the prefix or the suffix, including the split time.
    rintro ⟨hp, hq⟩ u
    by_cases hu : (u : ℝ) ≤ s
    · exact hp ⟨u.val, u.property.1, hu⟩
    · exact hq ⟨u.val, le_of_not_ge hu, u.property.2⟩

/-- The joint prefix and suffix law of independent bridges is the product of
scalar conditional laws from `hasCondDistrib_suffix_brownianBridgeLaw`. -/
theorem map_prefix_suffix_brownianBridge_product {n : ℕ} (T s : ℝ≥0)
    (hT : (0 : ℝ) < T) (hs : s < T) (x y : Fin n → ℝ) :
    (Measure.pi fun i => (brownianBridgeLaw hT (x i) (y i) standardWienerPathLaw :
      Measure C(Set.Icc (0 : ℝ) (T : ℝ), ℝ))).map
        (fun X i => (prefixPath hs.le (X i),
          BrownianBridgeGibbs.bridgeSuffix (c := s) (X i))) =
    Measure.pi (fun i =>
      ((brownianBridgeLaw hT (x i) (y i) standardWienerPathLaw :
        Measure C(Set.Icc (0 : ℝ) (T : ℝ), ℝ)).map (prefixPath hs.le)) ⊗ₘ
          BrownianBridgeGibbs.suffixKernel standardWienerPathLaw hs (y i)) := by
  -- Map the independent bridge coordinates to their prefix-suffix pairs.
  rw [Measure.pi_map_pi (fun i =>
    ((BrownianBridgeGibbs.measurable_prefixPath hs.le).prodMk
      BrownianBridgeGibbs.measurable_bridgeSuffix).aemeasurable)]
  congr 1
  funext i
  -- Each pair has the scalar conditional suffix distribution.
  exact (BrownianBridgeGibbs.hasCondDistrib_suffix_brownianBridgeLaw
    standardWienerPathLaw standardWienerPathLaw_isBrownian hT hs (x i) (y i)).map_eq

/-- The coordinate suffix sampler is jointly measurable by
`BrownianBridgeGibbs.measurable_suffix_sample`. -/
theorem measurable_product_suffix_sample {n : ℕ} {T s : ℝ≥0}
    (hs : s < T) (y : Fin n → ℝ) :
    Measurable (fun q : (Fin n → C(Set.Icc (0 : ℝ) (s : ℝ), ℝ)) ×
        (Fin n → C(Set.Icc (s : ℝ) (T : ℝ), ℝ)) =>
      fun i => BrownianBridgeGibbs.suffixAssemble hs
        (q.1 i ⟨s, s.coe_nonneg, le_rfl⟩) (y i) (q.2 i)) := by
  -- Each coordinate is the scalar measurable sampler applied to a coordinate pair.
  apply Measurable.of_eval
  intro i
  have hm : Measurable (fun q : (Fin n → C(Set.Icc (0 : ℝ) (s : ℝ), ℝ)) ×
      (Fin n → C(Set.Icc (s : ℝ) (T : ℝ), ℝ)) => (q.1 i, q.2 i)) :=
    (((measurable_pi_apply i).comp measurable_fst).prodMk
      ((measurable_pi_apply i).comp measurable_snd))
  exact (BrownianBridgeGibbs.measurable_suffix_sample hs (y i)).comp hm

/-- The finite product suffix kernel samples independent centered suffix bridges
using `BrownianBridgeGibbs.measurable_suffix_sample`. -/
noncomputable def productSuffixKernel {n : ℕ} {T s : ℝ≥0}
    (hs : s < T) (y : Fin n → ℝ) :
    Kernel (Fin n → C(Set.Icc (0 : ℝ) (s : ℝ), ℝ))
      (Fin n → C(Set.Icc (s : ℝ) (T : ℝ), ℝ)) :=
  BrownianBridgeGibbs.sampleKernel
    ⟨Measure.pi (fun _ : Fin n => (brownianBridgeLaw
      (show (s : ℝ) < T from hs) 0 0 standardWienerPathLaw :
        Measure C(Set.Icc (s : ℝ) (T : ℝ), ℝ))), inferInstance⟩
    (fun p w i => BrownianBridgeGibbs.suffixAssemble hs
      (p i ⟨s, s.coe_nonneg, le_rfl⟩) (y i) (w i))
    (measurable_product_suffix_sample hs y)

/-- The product sampler is a probability kernel by
`BrownianBridgeGibbs.isMarkovKernel_sampleKernel`. -/
instance isMarkovKernel_productSuffixKernel {n : ℕ} {T s : ℝ≥0}
    (hs : s < T) (y : Fin n → ℝ) : IsMarkovKernel (productSuffixKernel hs y) :=
  BrownianBridgeGibbs.isMarkovKernel_sampleKernel _ _ _

/-- The finite suffix kernel is the product of the scalar conditional laws
`BrownianBridgeGibbs.suffixKernel_apply`. -/
theorem productSuffixKernel_apply {n : ℕ} {T s : ℝ≥0}
    (hs : s < T) (y : Fin n → ℝ)
    (p : Fin n → C(Set.Icc (0 : ℝ) (s : ℝ), ℝ)) :
    productSuffixKernel hs y p = Measure.pi (fun i =>
      BrownianBridgeGibbs.suffixKernel standardWienerPathLaw hs (y i) (p i)) := by
  -- A coordinatewise map of the fixed product law gives the product of maps.
  change (Measure.pi (fun _ : Fin n => (brownianBridgeLaw
      (show (s : ℝ) < T from hs) 0 0 standardWienerPathLaw :
        Measure C(Set.Icc (s : ℝ) (T : ℝ), ℝ)))).map
      (fun w i => BrownianBridgeGibbs.suffixAssemble hs
        (p i ⟨s, s.coe_nonneg, le_rfl⟩) (y i) (w i)) = _
  rw [Measure.pi_map_pi (fun i =>
    (BrownianBridgeGibbs.measurable_suffix_sample hs (y i)).of_uncurry_left.aemeasurable)]
  rfl

/-- The actual joint vector prefix-suffix law is the prefix product followed
by `productSuffixKernel`, by `map_prefix_suffix_brownianBridge_product` and
`productSuffixKernel_apply`. -/
theorem map_vector_prefix_suffix_brownianBridge_product {n : ℕ} (T s : ℝ≥0)
    (hT : (0 : ℝ) < T) (hs : s < T) (x y : Fin n → ℝ) :
    (Measure.pi fun i => (brownianBridgeLaw hT (x i) (y i) standardWienerPathLaw :
      Measure C(Icc (0 : ℝ) (T : ℝ), ℝ))).map
        (fun X => (fun i => prefixPath hs.le (X i),
          fun i => BrownianBridgeGibbs.bridgeSuffix (c := s) (X i))) =
    (Measure.pi fun i => (brownianBridgeLaw hT (x i) (y i) standardWienerPathLaw :
      Measure C(Icc (0 : ℝ) (T : ℝ), ℝ)).map (prefixPath hs.le)) ⊗ₘ
        productSuffixKernel hs y := by
  -- First obtain independent scalar conditional pairs.
  have hm : Measurable (fun X : Fin n → C(Icc (0 : ℝ) (T : ℝ), ℝ) =>
      fun i => (prefixPath hs.le (X i), BrownianBridgeGibbs.bridgeSuffix (c := s) (X i))) :=
    .of_eval fun i => ((BrownianBridgeGibbs.measurable_prefixPath hs.le).prodMk
      BrownianBridgeGibbs.measurable_bridgeSuffix).comp (measurable_pi_apply i)
  have hr := PathLaws.ProductKernel.regroup_compProd
    (fun i => (brownianBridgeLaw hT (x i) (y i) standardWienerPathLaw :
      Measure C(Icc (0 : ℝ) (T : ℝ), ℝ)).map (prefixPath hs.le))
    (fun i => BrownianBridgeGibbs.suffixKernel standardWienerPathLaw hs (y i))
    (productSuffixKernel hs y) (productSuffixKernel_apply hs y)
  -- Regroup scalar pairs into the two vectors without changing their law.
  rw [← map_prefix_suffix_brownianBridge_product T s hT hs x y,
    Measure.map_map (by fun_prop) hm] at hr
  exact hr

/-- The surviving whole bridge has prefix law weighted by ordered suffix
survival, by `ordered_bridge_paths_split` and
`map_vector_prefix_suffix_brownianBridge_product`. -/
theorem map_orderedBridgeRestricted_prefix {n : ℕ} (T s : ℝ≥0)
    (hT : (0 : ℝ) < T) (hs : s < T) (x y : Fin n → ℝ) :
    (orderedBridgeRestricted T hT x y).map (fun X i => prefixPath hs.le (X i)) =
    ((Measure.pi fun i => (brownianBridgeLaw hT (x i) (y i) standardWienerPathLaw :
      Measure C(Icc (0 : ℝ) (T : ℝ), ℝ)).map (prefixPath hs.le)).restrict
        {p | ∀ u, StrictMono (fun i => p i u)}).withDensity
          (fun p => productSuffixKernel hs y p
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
  -- Test the actual restricted law on a prefix event.
  ext E hE
  rw [Measure.map_apply hP hE, orderedBridgeRestricted, Measure.restrict_apply (hP hE)]
  have hsplit : P ⁻¹' E ∩ {X | ∀ u, StrictMono (fun i => X i u)} =
      (fun X => (P X, S X)) ⁻¹' ((E ∩ A) ×ˢ B) := by
    ext X
    change (P X ∈ E ∧ ∀ u, StrictMono (fun i => X i u)) ↔
      (P X ∈ E ∧ P X ∈ A) ∧ S X ∈ B
    rw [ordered_bridge_paths_split T s hs X]
    exact and_assoc.symm
  rw [hsplit, ← Measure.map_apply (hP.prodMk hS) ((hE.inter hA).prod hB)]
  -- The composition-product rectangle identity integrates suffix survival.
  rw [map_vector_prefix_suffix_brownianBridge_product T s hT hs x y,
    Measure.compProd_apply_prod (hE.inter hA) hB, withDensity_apply _ hE,
    Measure.restrict_restrict hE]

-- Increasing affine parametrization covers the entire physical interval.
private theorem ordered_bridgeTimeChange_iff {n : ℕ} {a b : ℝ} (h : a < b)
    (X : Fin n → C(Icc a b, ℝ)) :
    (∀ u, StrictMono (fun i => BrownianBridgeGibbs.bridgeTimeChange h (X i) u)) ↔
      (∀ u, StrictMono (fun i => X i u)) := by
  constructor
  · intro hX u
    -- Pull each physical time back to its unit-interval coordinate.
    let v : Icc (0 : ℝ) 1 := ⟨(u.val - a) / (b - a),
      div_nonneg (sub_nonneg.mpr u.property.1) (sub_pos.mpr h).le,
      (div_le_one (sub_pos.mpr h)).mpr (sub_le_sub_right u.property.2 a)⟩
    have hv : BrownianBridgeGibbs.bridgeUnitTime h v = u := by
      apply Subtype.ext
      change a + (b - a) * ((u.val - a) / (b - a)) = u.val
      rw [mul_div_cancel₀ _ (sub_pos.mpr h).ne']
      exact add_sub_cancel a u.val
    simpa only [BrownianBridgeGibbs.bridgeTimeChange, ContinuousMap.comp_apply, hv] using hX v
  · -- Order at every physical time also holds at every parametrized time.
    intro hX u
    exact hX (BrownianBridgeGibbs.bridgeUnitTime h u)

/-- Ordered suffix survival equals the duration `T - s` determinant ratio,
by `map_bridgeTimeChange_brownianBridgeLaw`, `productSuffixKernel_apply`, and
`brownian_chamber_bridge_ratio`. -/
theorem productSuffixKernel_ordered {n : ℕ} {T s : ℝ≥0} (hs : s < T)
    (y : Fin n → ℝ) (hy : StrictMono y)
    (p : Fin n → C(Icc (0 : ℝ) (s : ℝ), ℝ))
    (hp : StrictMono (fun i => p i ⟨s, s.coe_nonneg, le_rfl⟩)) :
    productSuffixKernel hs y p {q | ∀ u, StrictMono (fun i => q i u)} =
      ENNReal.ofReal (Matrix.det (fun i j =>
        gaussianPDFReal (p i ⟨s, s.coe_nonneg, le_rfl⟩) (T - s) (y j))) /
      ENNReal.ofReal (∏ i,
        gaussianPDFReal (p i ⟨s, s.coe_nonneg, le_rfl⟩) (T - s) (y i)) := by
  let q := T - s
  have hq : (0 : ℝ) < q := by exact_mod_cast tsub_pos_iff_lt.mpr hs
  let z := fun i => p i ⟨s, s.coe_nonneg, le_rfl⟩
  let U := {X : Fin n → C(Icc (0 : ℝ) 1, ℝ) | ∀ u, StrictMono (fun i => X i u)}
  have hU : MeasurableSet U := measurableSet_ordered_paths
  -- Both physical bridge products have the same law on the unit interval.
  have hm : (productSuffixKernel hs y p).map
      (fun X i => BrownianBridgeGibbs.bridgeTimeChange (show (s : ℝ) < T from hs) (X i)) =
      (Measure.pi fun i => (brownianBridgeLaw hq (z i) (y i) standardWienerPathLaw :
        Measure C(Icc (0 : ℝ) (q : ℝ), ℝ))).map
          (fun X i => BrownianBridgeGibbs.bridgeTimeChange hq (X i)) := by
    rw [productSuffixKernel_apply]
    simp_rw [BrownianBridgeGibbs.suffixKernel_apply]
    rw [Measure.pi_map_pi (fun _ =>
      (BrownianBridgeGibbs.continuous_bridgeTimeChange _).measurable.aemeasurable),
      Measure.pi_map_pi (fun _ =>
        (BrownianBridgeGibbs.continuous_bridgeTimeChange _).measurable.aemeasurable)]
    congr 1
    funext i
    rw [BrownianBridgeGibbs.map_bridgeTimeChange_brownianBridgeLaw,
      BrownianBridgeGibbs.map_bridgeTimeChange_brownianBridgeLaw]
    congr 2
    apply Subtype.ext
    simp only [q, NNReal.coe_sub hs.le, sub_zero]
  -- Parametrization preserves the whole survival event on both carriers.
  have he := congrArg (fun μ => μ U) hm
  have hmeas {a b : ℝ} (h : a < b) : Measurable
      (fun X : Fin n → C(Icc a b, ℝ) =>
        fun i => BrownianBridgeGibbs.bridgeTimeChange h (X i)) :=
    .of_eval fun i => (BrownianBridgeGibbs.continuous_bridgeTimeChange h).measurable.comp
      (measurable_pi_apply i)
  rw [Measure.map_apply (hmeas _) hU, Measure.map_apply (hmeas _) hU] at he
  have hpre {a b : ℝ} (h : a < b) :
      (fun X : Fin n → C(Icc a b, ℝ) =>
        fun i => BrownianBridgeGibbs.bridgeTimeChange h (X i)) ⁻¹' U =
        {X | ∀ u, StrictMono (fun i => X i u)} := by
    ext X
    exact ordered_bridgeTimeChange_iff h X
  rw [hpre, hpre] at he
  rw [he]
  exact brownian_chamber_bridge_ratio q hq z y hp hy

/-- Coordinate rectangle tests multiply scalar densities, by
`PathLaws.ProductKernel.lintegral_product_coordinates`. -/
theorem pi_withDensity_coordinates {n : ℕ} {A : Type*} [MeasurableSpace A]
    (μ : Fin n → Measure A) [∀ i, IsProbabilityMeasure (μ i)]
    (f : Fin n → A → ℝ) (hf : ∀ i, Measurable (f i)) :
    Measure.pi (fun i => (μ i).withDensity (fun a => ENNReal.ofReal (f i a))) =
      (Measure.pi μ).withDensity (fun p => ∏ i, ENNReal.ofReal (f i (p i))) := by
  classical
  -- Rewrite the rectangle integral as a product of coordinate indicators.
  apply Measure.pi_eq
  intro a ha
  rw [withDensity_apply _ (.univ_pi ha), ← lintegral_indicator (.univ_pi ha)]
  have hi : (univ.pi a).indicator (fun p => ∏ i, ENNReal.ofReal (f i (p i))) =
      (fun p => ∏ i, (a i).indicator (fun v => ENNReal.ofReal (f i v)) (p i)) := by
    funext p
    simp only [Set.indicator_apply, mem_pi, mem_univ, forall_const,
      Finset.prod_ite_zero, Finset.mem_univ, forall_const]
  rw [hi, PathLaws.ProductKernel.lintegral_product_coordinates μ _ (fun i =>
    ((hf i).ennreal_ofReal).indicator (ha i))]
  exact Finset.prod_congr rfl fun i _ => by
    rw [lintegral_indicator (ha i), withDensity_apply _ (ha i)]

/-- The joint prefix density relative to the independent Wiener segments is
an endpoint weight, by `map_prefix_brownianBridge_product`. -/
theorem map_prefix_brownianBridge_product_eq_withDensity {n : ℕ} (T s : ℝ≥0)
    (hT : (0 : ℝ) < T) (hs : s < T) (x y : Fin n → ℝ) :
    (Measure.pi fun i => (brownianBridgeLaw hT (x i) (y i) standardWienerPathLaw :
      Measure C(Icc (0 : ℝ) (T : ℝ), ℝ))).map
        (fun X i => prefixPath hs.le (X i)) =
    (Measure.pi fun i => (standardWienerPathLaw : Measure NonnegativePath).map
      (brownianSegment s (x i))).withDensity
        (fun p => ∏ i, ENNReal.ofReal
          (gaussianPDFReal (p i ⟨s, s.coe_nonneg, le_rfl⟩) (T - s) (y i) /
            gaussianPDFReal (x i) T (y i))) := by
  -- Lift the scalar density on rectangles, retaining its dependence only on the endpoint.
  rw [map_prefix_brownianBridge_product T s hT hs x y]
  apply pi_withDensity_coordinates
  intro i
  have he : Measurable (fun p : C(Icc (0 : ℝ) (s : ℝ), ℝ) =>
      p ⟨s, s.coe_nonneg, le_rfl⟩) := ContinuousMap.measurable_eval _
  unfold gaussianPDFReal
  exact (measurable_const.mul (Real.measurable_exp.comp
    (((measurable_const.sub he).pow_const 2).neg.div_const _))).div_const _

/-- The actual surviving bridge interior law is the killed prefix endpoint
law weighted by the suffix determinant divided by the whole free Gaussian
product. Sources: `map_orderedBridgeRestricted_prefix`, `productSuffixKernel_ordered`,
and `brownian_chamber_killed_transition_density`. -/
theorem map_orderedBridgeRestricted_interior {n : ℕ} (T s : ℝ≥0)
    (hT : (0 : ℝ) < T) (hs : (0 : ℝ) < s) (hsT : s < T)
    (x y : Fin n → ℝ) (hx : StrictMono x) (hy : StrictMono y) :
    (orderedBridgeRestricted T hT x y).map
      (fun X => fun i => X i ⟨s, s.coe_nonneg, hsT.le⟩) =
    ((volume.withDensity (fun z : Fin n → ℝ => ENNReal.ofReal
      (Matrix.det (fun i j => gaussianPDFReal (x i) s (z j))))).restrict
        {z | StrictMono z}).withDensity (fun z =>
          ENNReal.ofReal (Matrix.det (fun i j => gaussianPDFReal (z i) (T - s) (y j))) /
            ENNReal.ofReal (∏ i, gaussianPDFReal (x i) T (y i))) := by
  classical
  let W := Measure.pi fun i => (standardWienerPathLaw : Measure NonnegativePath).map
    (brownianSegment s (x i))
  let A := {p : Fin n → C(Icc (0 : ℝ) (s : ℝ), ℝ) |
    ∀ u, StrictMono (fun i => p i u)}
  let e := fun p : Fin n → C(Icc (0 : ℝ) (s : ℝ), ℝ) =>
    fun i => p i ⟨s, s.coe_nonneg, le_rfl⟩
  let f := fun p : Fin n → C(Icc (0 : ℝ) (s : ℝ), ℝ) =>
    ∏ i, ENNReal.ofReal (gaussianPDFReal (e p i) (T - s) (y i) /
      gaussianPDFReal (x i) T (y i))
  let g := fun z : Fin n → ℝ =>
    ENNReal.ofReal (Matrix.det (fun i j => gaussianPDFReal (z i) (T - s) (y j))) /
      ENNReal.ofReal (∏ i, gaussianPDFReal (x i) T (y i))
  have he : Measurable e := .of_eval fun i =>
    (ContinuousMap.measurable_eval _).comp (measurable_pi_apply i)
  have hA : MeasurableSet A := measurableSet_ordered_paths
  have hf : Measurable f := by
    apply Finset.measurable_prod
    intro i hi
    apply Measurable.ennreal_ofReal
    unfold gaussianPDFReal
    exact (measurable_const.mul (Real.measurable_exp.comp
      (((measurable_const.sub ((measurable_pi_apply i).comp he)).pow_const 2).neg.div_const
        _))).div_const _
  have hg : Measurable g := by
    apply Measurable.div_const
    apply Measurable.ennreal_ofReal
    have hd : Continuous (fun z : Fin n → ℝ =>
        Matrix.det (fun i j => gaussianPDFReal (z i) (T - s) (y j))) := by
      unfold gaussianPDFReal
      fun_prop
    exact hd.measurable
  -- Restrict the prefix density to survival and multiply by suffix survival.
  have hprefix := map_orderedBridgeRestricted_prefix T s hT hsT x y
  rw [← Measure.pi_map_pi (fun _ =>
    (BrownianBridgeGibbs.measurable_prefixPath hsT.le).aemeasurable),
    map_prefix_brownianBridge_product_eq_withDensity T s hT hsT x y,
    restrict_withDensity hA] at hprefix
  have hw : (orderedBridgeRestricted T hT x y).map
      (fun X i => prefixPath hsT.le (X i)) =
        (W.restrict A).withDensity (fun p => g (e p)) := by
    rw [hprefix, ← withDensity_mul _ hf
      ((productSuffixKernel hsT y).measurable_coe measurableSet_ordered_paths)]
    apply withDensity_congr_ae
    filter_upwards [ae_restrict_mem (μ := W) hA] with p hp
    -- The intermediate vector is ordered, so the everywhere suffix ratio applies.
    change f p * productSuffixKernel hsT y p
      {q | ∀ u, StrictMono (fun i => q i u)} = g (e p)
    rw [productSuffixKernel_ordered hsT y hy p (hp ⟨s, s.coe_nonneg, le_rfl⟩)]
    have hT0 : T ≠ 0 := by exact_mod_cast hT.ne'
    have hq0 : T - s ≠ 0 := (tsub_pos_iff_lt.mpr hsT).ne'
    have hpos : 0 < ∏ i, gaussianPDFReal (e p i) (T - s) (y i) :=
      Finset.prod_pos fun i _ => gaussianPDFReal_pos _ _ _ hq0
    -- Multiply the scalar Gaussian ratios, then cancel the suffix Gaussian product.
    dsimp [f, g]
    simp_rw [ENNReal.ofReal_div_of_pos (gaussianPDFReal_pos _ _ _ hT0)]
    rw [ENNReal.prod_div_distrib_of_ne_top (fun _ _ => ENNReal.ofReal_ne_top),
      ← ENNReal.ofReal_prod_of_nonneg (fun i _ => gaussianPDFReal_nonneg _ _ _),
      ← ENNReal.ofReal_prod_of_nonneg (fun i _ => gaussianPDFReal_nonneg _ _ _)]
    rw [mul_comm, ENNReal.div_mul_div_cancel (ENNReal.ofReal_pos.mpr hpos).ne'
      ENNReal.ofReal_ne_top]
  -- Move the remaining endpoint weight through evaluation of the actual prefix.
  have hP : Measurable (fun X : Fin n → C(Icc (0 : ℝ) (T : ℝ), ℝ) =>
      fun i => prefixPath hsT.le (X i)) := .of_eval fun i =>
    (BrownianBridgeGibbs.measurable_prefixPath hsT.le).comp (measurable_pi_apply i)
  have hmap : ((W.restrict A).withDensity (fun p => g (e p))).map e =
      ((W.restrict A).map e).withDensity g := by
    ext E hE
    rw [Measure.map_apply he hE, withDensity_apply _ (he hE),
      withDensity_apply _ hE, setLIntegral_map hE hg he]
  have hk : (W.restrict A).map e =
      (volume.withDensity (fun z : Fin n → ℝ => ENNReal.ofReal
        (Matrix.det (fun i j => gaussianPDFReal (x i) s (z j))))).restrict
          {z | StrictMono z} := by
    exact brownian_chamber_killed_transition_density (fun _ => standardWienerPathLaw)
      (fun _ => standardWienerPathLaw_isBrownian) s (by exact_mod_cast hs) x hx
  -- The accepted killed determinant identifies the final endpoint measure.
  change ((orderedBridgeRestricted T hT x y).map (e ∘
    (fun X i => prefixPath hsT.le (X i)))) = _
  rw [← Measure.map_map he hP, hw, hmap, hk]

/-- The actual ordered bridge interior vector has total mass one and lies in
 the ascending chamber, by `orderedBrownianBridgeKernel_isMarkov` and
 `ae_orderedBrownianBridgeKernel`. -/
theorem orderedBrownianBridgeKernel_interior_mass_support {n : ℕ} (T : ℝ≥0)
    (hT : (0 : ℝ) < T) (x : Fin n → ℝ) (hx : StrictMono x)
    (y : {y : Fin n → ℝ // StrictMono y}) (u : Set.Icc (0 : ℝ) (T : ℝ)) :
    let μ := (orderedBrownianBridgeKernel T hT x y).map (fun X => fun i => X i u)
    μ Set.univ = 1 ∧ ∀ᵐ z ∂μ, StrictMono z := by
  intro μ
  -- The actual bridge kernel is a probability law, and evaluation is measurable.
  have : IsMarkovKernel (orderedBrownianBridgeKernel T hT x) :=
    orderedBrownianBridgeKernel_isMarkov T hT x hx
  have he : Measurable (fun X : Fin n → C(Set.Icc (0 : ℝ) (T : ℝ), ℝ) =>
      fun i => X i u) := .of_eval fun i =>
        (ContinuousMap.measurable_eval u).comp (measurable_pi_apply i)
  constructor
  · change Measure.map _ _ Set.univ = 1
    rw [Measure.map_apply he MeasurableSet.univ]
    exact measure_univ
  · -- Ordered paths remain ordered under evaluation at any time.
    have hc : MeasurableSet {z : Fin n → ℝ | StrictMono z} := by
      change MeasurableSet {z : Fin n → ℝ | ∀ i j, i < j → z i < z j}
      simp_rw [Set.ofPred_forall]
      exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun j =>
        MeasurableSet.iInter fun _ => measurableSet_lt (measurable_pi_apply i) (measurable_pi_apply
          j)
    apply (ae_map_iff he.aemeasurable hc).2
    filter_upwards [ae_orderedBrownianBridgeKernel T hT x y] with X hX
    exact hX.2.2 u

end PathLaws.DL
