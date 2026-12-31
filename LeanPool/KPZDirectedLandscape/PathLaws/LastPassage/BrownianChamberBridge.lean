/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianBridgeProductDisintegration
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianChamberDensity

/-! # Brownian chamber bridge disintegration

The restricted bridge mixture in the comparison preceding DOV T:airy-line.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

namespace PathLaws.DL

/-- Restricting the product bridge identity `lintegral_brownianBridge_product`
to paths ordered throughout the interval gives the DOV T:airy-line bridge mixture. -/
theorem lintegral_brownianBridge_product_ordered {n : ℕ} (T : ℝ≥0)
    (hT : (0 : ℝ) < T) (x : Fin n → ℝ)
    (F : (Fin n → C(Icc (0 : ℝ) (T : ℝ), ℝ)) → ℝ≥0∞) (hF : Measurable F) :
    let A := {X : Fin n → C(Icc (0 : ℝ) (T : ℝ), ℝ) |
      ∀ u : Icc (0 : ℝ) (T : ℝ), StrictMono (fun i => X i u)}
    (∫⁻ w, A.indicator F (fun i => brownianChamberPath T (x i) (w i))
      ∂(brownianRowLaw n : Measure (Fin n → NonnegativePath))) =
    ∫⁻ y, ∫⁻ X, F X ∂((Measure.pi fun i =>
      (brownianBridgeLaw hT (x i) (y i) standardWienerPathLaw :
        Measure C(Icc (0 : ℝ) (T : ℝ), ℝ))).restrict A)
      ∂(Measure.pi fun i => gaussianReal (x i) T) := by
  classical
  intro A
  have hA : MeasurableSet A := measurableSet_ordered_paths
  -- Apply the product identity to the indicator of the survival event.
  have h := lintegral_brownianBridge_product T hT x (A.indicator F) (hF.indicator hA)
  -- The indicator integral is the integral against the restricted bridge law.
  simpa only [lintegral_indicator hA] using h

/-- The restricted product bridge integral is measurable in its endpoint, by
`measurable_brownianBridge_product`, for the DOV T:airy-line comparison. -/
theorem measurable_lintegral_brownianBridge_product_ordered {n : ℕ} (T : ℝ≥0)
    (hT : (0 : ℝ) < T) (x : Fin n → ℝ)
    (F : (Fin n → C(Icc (0 : ℝ) (T : ℝ), ℝ)) → ℝ≥0∞) (hF : Measurable F) :
    Measurable (fun y : Fin n → ℝ => ∫⁻ X, F X ∂((Measure.pi fun i =>
      (brownianBridgeLaw hT (x i) (y i) standardWienerPathLaw :
        Measure C(Icc (0 : ℝ) (T : ℝ), ℝ))).restrict
          {X | ∀ u : Icc (0 : ℝ) (T : ℝ), StrictMono (fun i => X i u)})) := by
  classical
  let A := {X : Fin n → C(Icc (0 : ℝ) (T : ℝ), ℝ) |
    ∀ u : Icc (0 : ℝ) (T : ℝ), StrictMono (fun i => X i u)}
  have hA : MeasurableSet A := measurableSet_ordered_paths
  have hm := measurable_brownianBridge_product T hT x
  -- Joint measurability of the sampler gives measurability after integrating noise.
  have hg := ((hF.indicator hA).comp hm).lintegral_prod_right'
    (ν := Measure.pi fun _ : Fin n => (standardWienerPathLaw : Measure NonnegativePath))
  convert hg using 1
  funext y
  -- Map independent Wiener paths to the product of endpoint bridge laws.
  rw [← lintegral_indicator hA]
  have hy : Measurable (fun w : Fin n → NonnegativePath =>
      fun i => brownianBridgePath hT (x i) (y i) (w i)) :=
    hm.comp (measurable_const.prodMk measurable_id)
  change (∫⁻ X, A.indicator F X ∂(Measure.pi fun i =>
    (brownianBridgeLaw hT (x i) (y i) standardWienerPathLaw :
      Measure C(Icc (0 : ℝ) (T : ℝ), ℝ)))) =
    ∫⁻ w, A.indicator F (fun i => brownianBridgePath hT (x i) (y i) (w i))
      ∂(Measure.pi fun _ : Fin n => (standardWienerPathLaw : Measure NonnegativePath))
  rw [← lintegral_map (hF.indicator hA) hy]
  congr 1
  rw [Measure.pi_map_pi (fun i => (measurable_brownianBridgePath hT (x i) (y i)).aemeasurable)]
  rfl

/-- Each coordinate of the product bridge is pinned at its prescribed endpoint,
by `brownianBridgePath_end` in the DOV T:airy-line comparison. -/
theorem ae_brownianBridge_product_endpoint {n : ℕ} (T : ℝ≥0)
    (hT : (0 : ℝ) < T) (x y : Fin n → ℝ) :
    ∀ᵐ X ∂(Measure.pi fun i =>
      (brownianBridgeLaw hT (x i) (y i) standardWienerPathLaw :
        Measure C(Icc (0 : ℝ) (T : ℝ), ℝ))),
      (fun i => X i ⟨T, T.val_nonneg, le_rfl⟩) = y := by
  classical
  have hm : Measurable (fun w : Fin n → NonnegativePath =>
      fun i => brownianBridgePath hT (x i) (y i) (w i)) :=
    (measurable_brownianBridge_product T hT x).comp
      (measurable_const.prodMk measurable_id)
  have he : Measurable (fun X : Fin n → C(Icc (0 : ℝ) (T : ℝ), ℝ) =>
      fun i => X i ⟨T, T.val_nonneg, le_rfl⟩) :=
    measurable_pi_iff.mpr fun i =>
      (ContinuousMap.measurable_eval _).comp (measurable_pi_apply i)
  -- Represent the product law by the measurable sampler.
  have hmap : (Measure.pi fun _ : Fin n =>
      (standardWienerPathLaw : Measure NonnegativePath)).map
      (fun w i => brownianBridgePath hT (x i) (y i) (w i)) =
      Measure.pi (fun i => (brownianBridgeLaw hT (x i) (y i)
        standardWienerPathLaw : Measure C(Icc (0 : ℝ) (T : ℝ), ℝ))) := by
    rw [Measure.pi_map_pi (fun i => (measurable_brownianBridgePath hT (x i) (y i)).aemeasurable)]
    rfl
  rw [← hmap, ae_map_iff hm.aemeasurable (measurableSet_eq_fun he measurable_const)]
  -- The affine sampler ends at the given endpoint for every input path.
  filter_upwards with w
  funext i
  exact brownianBridgePath_end hT (x i) (y i) (w i)

/-- Endpoint tests under the restricted bridge product reduce to its survival
mass, by `ae_brownianBridge_product_endpoint`, for DOV T:airy-line. -/
theorem lintegral_brownianBridge_product_ordered_endpoint {n : ℕ} (T : ℝ≥0)
    (hT : (0 : ℝ) < T) (x y : Fin n → ℝ) (B : Set (Fin n → ℝ)) :
    let A := {X : Fin n → C(Icc (0 : ℝ) (T : ℝ), ℝ) |
      ∀ u : Icc (0 : ℝ) (T : ℝ), StrictMono (fun i => X i u)}
    let Q := Measure.pi fun i =>
      (brownianBridgeLaw hT (x i) (y i) standardWienerPathLaw :
        Measure C(Icc (0 : ℝ) (T : ℝ), ℝ))
    (∫⁻ X, B.indicator (fun _ => (1 : ℝ≥0∞))
      (fun i => X i ⟨T, T.val_nonneg, le_rfl⟩) ∂(Q.restrict A)) =
      B.indicator (fun _ => Q A) y := by
  classical
  intro A Q
  -- Pinning persists after restriction to the survival event.
  have hp := ae_restrict_of_ae (s := A) (ae_brownianBridge_product_endpoint T hT x y)
  have hi : (fun X : Fin n → C(Icc (0 : ℝ) (T : ℝ), ℝ) =>
      B.indicator (fun _ => (1 : ℝ≥0∞)) (fun i => X i ⟨T, T.val_nonneg, le_rfl⟩))
      =ᵐ[Q.restrict A] fun _ => B.indicator (fun _ => (1 : ℝ≥0∞)) y := by
    filter_upwards [hp] with X hX
    rw [hX]
  rw [lintegral_congr_ae hi, lintegral_const, Measure.restrict_apply_univ]
  -- The endpoint indicator selects the survival mass exactly on B.
  by_cases hy : y ∈ B <;> simp [hy]

/-- The killed Brownian endpoint test is the Gaussian mixture of bridge survival
masses, by `lintegral_brownianBridge_product_ordered` and endpoint pinning. -/
theorem lintegral_brownian_chamber_endpoint {n : ℕ} (T : ℝ≥0)
    (hT : (0 : ℝ) < T) (x : Fin n → ℝ)
    (B : Set (Fin n → ℝ)) (hB : MeasurableSet B) :
    let A := {X : Fin n → C(Icc (0 : ℝ) (T : ℝ), ℝ) |
      ∀ u : Icc (0 : ℝ) (T : ℝ), StrictMono (fun i => X i u)}
    (∫⁻ w, A.indicator (fun X => B.indicator (fun _ => (1 : ℝ≥0∞))
      (fun i => X i ⟨T, T.val_nonneg, le_rfl⟩))
      (fun i => brownianChamberPath T (x i) (w i))
      ∂(brownianRowLaw n : Measure (Fin n → NonnegativePath))) =
    ∫⁻ y, B.indicator (fun y => (Measure.pi fun i =>
      (brownianBridgeLaw hT (x i) (y i) standardWienerPathLaw :
        Measure C(Icc (0 : ℝ) (T : ℝ), ℝ))) A) y
      ∂(Measure.pi fun i => gaussianReal (x i) T) := by
  classical
  intro A
  have he : Measurable (fun X : Fin n → C(Icc (0 : ℝ) (T : ℝ), ℝ) =>
      fun i => X i ⟨T, T.val_nonneg, le_rfl⟩) :=
    measurable_pi_iff.mpr fun i =>
      (ContinuousMap.measurable_eval _).comp (measurable_pi_apply i)
  -- Disintegrate the path indicator using the product bridge identity.
  rw [lintegral_brownianBridge_product_ordered T hT x (fun X => B.indicator (fun _ => (1 : ℝ≥0∞))
    (fun i => X i ⟨T, T.val_nonneg, le_rfl⟩))
    ((measurable_const.indicator hB).comp he)]
  -- Endpoint pinning converts each inner integral to its survival mass.
  congr 1
  funext y
  exact lintegral_brownianBridge_product_ordered_endpoint T hT x y B

/-- The killed endpoint law is the independent Gaussian vector law weighted by
bridge survival mass, using `lintegral_brownian_chamber_endpoint`. -/
theorem brownian_chamber_endpoint_bridge_density {n : ℕ} (T : ℝ≥0)
    (hT : (0 : ℝ) < T) (x : Fin n → ℝ) :
    let A := {X : Fin n → C(Icc (0 : ℝ) (T : ℝ), ℝ) |
      ∀ u : Icc (0 : ℝ) (T : ℝ), StrictMono (fun i => X i u)}
    let Q := fun i => (standardWienerPathLaw : Measure NonnegativePath).map
      (brownianChamberPath T (x i))
    ((Measure.pi Q).restrict A).map (fun X => fun i => X i ⟨T, T.val_nonneg, le_rfl⟩) =
      (Measure.pi fun i => gaussianReal (x i) T).withDensity (fun y =>
        (Measure.pi fun i => (brownianBridgeLaw hT (x i) (y i)
          standardWienerPathLaw : Measure C(Icc (0 : ℝ) (T : ℝ), ℝ))) A) := by
  classical
  intro A Q
  let e := fun X : Fin n → C(Icc (0 : ℝ) (T : ℝ), ℝ) =>
    fun i => X i ⟨T, T.val_nonneg, le_rfl⟩
  let g := fun w : Fin n → NonnegativePath =>
    fun i => brownianChamberPath T (x i) (w i)
  let p := fun y : Fin n → ℝ => (Measure.pi fun i =>
    (brownianBridgeLaw hT (x i) (y i) standardWienerPathLaw :
      Measure C(Icc (0 : ℝ) (T : ℝ), ℝ))) A
  have hA : MeasurableSet A := measurableSet_ordered_paths
  have he : Measurable e := measurable_pi_iff.mpr fun i =>
    (ContinuousMap.measurable_eval _).comp (measurable_pi_apply i)
  have hg : Measurable g := measurable_pi_iff.mpr fun i =>
    (measurable_segment T (x i)).comp (measurable_pi_apply i)
  have hQ : (brownianRowLaw n : Measure (Fin n → NonnegativePath)).map g = Measure.pi Q := by
    change (Measure.pi fun _ : Fin n => (standardWienerPathLaw : Measure NonnegativePath)).map g = _
    change (Measure.pi fun _ : Fin n => (standardWienerPathLaw : Measure NonnegativePath)).map (fun
      w i => brownianSegment T (x i) (w i)) = _
    rw [Measure.pi_map_pi (fun i => (measurable_segment T (x i)).aemeasurable)]
    rfl
  -- Test equality on measurable endpoint sets.
  apply Measure.ext
  intro B hB
  rw [Measure.map_apply he hB, Measure.restrict_apply (he hB), ← hQ,
    Measure.map_apply hg ((he hB).inter hA), withDensity_apply _ hB,
    ← lintegral_indicator hB]
  have h := lintegral_brownian_chamber_endpoint T hT x B hB
  change (∫⁻ w, A.indicator (fun X => B.indicator (fun _ => (1 : ℝ≥0∞)) (e X)) (g w)
    ∂(brownianRowLaw n : Measure (Fin n → NonnegativePath))) =
      ∫⁻ y, B.indicator p y ∂(Measure.pi fun i => gaussianReal (x i) T) at h
  rw [← h]
  -- The joint indicator is precisely survival and endpoint membership.
  rw [← lintegral_indicator_one (hg ((he hB).inter hA))]
  congr 1
  funext w
  by_cases ha : g w ∈ A <;> by_cases hb : e (g w) ∈ B <;> simp [ha, hb]

/-- The bridge survival weighting equals the chamber determinant measure, by
`brownian_chamber_killed_transition_density`, for DOV T:airy-line. -/
theorem brownian_chamber_bridge_eq_determinant_measure {n : ℕ} (T : ℝ≥0)
    (hT : (0 : ℝ) < T) (x : Fin n → ℝ) (hx : StrictMono x) :
    (Measure.pi fun i => gaussianReal (x i) T).withDensity (fun y =>
      (Measure.pi fun i => (brownianBridgeLaw hT (x i) (y i)
        standardWienerPathLaw : Measure C(Icc (0 : ℝ) (T : ℝ), ℝ)))
      {X | ∀ u : Icc (0 : ℝ) (T : ℝ), StrictMono (fun i => X i u)}) =
    (volume.withDensity (fun y => ENNReal.ofReal
      (Matrix.det (fun i j => gaussianPDFReal (x i) T (y j))))).restrict
      {y | StrictMono y} := by
  -- Identify both measures with the killed endpoint law of standard Wiener paths.
  rw [← brownian_chamber_endpoint_bridge_density T hT x]
  exact brownian_chamber_killed_transition_density (fun _ => standardWienerPathLaw)
    (fun _ => standardWienerPathLaw_isBrownian) T (by exact_mod_cast hT) x hx

/-- The independent Gaussian endpoint law has the product density, using
`gaussianReal_of_var_ne_zero` for the DOV T:airy-line comparison. -/
theorem brownian_endpoint_gaussian_product_density {n : ℕ} (T : ℝ≥0)
    (hT : (0 : ℝ) < T) (x : Fin n → ℝ) :
    Measure.pi (fun i => gaussianReal (x i) T) =
      (volume : Measure (Fin n → ℝ)).withDensity
        (fun y => ENNReal.ofReal (∏ i, gaussianPDFReal (x i) T (y i))) := by
  classical
  have hT0 : T ≠ 0 := by exact_mod_cast (ne_of_gt hT)
  -- Compare the two measures on measurable rectangles.
  apply Measure.pi_eq
  intro s hs
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs)]
  have hi : Integrable (fun y : Fin n → ℝ => ∏ i, gaussianPDFReal (x i) T (y i)) :=
    Integrable.fintype_prod (fun i => integrable_gaussianPDFReal (x i) T)
  rw [← ofReal_integral_eq_lintegral_ofReal hi.restrict
    (ae_of_all _ fun y => Finset.prod_nonneg (fun i _ => gaussianPDFReal_nonneg (x i) T (y i)))]
  change ENNReal.ofReal (∫ y : Fin n → ℝ, ∏ i, gaussianPDFReal (x i) T (y i)
    ∂(Measure.pi (fun _ : Fin n => (volume : Measure ℝ))).restrict (univ.pi s)) = _
  -- Factor the rectangle integral and apply the scalar Gaussian density formula.
  rw [Measure.restrict_pi_pi, integral_fintype_prod_eq_prod,
    ENNReal.ofReal_prod_of_nonneg (fun i _ => integral_nonneg (gaussianPDFReal_nonneg (x i) T))]
  apply Finset.prod_congr rfl
  intro i _
  rw [gaussianReal_of_var_ne_zero (x i) hT0, withDensity_apply _ (hs i)]
  exact ofReal_integral_eq_lintegral_ofReal (integrable_gaussianPDFReal (x i) T).restrict
    (ae_of_all _ (gaussianPDFReal_nonneg (x i) T))

/-- Bridge survival mass is measurable in the endpoint, by
`measurable_lintegral_brownianBridge_product_ordered`. -/
theorem measurable_brownianBridge_product_survival {n : ℕ} (T : ℝ≥0)
    (hT : (0 : ℝ) < T) (x : Fin n → ℝ) :
    Measurable (fun y : Fin n → ℝ => (Measure.pi fun i =>
      (brownianBridgeLaw hT (x i) (y i) standardWienerPathLaw :
        Measure C(Icc (0 : ℝ) (T : ℝ), ℝ)))
      {X | ∀ u : Icc (0 : ℝ) (T : ℝ), StrictMono (fun i => X i u)}) := by
  -- The integral of one against the restricted bridge law is its survival mass.
  simpa only [lintegral_one, Measure.restrict_apply_univ] using
    (measurable_lintegral_brownianBridge_product_ordered T hT x
      (fun _ => 1) measurable_const)

/-- The Gaussian product times bridge survival equals the chamber determinant
almost everywhere, by `brownian_chamber_bridge_eq_determinant_measure`. -/
theorem brownian_chamber_bridge_ae_density {n : ℕ} (T : ℝ≥0)
    (hT : (0 : ℝ) < T) (x : Fin n → ℝ) (hx : StrictMono x) :
    ∀ᵐ y ∂(volume : Measure (Fin n → ℝ)),
      ENNReal.ofReal (∏ i, gaussianPDFReal (x i) T (y i)) *
        (Measure.pi fun i => (brownianBridgeLaw hT (x i) (y i)
          standardWienerPathLaw : Measure C(Icc (0 : ℝ) (T : ℝ), ℝ)))
          {X | ∀ u : Icc (0 : ℝ) (T : ℝ), StrictMono (fun i => X i u)} =
      {y | StrictMono y}.indicator (fun y => ENNReal.ofReal
        (Matrix.det (fun i j => gaussianPDFReal (x i) T (y j)))) y := by
  classical
  let C : Set (Fin n → ℝ) := {y | StrictMono y}
  let f := fun y : Fin n → ℝ => ENNReal.ofReal (∏ i, gaussianPDFReal (x i) T (y i))
  let p := fun y : Fin n → ℝ => (Measure.pi fun i =>
    (brownianBridgeLaw hT (x i) (y i) standardWienerPathLaw :
      Measure C(Icc (0 : ℝ) (T : ℝ), ℝ)))
      {X | ∀ u : Icc (0 : ℝ) (T : ℝ), StrictMono (fun i => X i u)}
  let d := fun y : Fin n → ℝ => ENNReal.ofReal
    (Matrix.det (fun i j => gaussianPDFReal (x i) T (y j)))
  have hC : MeasurableSet C := by
    change MeasurableSet {y : Fin n → ℝ | ∀ i j, i < j → y i < y j}
    simp_rw [Set.ofPred_forall]
    exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun j =>
      MeasurableSet.iInter fun _ => measurableSet_lt (measurable_pi_apply i) (measurable_pi_apply j)
  have hf : Measurable f := ENNReal.measurable_ofReal.comp
    (Finset.measurable_prod _ fun i _ => (measurable_gaussianPDFReal (x i) T).comp
      (measurable_pi_apply i))
  have hp : Measurable p := measurable_brownianBridge_product_survival T hT x
  have hd : Measurable d := ENNReal.measurable_ofReal.comp (continuous_brownian_chamber_det T
    x).measurable
  -- Both endpoint descriptions are densities relative to Lebesgue measure.
  have hm := brownian_chamber_bridge_eq_determinant_measure T hT x hx
  rw [brownian_endpoint_gaussian_product_density T hT x] at hm
  change ((volume : Measure (Fin n → ℝ)).withDensity f).withDensity p =
    ((volume : Measure (Fin n → ℝ)).withDensity d).restrict C at hm
  rw [← withDensity_mul volume hf hp,
    restrict_withDensity hC, ← withDensity_indicator hC] at hm
  -- Uniqueness of densities gives equality only almost everywhere.
  exact (withDensity_eq_iff_of_sigmaFinite (hf.mul hp).aemeasurable
    (hd.indicator hC).aemeasurable).mp hm

/-- On the ascending chamber, bridge survival is almost everywhere the
determinant divided by the positive Gaussian product, by
`brownian_chamber_bridge_ae_density`. -/
theorem brownian_chamber_bridge_ae_ratio {n : ℕ} (T : ℝ≥0)
    (hT : (0 : ℝ) < T) (x : Fin n → ℝ) (hx : StrictMono x) :
    ∀ᵐ y ∂(volume : Measure (Fin n → ℝ)), StrictMono y →
      (Measure.pi fun i => (brownianBridgeLaw hT (x i) (y i)
        standardWienerPathLaw : Measure C(Icc (0 : ℝ) (T : ℝ), ℝ)))
          {X | ∀ u : Icc (0 : ℝ) (T : ℝ), StrictMono (fun i => X i u)} =
      ENNReal.ofReal (Matrix.det (fun i j => gaussianPDFReal (x i) T (y j))) /
        ENNReal.ofReal (∏ i, gaussianPDFReal (x i) T (y i)) := by
  classical
  have hT0 : T ≠ 0 := by exact_mod_cast (ne_of_gt hT)
  filter_upwards [brownian_chamber_bridge_ae_density T hT x hx] with y hy
  intro hyC
  -- Every scalar Gaussian density is strictly positive at positive time.
  have hpos : 0 < ∏ i, gaussianPDFReal (x i) T (y i) :=
    Finset.prod_pos fun i _ => gaussianPDFReal_pos (x i) T (y i) hT0
  have hne : ENNReal.ofReal (∏ i, gaussianPDFReal (x i) T (y i)) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr hpos).ne'
  have htop : ENNReal.ofReal (∏ i, gaussianPDFReal (x i) T (y i)) ≠ ∞ := ENNReal.ofReal_ne_top
  -- Cancel the finite positive Gaussian product in the almost-everywhere equality.
  rw [Set.indicator_of_mem hyC] at hy
  apply (ENNReal.eq_div_iff hne htop).2
  simpa only [mul_comm] using hy

end PathLaws.DL
