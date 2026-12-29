/-
Copyright (c) 2026 Dean Cureton and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dean Cureton, The Moving Sofa contributors
-/
module

public import LeanPool.MovingSofa.Development.Geometry.Foundations.Development006

/-!
# Integral identities used by the Mamikon area formulas
-/

public section

noncomputable section

namespace MovingSofa.MamikonIntegrals

section

open MeasureTheory

/-- Half the square integral of a bounded measurable family of integrands that is pointwise
convex-linear in its parameter is a quadratic and convex functional of that parameter. -/
theorem sqIntegral_quadratic_convex {α : Type*} {Ω : Type*} [MeasurableSpace Ω]
    (c : unitInterval → α → α → α) (μ : Measure Ω) [IsFiniteMeasure μ] (g : α → Ω → ℝ)
    (hmeas : ∀ x, Measurable (g x)) (hbdd : ∀ x, ∃ C, ∀ ω, |g x ω| ≤ C)
    (hlin : ∀ (s : unitInterval) (x y : α) (ω : Ω),
      g (c s x y) ω = (1 - (s : ℝ)) * g x ω + (s : ℝ) * g y ω)
    (f : α → ℝ) (hf : ∀ x, f x = (∫ ω, g x ω ^ 2 ∂μ) / 2) :
    IsQuadraticFunctional c f ∧ IsConvexFunctional c f false := by
  have hint : ∀ x y, Integrable (fun ω ↦ g x ω * g y ω) μ := by
    intro x y
    obtain ⟨Cx, hCx⟩ := hbdd x
    obtain ⟨Cy, hCy⟩ := hbdd y
    refine Integrable.mono' (integrable_const (|Cx| * |Cy|))
      ((hmeas x).mul (hmeas y)).aestronglyMeasurable (Filter.Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul ((hCx ω).trans (le_abs_self _)) ((hCy ω).trans (le_abs_self _))
      (abs_nonneg _) (abs_nonneg _)
  set B : α → α → ℝ := fun x y ↦ (∫ ω, g x ω * g y ω ∂μ) / 2
  have hBval : ∀ x y, B x y = (∫ ω, g x ω * g y ω ∂μ) / 2 := fun _ _ ↦ rfl
  have hBsymm : ∀ x y, B x y = B y x := fun x y ↦ by
    rw [hBval, hBval, integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ mul_comm _ _)]
  have hBleft : ∀ (s : unitInterval) (x y z : α),
      B (c s x y) z = realCombination s (B x z) (B y z) := by
    intro s x y z
    rw [hBval, hBval, hBval, realCombination,
      integral_congr_ae (Filter.Eventually.of_forall fun ω ↦
        show g (c s x y) ω * g z ω =
            (1 - (s : ℝ)) * (g x ω * g z ω) + (s : ℝ) * (g y ω * g z ω) by
          rw [hlin]; ring),
      integral_add ((hint x z).const_mul _) ((hint y z).const_mul _),
      integral_const_mul, integral_const_mul]
    ring
  have hB : IsConvexBilinear c c realCombination B := by
    refine ⟨fun x s y z ↦ ?_, fun z s x y ↦ hBleft s x y z⟩
    rw [hBsymm x (c s y z), hBleft s y z x, hBsymm y x, hBsymm z x]
  have hfB : ∀ x, f x = B x x := fun x ↦ by
    rw [hf x, hBval, integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ pow_two (g x ω))]
  refine ⟨⟨B, hB, hfB⟩, fun s x y ↦ ?_⟩
  change f (c s x y) ≤ realCombination s (f x) (f y)
  have hnn : 0 ≤ B x x - B x y - B y x + B y y := by
    have i1 : Integrable (fun ω ↦ g x ω * g x ω - g x ω * g y ω) μ := (hint x x).sub (hint x y)
    have i2 : Integrable (fun ω ↦ g x ω * g x ω - g x ω * g y ω - g y ω * g x ω) μ :=
      i1.sub (hint y x)
    have hsplit : (∫ ω, (g x ω * g x ω - g x ω * g y ω - g y ω * g x ω + g y ω * g y ω) ∂μ) =
        (∫ ω, g x ω * g x ω ∂μ) - (∫ ω, g x ω * g y ω ∂μ) - (∫ ω, g y ω * g x ω ∂μ) +
          ∫ ω, g y ω * g y ω ∂μ := by
      rw [integral_add i2 (hint y y), integral_sub i1 (hint y x),
        integral_sub (hint x x) (hint x y)]
    have hpos : 0 ≤ ∫ ω, (g x ω * g x ω - g x ω * g y ω - g y ω * g x ω + g y ω * g y ω) ∂μ :=
      integral_nonneg fun ω ↦ by
        change (0 : ℝ) ≤ g x ω * g x ω - g x ω * g y ω - g y ω * g x ω + g y ω * g y ω
        nlinarith only [sq_nonneg (g x ω - g y ω)]
    rw [hsplit] at hpos
    rw [hBval, hBval, hBval, hBval]
    linarith only [hpos]
  have hexp : B (c s x y) (c s x y) = (1 - (s : ℝ)) ^ 2 * B x x +
      (s : ℝ) * (1 - (s : ℝ)) * (B x y + B y x) + (s : ℝ) ^ 2 * B y y := by
    rw [hBleft s x y (c s x y), realCombination, hB.1 x s x y, hB.1 y s x y, realCombination,
      realCombination]
    ring
  rw [hfB, hfB, hfB, realCombination, hexp]
  nlinarith only [hnn, mul_nonneg (mul_nonneg s.property.1 (sub_nonneg.mpr s.property.2)) hnn]

theorem mamikon_frame_identity (K : ConvexBody Point) {a b : ℝ}
    (hab : a < b) (hturn : b ≤ a + 2 * Real.pi) (z : ContinuousBVPaths a b)
    (S : Set (Set.Icc a b)) (hSmeas : MeasurableSet S)
    (hSa : ∀ t ∈ S, a < (t : ℝ))
    (W Z U T D : Fin 2 → RightContinuousIntervalBV a b)
    (hW : ∀ i t, (W i).toFun t = (edgeVertices K ((t : ℝ) : Real.Angle)).1 i)
    (hWm : ∀ i (E : Set (Set.Icc a b)), MeasurableSet E →
      (∀ t ∈ E, a < (t : ℝ)) →
      intervalStieltjesMeasure (W i) E =
        ∫ u in (fun t : Set.Icc a b ↦ ((t : ℝ) : Real.Angle)) '' E,
          tangentVector u i ∂surfaceAreaMeasure K)
    (hZ : ∀ i t, (Z i).toFun t = z.val t i)
    (hU : ∀ i t, (U i).toFun t = normalVector ((t : ℝ) : Real.Angle) i)
    (hUd : ∀ i, HasIntervalStieltjesDensity (U i)
      (fun t ↦ tangentVector (t : Real.Angle) i))
    (hT : ∀ i t, (T i).toFun t = tangentVector ((t : ℝ) : Real.Angle) i)
    (hUc : ∀ i, Continuous (U i).toFun)
    (hDval : ∀ i t, (D i).toFun t =
      z.val t i - (edgeVertices K ((t : ℝ) : Real.Angle)).1 i)
    (A : RightContinuousIntervalBV a b)
    (hA : ∀ t, A.toFun t = ∑ i, (D i).toFun t * (T i).toFun t)
    (hAmeas : Measurable A.toFun)
    (hzt : ∀ t : Set.Icc a b, inner ℝ (z.val t) (normalVector ((t : ℝ) : Real.Angle)) =
      supportValue K ((t : ℝ) : Real.Angle))
    (CA : ℝ) (hCA : ∀ t, ‖A.toFun t‖ ≤ CA) (hCA0 : 0 ≤ CA)
    (hAUb : ∀ i t, ‖A.toFun t * (U i).toFun t‖ ≤ CA)
    (hperpframe : ∀ u : Real.Angle,
      normalVector u 0 * tangentVector u 0 + normalVector u 1 * tangentVector u 1 = 0) :
    intervalStieltjesIntegral (Z 0) (fun t ↦ A.toFun t * (U 0).toFun t) S +
      intervalStieltjesIntegral (Z 1) (fun t ↦ A.toFun t * (U 1).toFun t) S =
    -(∫ t in S, (A.toFun t) ^ 2 ∂volume.comap (Subtype.val : Set.Icc a b → ℝ)) := by
  -- the integrated product rule against the rotating normal frame
  choose zu hzu hzum using fun i : Fin 2 ↦
    intervalStieltjes_product a b (Z i) (U i) (Or.inr (hUc i))
  choose wu hwu hwum using fun i : Fin 2 ↦
    intervalStieltjes_product a b (W i) (U i) (Or.inr (hUc i))
  obtain ⟨ZU, hZU, hZUm⟩ := intervalStieltjes_linear_combination a b (zu 0) (zu 1) 1 1
  obtain ⟨WU, hWU, hWUm⟩ := intervalStieltjes_linear_combination a b (wu 0) (wu 1) 1 1
  have hZUWU : ZU = WU := by
    refine RightContinuousIntervalBV.toFun_injective (funext fun t ↦ ?_)
    rw [hZU t, hWU t, hzu 0 t, hzu 1 t, hwu 0 t, hwu 1 t, hZ, hZ, hW, hW, hU, hU]
    have h1 := hzt t
    have h2 : inner ℝ (edgeVertices K ((t : ℝ) : Real.Angle)).1
        (normalVector ((t : ℝ) : Real.Angle)) = supportValue K ((t : ℝ) : Real.Angle) :=
      (edgeVertices_fst_mem K ((t : ℝ) : Real.Angle)).2
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_two] at h1 h2
    linear_combination h1 - h2
  have hAint : ∀ F : RightContinuousIntervalBV a b,
      (intervalStieltjesMeasure F).Integrable A.toFun := by
    intro F
    have _ : IsFiniteMeasure (intervalStieltjesMeasure F).variation :=
      BoundedVariationOn.instIsFiniteMeasureVariationVectorMeasure F.boundedVariation
    exact A.boundedVariation.integrable
  have hsplitsum : ∀ F G H : RightContinuousIntervalBV a b,
      intervalStieltjesMeasure H =
          (1 : ℝ) • intervalStieltjesMeasure F + (1 : ℝ) • intervalStieltjesMeasure G →
      intervalStieltjesIntegral H A.toFun S =
        intervalStieltjesIntegral F A.toFun S + intervalStieltjesIntegral G A.toFun S := by
    intro F G H hH
    unfold intervalStieltjesIntegral
    rw [hH]
    simp only [one_smul]
    rw [VectorMeasure.restrict_add,
      VectorMeasure.integral_add_vectorMeasure (hAint F).integrableOn (hAint G).integrableOn]
  have hH2 : ∀ (i : Fin 2) (F P : RightContinuousIntervalBV a b),
      (∀ t, P.toFun t = F.toFun t * (U i).toFun t) →
      intervalStieltjesIntegral P A.toFun S =
        intervalStieltjesIntegral F (fun t ↦ A.toFun t * (U i).toFun t) S +
          intervalStieltjesIntegral (U i) (fun t ↦ A.toFun t * F.toFun t) S := fun i F P hP ↦
    intervalStieltjesIntegral_product_of_bounded hab.le F (U i) P (hUc i) hP A.toFun
      hAmeas CA hCA S hSmeas
  have hkey := hsplitsum (zu 0) (zu 1) ZU hZUm
  rw [hZUWU, hsplitsum (wu 0) (wu 1) WU hWUm, hH2 0 (Z 0) (zu 0) (hzu 0),
    hH2 1 (Z 1) (zu 1) (hzu 1), hH2 0 (W 0) (wu 0) (hwu 0), hH2 1 (W 1) (wu 1) (hwu 1)] at hkey
  -- the vertex measure pairs to zero against the rotating normal frame
  have hWzero : intervalStieltjesIntegral (W 0) (fun t ↦ A.toFun t * (U 0).toFun t) S +
      intervalStieltjesIntegral (W 1) (fun t ↦ A.toFun t * (U 1).toFun t) S = 0 := by
    have hdot := sum_intervalStieltjesIntegral_positiveVertex_dot K hab hturn W hWm
      (fun i t ↦ A.toFun t * (U i).toFun t) CA hCA0
      (fun i ↦ hAmeas.mul (U i).boundedVariation.measurable) hAUb (fun _ ↦ 0)
      (by
        intro t _
        rw [Fin.sum_univ_two]
        simp only [hU]
        linear_combination (A.toFun t) * hperpframe ((t : ℝ) : Real.Angle))
      S hSmeas hSa
    simpa [Fin.sum_univ_two] using hdot
  -- the Lebesgue density of the rotating frame
  have hfinite : IsFiniteMeasure (volume.comap (Subtype.val : Set.Icc a b → ℝ)) := ⟨by
    rw [comap_subtypeVal_apply measurableSet_Icc]
    simp only [Set.image_univ, Subtype.range_val]
    exact measure_Icc_lt_top⟩
  let _ := hfinite
  have hdens : ∀ (i : Fin 2) (F : RightContinuousIntervalBV a b),
      intervalStieltjesIntegral (U i) (fun t ↦ A.toFun t * F.toFun t) S =
        ∫ t in S, A.toFun t * F.toFun t * tangentVector ((t : ℝ) : Real.Angle) i
          ∂volume.comap (Subtype.val : Set.Icc a b → ℝ) := fun i F ↦
    intervalStieltjesIntegral_eq_integral_mul_of_density_bv hab.le (U i) (hUd i)
      (A.boundedVariation.bilinear_comp F.boundedVariation (ContinuousLinearMap.mul ℝ ℝ)) S hSmeas
  have hintd : ∀ (i : Fin 2) (F : RightContinuousIntervalBV a b),
      Integrable (fun t : Set.Icc a b ↦
        A.toFun t * F.toFun t * tangentVector ((t : ℝ) : Real.Angle) i)
        (volume.comap (Subtype.val : Set.Icc a b → ℝ)) := by
    intro i F
    refine (A.boundedVariation.bilinear_comp F.boundedVariation
      (ContinuousLinearMap.mul ℝ ℝ)).integrable.mul_bdd (c := 1) ?_ ?_
    · have h : Continuous fun u : Real.Angle ↦ tangentVector u i := by
        fin_cases i
        · exact Real.Angle.continuous_sin.neg
        · exact Real.Angle.continuous_cos
      exact (h.comp (Real.Angle.continuous_coe.comp continuous_subtypeVal)).aestronglyMeasurable
    · filter_upwards with t
      fin_cases i
      · simpa [tangentVector, frame] using Real.abs_sin_le_one (t : ℝ)
      · simpa [tangentVector, frame] using Real.abs_cos_le_one (t : ℝ)
  have haddZ : Integrable (fun t : Set.Icc a b ↦
      A.toFun t * (Z 0).toFun t * tangentVector ((t : ℝ) : Real.Angle) 0 +
        A.toFun t * (Z 1).toFun t * tangentVector ((t : ℝ) : Real.Angle) 1)
      (volume.comap (Subtype.val : Set.Icc a b → ℝ)) := (hintd 0 (Z 0)).add (hintd 1 (Z 1))
  have haddW : Integrable (fun t : Set.Icc a b ↦
      A.toFun t * (W 0).toFun t * tangentVector ((t : ℝ) : Real.Angle) 0 +
        A.toFun t * (W 1).toFun t * tangentVector ((t : ℝ) : Real.Angle) 1)
      (volume.comap (Subtype.val : Set.Icc a b → ℝ)) := (hintd 0 (W 0)).add (hintd 1 (W 1))
  have hsquare : (intervalStieltjesIntegral (U 0) (fun t ↦ A.toFun t * (Z 0).toFun t) S +
        intervalStieltjesIntegral (U 1) (fun t ↦ A.toFun t * (Z 1).toFun t) S) -
      (intervalStieltjesIntegral (U 0) (fun t ↦ A.toFun t * (W 0).toFun t) S +
        intervalStieltjesIntegral (U 1) (fun t ↦ A.toFun t * (W 1).toFun t) S) =
      ∫ t in S, (A.toFun t) ^ 2 ∂volume.comap (Subtype.val : Set.Icc a b → ℝ) := by
    rw [hdens 0 (Z 0), hdens 1 (Z 1), hdens 0 (W 0), hdens 1 (W 1),
      ← integral_add (hintd 0 (Z 0)).integrableOn (hintd 1 (Z 1)).integrableOn,
      ← integral_add (hintd 0 (W 0)).integrableOn (hintd 1 (W 1)).integrableOn,
      ← integral_sub haddZ.integrableOn haddW.integrableOn]
    refine setIntegral_congr_fun hSmeas fun t _ ↦ ?_
    have h := hA t
    rw [Fin.sum_univ_two, hDval, hDval, hT, hT] at h
    simp only [hZ, hW]
    linear_combination (-A.toFun t) * h
  linarith only [hkey, hWzero, hsquare]

theorem mamikon_arc_identity (K : ConvexBody Point) {a b : ℝ}
    (hab : a < b) (hba : b < a + Real.pi) (hturn : b ≤ a + 2 * Real.pi)
    (z : ContinuousBVPaths a b) (S : Set (Set.Icc a b))
    (hSmeas : MeasurableSet S) (hSa : ∀ t ∈ S, a < (t : ℝ))
    (W Z : Fin 2 → RightContinuousIntervalBV a b)
    (hWm : ∀ i (E : Set (Set.Icc a b)), MeasurableSet E →
      (∀ t ∈ E, a < (t : ℝ)) →
      intervalStieltjesMeasure (W i) E =
        ∫ u in (fun t : Set.Icc a b ↦ ((t : ℝ) : Real.Angle)) '' E,
          tangentVector u i ∂surfaceAreaMeasure K)
    (hZ : ∀ i t, (Z i).toFun t = z.val t i)
    (hzt : ∀ t : Set.Icc a b, inner ℝ (z.val t) (normalVector ((t : ℝ) : Real.Angle)) =
      supportValue K ((t : ℝ) : Real.Angle))
    (himg : (fun t : Set.Icc a b ↦ ((t : ℝ) : Real.Angle)) '' S =
      (fun t : ℝ ↦ (t : Real.Angle)) '' Set.Ioo a b) :
    intervalStieltjesIntegral (W 1) (Z 0).toFun S -
      intervalStieltjesIntegral (W 0) (Z 1).toFun S = 2 * convexArcArea K a b := by
  obtain ⟨C0, hC0⟩ := (Z 0).exists_norm_bound hab.le
  obtain ⟨C1, hC1⟩ := (Z 1).exists_norm_bound hab.le
  have hCz0 : 0 ≤ max C0 C1 := le_trans (norm_nonneg _) ((hC0 ⟨a, le_rfl, hab.le⟩).trans
    (le_max_left _ _))
  have hdot := sum_intervalStieltjesIntegral_positiveVertex_dot K hab hturn W hWm
    ![fun t ↦ -(Z 1).toFun t, (Z 0).toFun] (max C0 C1) hCz0
    (by
      intro i
      fin_cases i
      · exact ((Z 1).boundedVariation.measurable).neg
      · exact (Z 0).boundedVariation.measurable)
    (by
      intro i t
      fin_cases i
      · simpa using (hC1 t).trans (le_max_right _ _)
      · simpa using (hC0 t).trans (le_max_left _ _))
    (fun u ↦ supportValue K u)
    (by
      intro t _
      have h := planeCrossProduct_tangentVector (z.val t) ((t : ℝ) : Real.Angle)
      rw [hzt t] at h
      simp only [planeCrossProduct] at h
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, hZ]
      linarith only [h])
    S hSmeas hSa
  rw [Fin.sum_univ_two] at hdot
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hdot
  rw [show intervalStieltjesIntegral (W 0) (fun t ↦ -(Z 1).toFun t) S =
      -intervalStieltjesIntegral (W 0) (Z 1).toFun S from
    VectorMeasure.integral_fun_neg _ _ _] at hdot
  rw [himg] at hdot
  have harea := (convexArc_area a b hab hba).2.1 K
  rw [← hdot] at harea
  linarith only [harea]

theorem mamikon_endpoint_identity (K : ConvexBody Point) {a b : ℝ}
    (hab : a < b) (z : ContinuousBVPaths a b)
    (W Z : Fin 2 → RightContinuousIntervalBV a b)
    (hW : ∀ i t, (W i).toFun t = (edgeVertices K ((t : ℝ) : Real.Angle)).1 i)
    (hZ : ∀ i t, (Z i).toFun t = z.val t i)
    (hZc : ∀ i, Continuous (Z i).toFun) :
    let a' : Set.Icc a b := ⟨a, le_rfl, hab.le⟩
    let b' : Set.Icc a b := ⟨b, hab.le, le_rfl⟩
    let S : Set (Set.Icc a b) := Set.Ioo a' b'
    (intervalStieltjesIntegral (W 1) (Z 0).toFun S +
           intervalStieltjesIntegral (Z 0) (W 1).toFun S) -
         (intervalStieltjesIntegral (W 0) (Z 1).toFun S +
           intervalStieltjesIntegral (Z 1) (W 0).toFun S) =
         2 * segmentArea (edgeVertices K ((a : ℝ) : Real.Angle)).1 (z.val a') +
           2 * segmentArea (z.val b') (edgeVertices K ((b : ℝ) : Real.Angle)).2 := by
  let a' : Set.Icc a b := ⟨a, le_rfl, hab.le⟩
  let b' : Set.Icc a b := ⟨b, hab.le, le_rfl⟩
  let S : Set (Set.Icc a b) := Set.Ioo a' b'
  have hS : S = Set.Ioo a' b' := rfl
  have hSmeas : MeasurableSet S := measurableSet_Ioo
  -- the product-rule endpoint identity
  obtain ⟨p1, hp1, hp1m⟩ := intervalStieltjes_product a b (W 1) (Z 0) (Or.inr (hZc 0))
  obtain ⟨p0, hp0, hp0m⟩ := intervalStieltjes_product a b (W 0) (Z 1) (Or.inr (hZc 1))
  have hab' : a' < b' := hab
  have hIoo : ∀ P : RightContinuousIntervalBV a b,
      intervalStieltjesMeasure P S = Function.leftLim P.toFun b' - P.toFun a' := by
    intro P
    rw [hS, intervalStieltjesMeasure, P.boundedVariation.vectorMeasure_Ioo hab',
      (P.right_continuous a').rightLim_eq]
  have hleftLimP : ∀ (i j : Fin 2) (P : RightContinuousIntervalBV a b),
      (∀ t, P.toFun t = (W i).toFun t * (Z j).toFun t) →
      Function.leftLim P.toFun b' =
        (edgeVertices K ((b : ℝ) : Real.Angle)).2 i * z.val b' j := by
    intro i j P hP
    have hne : (nhdsWithin b' (Set.Iio b')).NeBot := nhdsLT_neBot_of_exists_lt ⟨a', hab'⟩
    let _ := hne
    refine tendsto_nhds_unique (P.boundedVariation.tendsto_leftLim b') ?_
    have h1 := (W i).boundedVariation.tendsto_leftLim b'
    rw [leftLim_positiveVertex_coordinate K W hW i b' hab] at h1
    have h2 : Filter.Tendsto (Z j).toFun (nhdsWithin b' (Set.Iio b')) (nhds ((Z j).toFun b')) :=
      (hZc j).continuousAt.continuousWithinAt
    rw [hZ j b'] at h2
    exact (h1.mul h2).congr fun t ↦ (hP t).symm
  have hEndpoint : (intervalStieltjesIntegral (W 1) (Z 0).toFun S +
        intervalStieltjesIntegral (Z 0) (W 1).toFun S) -
      (intervalStieltjesIntegral (W 0) (Z 1).toFun S +
        intervalStieltjesIntegral (Z 1) (W 0).toFun S) =
      2 * segmentArea (edgeVertices K ((a : ℝ) : Real.Angle)).1 (z.val a') +
        2 * segmentArea (z.val b') (edgeVertices K ((b : ℝ) : Real.Angle)).2 := by
    rw [← hp1m S hSmeas, ← hp0m S hSmeas, hIoo p1, hIoo p0,
      hleftLimP 1 0 p1 hp1, hleftLimP 0 1 p0 hp0, hp1 a', hp0 a', hW, hW, hZ, hZ]
    simp only [segmentArea, planeCrossProduct]
    ring
  exact hEndpoint

end

end MovingSofa.MamikonIntegrals
