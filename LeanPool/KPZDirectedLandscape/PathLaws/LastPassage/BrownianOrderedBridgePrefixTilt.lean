/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianOrderedBridgeInteriorDensityAux
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianChamberDoobPathConsistency

/-! # Ordered Brownian bridge prefix density -/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

namespace PathLaws.DL

/-- The surviving bridge prefix is the killed independent Wiener prefix weighted
by its suffix determinant. This is the path-level calculation in
`map_orderedBridgeRestricted_interior`. -/
theorem map_orderedBridgeRestricted_prefix_density {n : ℕ} (T s : ℝ≥0)
    (hT : (0 : ℝ) < T) (hsT : s < T) (x y : Fin n → ℝ)
    (hy : StrictMono y) :
    (orderedBridgeRestricted T hT x y).map (fun X i => prefixPath hsT.le (X i)) =
      ((Measure.pi fun i => (standardWienerPathLaw : Measure NonnegativePath).map
        (brownianSegment s (x i))).restrict
          {p | ∀ u, StrictMono (fun i => p i u)}).withDensity (fun p =>
        ENNReal.ofReal (Matrix.det (fun i j => gaussianPDFReal
          (p i ⟨s, s.coe_nonneg, le_rfl⟩) (T - s) (y j))) /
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
  -- Restrict the prefix density to survival and multiply by suffix survival.
  have hprefix := map_orderedBridgeRestricted_prefix T s hT hsT x y
  rw [← Measure.pi_map_pi (fun _ =>
    (BrownianBridgeGibbs.measurable_prefixPath hsT.le).aemeasurable),
    map_prefix_brownianBridge_product_eq_withDensity T s hT hsT x y,
    restrict_withDensity hA] at hprefix
  change _ = (W.restrict A).withDensity (fun p => g (e p))
  rw [hprefix, ← withDensity_mul _ hf
    ((productSuffixKernel hsT y).measurable_coe measurableSet_ordered_paths)]
  apply withDensity_congr_ae
  filter_upwards [ae_restrict_mem (μ := W) hA] with p hp
  -- At the cut the surviving prefix is ordered, and the Gaussian factors cancel.
  change f p * productSuffixKernel hsT y p
    {q | ∀ u, StrictMono (fun i => q i u)} = g (e p)
  rw [productSuffixKernel_ordered hsT y hy p (hp ⟨s, s.coe_nonneg, le_rfl⟩)]
  have hT0 : T ≠ 0 := by exact_mod_cast hT.ne'
  have hq0 : T - s ≠ 0 := (tsub_pos_iff_lt.mpr hsT).ne'
  have hpos : 0 < ∏ i, gaussianPDFReal (e p i) (T - s) (y i) :=
    Finset.prod_pos fun i _ => gaussianPDFReal_pos _ _ _ hq0
  dsimp [f, g]
  simp_rw [ENNReal.ofReal_div_of_pos (gaussianPDFReal_pos _ _ _ hT0)]
  rw [ENNReal.prod_div_distrib_of_ne_top (fun _ _ => ENNReal.ofReal_ne_top),
    ← ENNReal.ofReal_prod_of_nonneg (fun i _ => gaussianPDFReal_nonneg _ _ _),
    ← ENNReal.ofReal_prod_of_nonneg (fun i _ => gaussianPDFReal_nonneg _ _ _)]
  rw [mul_comm, ENNReal.div_mul_div_cancel (ENNReal.ofReal_pos.mpr hpos).ne'
    ENNReal.ofReal_ne_top]

/-- The physical prefix of the normalized ordered bridge is the compact Doob
path law weighted by the suffix determinant and the Vandermonde ratio.
Sources: `map_orderedBridgeRestricted_prefix_density`,
`brownian_chamber_bridge_ratio`, and `brownianChamberDoobPathLaw`. -/
theorem orderedBrownianBridgeKernel_prefix_doob_density {n : ℕ} (T s : ℝ≥0)
    (hT : (0 : ℝ) < T) (hsT : s < T) (x : BrownianChamber n)
    (y : {y : Fin n → ℝ // StrictMono y}) :
    (orderedBrownianBridgeKernel T hT x.val y).map
      (fun X i => prefixPath hsT.le (X i)) =
    (brownianChamberDoobPathLaw s x).withDensity (fun p => ENNReal.ofReal
      ((Matrix.det (fun i j => gaussianPDFReal
        (p i ⟨s, s.coe_nonneg, le_rfl⟩) (T - s) (y.val j)) /
        Matrix.det (fun i j => gaussianPDFReal (x.val i) T (y.val j))) *
        ((Matrix.vandermonde x.val).det /
          (Matrix.vandermonde (brownianChamberEndpoint s p)).det))) := by
  classical
  let μ := (brownianChamberPathsKernel n s x.val).restrict (brownianChamberSurvival s)
  let e := brownianChamberEndpoint (n := n) s
  let b := fun p => Matrix.det (fun i j => gaussianPDFReal (e p i) (T - s) (y.val j))
  let d := Matrix.det (fun i j => gaussianPDFReal (x.val i) T (y.val j))
  let G := ENNReal.ofReal (∏ i, gaussianPDFReal (x.val i) T (y.val i))
  let g := fun p => (Matrix.vandermonde (e p)).det / (Matrix.vandermonde x.val).det
  let f := fun p => b p / d
  have hd : 0 < d := brownian_chamber_det_pos T hT x.val y.val x.property y.property
  have hG : G ≠ 0 := (ENNReal.ofReal_pos.mpr (Finset.prod_pos fun i _ =>
    gaussianPDFReal_pos _ _ _ (by exact_mod_cast hT.ne'))).ne'
  have he : Measurable e := .of_eval fun i =>
    (ContinuousMap.measurable_eval _).comp (measurable_pi_apply i)
  have hb : Measurable b := by
    have hc : Continuous (fun z : Fin n → ℝ =>
        Matrix.det (fun i j => gaussianPDFReal (z i) (T - s) (y.val j))) := by
      unfold gaussianPDFReal
      fun_prop
    exact hc.measurable.comp he
  have hg : Measurable g := by
    apply Measurable.div_const
    have hv : Continuous (fun z : Fin n → ℝ => (Matrix.vandermonde z).det) := by
      apply Continuous.matrix_det
      apply continuous_pi; intro i
      apply continuous_pi; intro j
      change Continuous (fun z : Fin n → ℝ => z i ^ (j : ℕ))
      fun_prop
    exact hv.measurable.comp he
  have hf : Measurable f := hb.div_const _
  have hmass : orderedBridgeRestricted T hT x.val y.val univ = ENNReal.ofReal d / G := by
    rw [orderedBridgeRestricted, Measure.restrict_apply_univ]
    exact brownian_chamber_bridge_ratio T hT x.val y.val x.property y.property
  have hp : Measurable (fun X : Fin n → C(Icc (0 : ℝ) (T : ℝ), ℝ) =>
      fun i => prefixPath hsT.le (X i)) := .of_eval fun i =>
    (BrownianBridgeGibbs.measurable_prefixPath hsT.le).comp (measurable_pi_apply i)
  -- Normalize the killed prefix using the whole bridge survival probability.
  change (((orderedBridgeRestricted T hT x.val y.val univ)⁻¹ •
    orderedBridgeRestricted T hT x.val y.val).map _) = _
  rw [Measure.map_smul (hf := hp.aemeasurable),
    map_orderedBridgeRestricted_prefix_density T s hT hsT x.val y.val y.property,
    hmass, ENNReal.inv_div (Or.inl ENNReal.ofReal_ne_top) (Or.inl hG)]
  rw [brownianChamberDoobPathLaw]
  have hpaths : (Measure.pi fun i => (standardWienerPathLaw : Measure NonnegativePath).map
      (brownianSegment s (x.val i))) = brownianChamberPathsKernel n s x.val := by
    rw [brownianChamberPathsKernel_apply]
    congr 1
  rw [hpaths]
  have hfg (p : Fin n → C(Icc (0 : ℝ) (s : ℝ), ℝ)) :
      f p / g p = (b p / d) * ((Matrix.vandermonde x.val).det /
        (Matrix.vandermonde (e p)).det) := by
    dsimp [f, g]
    simp only [div_eq_mul_inv, mul_inv_rev, inv_inv]
  change (G / ENNReal.ofReal d) • (μ.withDensity (fun p => ENNReal.ofReal (b p) / G)) =
    (μ.withDensity (fun p => ENNReal.ofReal (g p))).withDensity
      (fun p => ENNReal.ofReal ((b p / d) * ((Matrix.vandermonde x.val).det /
        (Matrix.vandermonde (e p)).det)))
  simp_rw [← hfg]
  rw [← withDensity_smul _ (hb.ennreal_ofReal.div_const G),
    ← withDensity_mul μ hg.ennreal_ofReal (show Measurable (fun p => ENNReal.ofReal (f p / g p))
      from (hf.div hg).ennreal_ofReal)]
  apply withDensity_congr_ae
  filter_upwards [ae_restrict_mem (μ := brownianChamberPathsKernel n s x.val) (show MeasurableSet
    (brownianChamberSurvival (n := n) s) from measurableSet_ordered_paths)] with p hp0
  have hp' : StrictMono (e p) := hp0 ⟨s, s.coe_nonneg, le_rfl⟩
  -- Strict survival makes the terminal Vandermonde positive, so the tilt cancels.
  have hgpos : 0 < g p := div_pos (vandermonde_det_pos_of_strictMono _ hp')
    (vandermonde_det_pos_of_strictMono _ x.property)
  have heq : g p * (f p / g p) = f p := mul_div_cancel₀ _ (ne_of_gt hgpos)
  change (G / ENNReal.ofReal d) * (ENNReal.ofReal (b p) / G) =
    ENNReal.ofReal (g p) * ENNReal.ofReal (f p / g p)
  rw [← ENNReal.ofReal_mul hgpos.le, heq]
  change (G / ENNReal.ofReal d) * (ENNReal.ofReal (b p) / G) = ENNReal.ofReal (b p / d)
  rw [mul_comm, ENNReal.div_mul_div_cancel hG ENNReal.ofReal_ne_top,
    ENNReal.ofReal_div_of_pos hd]

end PathLaws.DL
