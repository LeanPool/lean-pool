/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianOrderedBridgeInteriorDensityAux

/-! # Ordered Brownian bridge interior density -/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal
open PathLaws PathLaws.DL

namespace PathLaws.DL

/-- The actual ordered bridge interior law has the normalized determinant density
and exact mass one, by `map_orderedBridgeRestricted_interior` and
`brownian_chamber_bridge_ratio`. -/
theorem orderedBrownianBridgeKernel_interior_density {n : ℕ} (T s : ℝ≥0)
    (hT : (0 : ℝ) < T) (hs : (0 : ℝ) < s) (hsT : s < T)
    (x : Fin n → ℝ) (hx : StrictMono x) (y : {y : Fin n → ℝ // StrictMono y}) :
    let μ := (orderedBrownianBridgeKernel T hT x y).map
      (fun X => fun i => X i ⟨s, s.coe_nonneg, hsT.le⟩)
    let D := (volume.withDensity (fun z : Fin n → ℝ => ENNReal.ofReal
      (Matrix.det (fun i j => gaussianPDFReal (x i) s (z j)) *
        Matrix.det (fun i j => gaussianPDFReal (z i) (T - s) (y.val j)) /
        Matrix.det (fun i j => gaussianPDFReal (x i) T (y.val j))))).restrict
          {z | StrictMono z}
    μ = D ∧ D univ = 1 := by
  classical
  intro μ D
  let a := fun z : Fin n → ℝ => ENNReal.ofReal
    (Matrix.det (fun i j => gaussianPDFReal (x i) s (z j)))
  let b := fun z : Fin n → ℝ => ENNReal.ofReal
    (Matrix.det (fun i j => gaussianPDFReal (z i) (T - s) (y.val j)))
  let d := ENNReal.ofReal (Matrix.det (fun i j => gaussianPDFReal (x i) T (y.val j)))
  let G := ENNReal.ofReal (∏ i, gaussianPDFReal (x i) T (y.val i))
  have hd : 0 < Matrix.det (fun i j => gaussianPDFReal (x i) T (y.val j)) :=
    brownian_chamber_det_pos T hT x y.val hx y.property
  have hG : G ≠ 0 := (ENNReal.ofReal_pos.mpr (Finset.prod_pos fun i _ =>
    gaussianPDFReal_pos _ _ _ (by exact_mod_cast hT.ne'))).ne'
  have ha : Measurable a := ENNReal.measurable_ofReal.comp
    (continuous_brownian_chamber_det s x).measurable
  have hb : Measurable b := by
    apply Measurable.ennreal_ofReal
    have hc : Continuous (fun z : Fin n → ℝ =>
        Matrix.det (fun i j => gaussianPDFReal (z i) (T - s) (y.val j))) := by
      unfold gaussianPDFReal
      fun_prop
    exact hc.measurable
  have hC : MeasurableSet {z : Fin n → ℝ | StrictMono z} := by
    change MeasurableSet {z : Fin n → ℝ | ∀ i j, i < j → z i < z j}
    simp_rw [Set.ofPred_forall]
    exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun j =>
      MeasurableSet.iInter fun _ => measurableSet_lt (measurable_pi_apply i) (measurable_pi_apply j)
  -- The accepted whole survival ratio gives the exact normalization constant.
  have hmass : orderedBridgeRestricted T hT x y.val univ = d / G := by
    rw [orderedBridgeRestricted, Measure.restrict_apply_univ]
    exact brownian_chamber_bridge_ratio T hT x y.val hx y.property
  have hev : Measurable (fun X : Fin n → C(Icc (0 : ℝ) (T : ℝ), ℝ) =>
      fun i => X i ⟨s, s.coe_nonneg, hsT.le⟩) := .of_eval fun i =>
    (ContinuousMap.measurable_eval _).comp (measurable_pi_apply i)
  have hm : μ = D := by
    change (((orderedBridgeRestricted T hT x y.val univ)⁻¹ •
      orderedBridgeRestricted T hT x y.val).map
        (fun X => fun i => X i ⟨s, s.coe_nonneg, hsT.le⟩)) = D
    rw [Measure.map_smul (hf := hev.aemeasurable), map_orderedBridgeRestricted_interior T s hT hs
      hsT x y.val hx y.property,
      hmass, ENNReal.inv_div (Or.inl ENNReal.ofReal_ne_top) (Or.inl hG)]
    -- Push normalization into the density and combine the endpoint weights.
    change (G / d) • (((volume.withDensity a).restrict {z | StrictMono z}).withDensity
      (fun z => b z / G)) = D
    rw [← withDensity_smul _ (hb.div_const G), restrict_withDensity' {z | StrictMono z},
      ← withDensity_mul _ ha ((hb.div_const G).const_smul (G / d))]
    dsimp only [D]
    rw [restrict_withDensity' {z | StrictMono z}]
    apply withDensity_congr_ae
    filter_upwards [ae_restrict_mem (μ := volume) hC] with z hz
    -- Cancel the whole Gaussian product and convert the positive real quotient.
    change a z * ((G / d) * (b z / G)) = _
    rw [mul_comm (G / d), ENNReal.div_mul_div_cancel hG ENNReal.ofReal_ne_top,
      ENNReal.ofReal_div_of_pos hd,
      ENNReal.ofReal_mul (brownian_chamber_det_pos s hs x z hx hz).le]
    simp only [a, b, d, div_eq_mul_inv, mul_assoc]
  -- Equality with the actual probability marginal gives density mass one.
  refine ⟨hm, ?_⟩
  rw [← hm]
  exact (orderedBrownianBridgeKernel_interior_mass_support T hT x hx y
    ⟨s, s.coe_nonneg, hsT.le⟩).1


/-- The actual ordered bridge interior law has the ambient chamber indicator density,
by `orderedBrownianBridgeKernel_interior_density`. -/
theorem orderedBrownianBridgeKernel_interior_density_indicator {n : ℕ} (T s : ℝ≥0) (hT : (0 : ℝ) <
  T) (hs : (0 : ℝ) < s)
    (hsT : s < T) (x y : Fin n → ℝ) (hx : StrictMono x) (hy : StrictMono y) :
    (orderedBrownianBridgeKernel T hT x ⟨y, hy⟩).map
      (fun X => fun i => X i ⟨s, s.coe_nonneg, hsT.le⟩) =
      volume.withDensity (Set.indicator {z : Fin n → ℝ | StrictMono z}
        (fun z => ENNReal.ofReal
          (Matrix.det (fun i j => gaussianPDFReal (x i) s (z j)) *
            Matrix.det (fun i j => gaussianPDFReal (z i) (T - s) (y j)) /
            Matrix.det (fun i j => gaussianPDFReal (x i) T (y j))))) := by
  have hC : MeasurableSet {z : Fin n → ℝ | StrictMono z} := by
    change MeasurableSet {z : Fin n → ℝ | ∀ i j, i < j → z i < z j}
    simp_rw [Set.ofPred_forall]
    exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun j =>
      MeasurableSet.iInter fun _ => measurableSet_lt (measurable_pi_apply i) (measurable_pi_apply j)
  -- Rewrite the chamber restriction as its ambient indicator density.
  rw [withDensity_indicator hC, ← restrict_withDensity hC]
  exact (orderedBrownianBridgeKernel_interior_density T s hT hs hsT x hx ⟨y, hy⟩).1

end PathLaws.DL
