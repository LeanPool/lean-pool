/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.TwoHarmonicPrice.NativeSelectorAttainment
public import LeanPool.TwoHarmonicPrice.StationaryCellAllAtoms

/-! One visible circle and a unit hidden circle suffice for every cell period. -/
@[expose] public section

noncomputable section

open MeasureTheory Measure ProbabilityTheory Set Filter Metric
open scoped NNReal ENNReal BoundedContinuousFunction Topology

namespace C201.AppendixB.Selector.Common
open StationaryExp SpeedChange.OneSided

/-- The common torus formed from the visible circle and the unit selector circle. -/
abbrev Horizontal :=
  VisibleCircle × SelectorCircle
/-- The product of normalized Haar measures on the visible and selector circles. -/
def haar : Measure Horizontal :=
  (circleHaar (2 * Real.pi)).prod selectorHaar
instance haar_prob : IsProbabilityMeasure haar := by unfold haar; infer_instance
instance haar_add : haar.IsAddHaarMeasure := by unfold haar; infer_instance

/-- Reduces the two real cell coordinates modulo their respective circle periods. -/
def quotient : CellVector →+ Horizontal
    where
  toFun x := ((x 0 : VisibleCircle), (x 1 : SelectorCircle))
  map_zero' := by simp
  map_add' x y := by simp

theorem continuous_quotient : Continuous quotient :=
  ((AddCircle.continuous_mk' _).comp (continuous_apply (0 : Fin 2))).prodMk
    ((AddCircle.continuous_mk' _).comp (continuous_apply (1 : Fin 2)))

variable (L : ℝ) [hL : Fact (0 < L)]

/-- Rescales the unit selector circle to the circle of period `L`. -/
def scale : SelectorCircle ≃+ AddCircle L :=
  AddCircle.equivAddCircle 1 L one_ne_zero hL.out.ne'

theorem scale_continuous : Continuous (scale L) :=
  AddCircle.continuous_equivAddCircle _ _ _ _

theorem scale_preserves : MeasurePreserving (scale L) selectorHaar (circleHaar L) := by
  let μ := selectorHaar.map (scale L)
  let ν := circleHaar L
  let _ : IsAddLeftInvariant μ :=
    isAddLeftInvariant_map (scale L).toAddMonoidHom.toAddHom (scale_continuous L).measurable
      (scale L).surjective
  let _ : IsProbabilityMeasure μ :=
    ⟨by
      rw [show μ = selectorHaar.map (scale L) from rfl,
        map_apply (scale_continuous L).measurable MeasurableSet.univ, preimage_univ,
        measure_univ]⟩
  have eq := isAddLeftInvariant_eq_smul μ ν
  have mass := congrArg (fun m : Measure (AddCircle L) => m univ) eq
  simp only [measure_univ, smul_apply] at mass
  change (1 : ℝ≥0∞) = (μ.addHaarScalarFactor ν : ℝ≥0∞) * 1 at mass
  rw [mul_one] at mass
  have hn : μ.addHaarScalarFactor ν = 1 := by exact_mod_cast mass.symm
  exact ⟨(scale_continuous L).measurable, eq.trans (by rw [hn, one_smul])⟩

/-- Maps a common torus point to its cell torus start by scaling the selector. -/
def start (y : Horizontal) : UpperCellTorus L :=
  (torusPair L).symm (y.1, scale L y.2)

theorem start_preserves : MeasurePreserving (start L) haar (upperCellHaar L) := by
  have h :
    MeasurePreserving (torusPair L) (upperCellHaar L)
      ((circleHaar (2 * Real.pi)).prod (circleHaar L)) :=
    ⟨(torusPair L).measurable, torusHaar_push L⟩
  exact h.symm.comp ((MeasurePreserving.id _).prod (scale_preserves L))

/-- Pulls the cell density back along the scaled selector coordinate. -/
def density (d : AddCircle L →ᵇ ℝ) : Horizontal →ᵇ ℝ :=
  d.compContinuous ⟨fun y => scale L y.2, (scale_continuous L).comp continuous_snd⟩

theorem start_hidden (y : Horizontal) : start L y 1 = scale L y.2 :=
  congrArg Prod.snd ((torusPair L).apply_symm_apply (y.1, scale L y.2))

theorem density_mass (d : AddCircle L →ᵇ ℝ) (hd : (∫ x in 0..L, d (x : AddCircle L)) = L) :
    (∫ y, density L d y ∂haar) = 1 := by
  have e : (∫ x, d x ∂circleHaar L) = 1 := by
    have h := AddCircle.intervalIntegral_preimage L 0 d
    rw [zero_add, hd] at h
    change L = (∫ x, d x ∂(ENNReal.ofReal L) • circleHaar L) at h
    rw [integral_smul_measure, ENNReal.toReal_ofReal hL.out.le, smul_eq_mul] at h
    exact mul_left_cancel₀ hL.out.ne' (h.symm.trans (mul_one L).symm)
  change (∫ y, d (scale L y.2) ∂(circleHaar (2 * Real.pi)).prod selectorHaar) = 1
  rw [integral_fun_snd (fun s => d (scale L s)), probReal_univ, one_smul]
  refine Eq.trans ?_ e
  rw [← (scale_preserves L).map_eq]
  exact (integral_map (scale_preserves L).aemeasurable d.continuous.aestronglyMeasurable).symm

variable {ι : Type*} [Fintype ι]
/-- Extracts the two scalar Brownian paths assigned to one noise block. -/
def pair (i : ι) (b : BlockNoise ι (Fin 2)) :=
  (b (i, 0), b (i, 1))

theorem pair_preserves (i : ι) :
    MeasurePreserving (pair i) blockNoiseLaw
      (nativeScalarBrownianPathLaw.prod nativeScalarBrownianPathLaw) := by
  let W := fun _ : ι × Fin 2 => nativeScalarBrownianPathLaw
  have h (j : Fin 2) := measurePreserving_eval W (i, j)
  have hi :
    iIndepFun (fun (ij : ι × Fin 2) (b : BlockNoise ι (Fin 2)) => b ij) (Measure.pi W) :=
    iIndepFun_pi (X := fun _ => id) (fun _ => aemeasurable_id)
  have hj := hi.indepFun (i := (i, 0)) (j := (i, 1)) (by simp)
  exact
    ⟨(h 0).measurable.prodMk (h 1).measurable,
      ((indepFun_iff_hasLaw_prodMk_prod (h 0).hasLaw (h 1).hasLaw).mp hj).map_eq⟩

/-- Builds the cell trajectory from its torus start and the selected drifted noise. -/
def project (i : ι) (b m e : ℝ) (x : Horizontal × BlockNoise ι (Fin 2)) :
    UpperCellTrajectory L :=
  (start L x.1, upperCellDriftedPath b m e (pair i x.2))

attribute [-instance] torusLiftedTrajectoryMeasurableSpace in
theorem project_preserves (i : ι) (b m e : ℝ) :
    MeasurePreserving (project L i b m e) (haar.prod blockNoiseLaw)
      (nativeUpperCellStationaryLaw L b m e) := by
  have mp :
    MeasurePreserving (upperCellDriftedPath b m e)
      (nativeScalarBrownianPathLaw.prod nativeScalarBrownianPathLaw)
      ((nativeScalarBrownianPathLaw.prod nativeScalarBrownianPathLaw).map
        (upperCellDriftedPath b m e)) :=
    ⟨measurable_upperCellDriftedPath _ _ _, rfl⟩
  exact (start_preserves L).prod (mp.comp (pair_preserves i))

end C201.AppendixB.Selector.Common
