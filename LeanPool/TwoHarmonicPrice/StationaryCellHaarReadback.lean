/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.TwoHarmonicPrice.GlobalPhysicalExpCell
public import LeanPool.TwoHarmonicPrice.NativeStationaryTimeChangedUpperCell
public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import Mathlib.Topology.Homeomorph.Lemmas

/-! # Exact pushforward of the cell's density-tilted initial path measure -/
@[expose] public section

noncomputable section

open Function MeasureTheory Measure Set TopologicalSpace
open scoped ENNReal NNReal BoundedContinuousFunction MeasureTheory

namespace C201.AppendixB.StationaryExp

/-- Gives the additive circle of period 2π for the visible angle. -/
abbrev VisibleCircle :=
  AddCircle (2 * Real.pi)

instance positiveVisiblePeriod : Fact (0 < 2 * Real.pi) :=
  ⟨mul_pos (by norm_num) Real.pi_pos⟩

/-- Normalized additive Haar probability of the actual circle. -/
def circleHaar (T : ℝ) [Fact (0 < T)] : Measure (AddCircle T) :=
  addHaarMeasure ⊤

instance circleHaar_probability (T : ℝ) [Fact (0 < T)] :
    IsProbabilityMeasure (circleHaar T) :=
  ⟨by
    rw [circleHaar, ← PositiveCompacts.coe_top]
    exact addHaarMeasure_self⟩

instance circleHaar_isAddHaarMeasure (T : ℝ) [Fact (0 < T)] :
    IsAddHaarMeasure (circleHaar T) := by
  unfold circleHaar
  infer_instance

/-- Actual visible and hidden coordinates of the native dependent product. -/
def torusPair (L : ℝ) : UpperCellTorus L ≃ᵐ VisibleCircle × AddCircle L
    where
  toEquiv := (Homeomorph.piFinTwo (fun i => AddCircle (upperCellPeriod L i))).toEquiv
  measurable_toFun :=
    (Homeomorph.piFinTwo (fun i => AddCircle (upperCellPeriod L i))).continuous.measurable
  measurable_invFun :=
    (Homeomorph.piFinTwo
        (fun i => AddCircle (upperCellPeriod L i))).symm.continuous.measurable

/-- Identifies the cell torus additively with its two coordinate circles. -/
def torusPairAdd (L : ℝ) : UpperCellTorus L ≃+ VisibleCircle × AddCircle L
    where
  toEquiv := (torusPair L).toEquiv
  map_add' _ _ := rfl

@[simp]
theorem torusPair_visible (L : ℝ) (x : UpperCellTorus L) : (torusPair L x).1 = x 0 :=
  rfl

@[simp]
theorem torusPair_hidden (L : ℝ) (x : UpperCellTorus L) : (torusPair L x).2 = x 1 :=
  rfl

/-- The native torus Haar is exactly the product of the two circle Haar probabilities. -/
theorem torusHaar_push (L : ℝ) [Fact (0 < L)] :
    (upperCellHaar L).map (torusPair L) = (circleHaar (2 * Real.pi)).prod (circleHaar L) := by
  let μ := (upperCellHaar L).map (torusPair L)
  let ν := (circleHaar (2 * Real.pi)).prod (circleHaar L)
  let _ : IsAddLeftInvariant μ :=
    isAddLeftInvariant_map (torusPairAdd L).toAddMonoidHom.toAddHom (torusPair L).measurable
      (torusPair L).surjective
  let _ : IsProbabilityMeasure μ := inferInstance
  let _ : IsAddHaarMeasure ν := inferInstance
  have eq := isAddLeftInvariant_eq_smul μ ν
  have mass := congrArg (fun m : Measure (VisibleCircle × AddCircle L) => m univ) eq
  simp only [measure_univ, smul_apply] at mass
  change (1 : ℝ≥0∞) = (μ.addHaarScalarFactor ν : ℝ≥0∞) * 1 at mass
  rw [mul_one] at mass
  have hn : μ.addHaarScalarFactor ν = 1 := by exact_mod_cast mass.symm
  change μ = ν
  rw [eq, hn, one_smul]

private theorem map_density_pullback {X Z : Type*} [MeasurableSpace X] [MeasurableSpace Z]
    {μ : Measure X} {f : X → Z} (fm : Measurable f) {g : Z → ℝ≥0∞} (gm : Measurable g) :
    (μ.withDensity (g ∘ f)).map f = (μ.map f).withDensity g := by
  ext s hs
  rw [map_apply fm hs, withDensity_apply _ (fm hs), withDensity_apply _ hs,
    setLIntegral_map hs gm fm]
  rfl

/-- Quotienting the literal initial weighted real interval gives the same
density relative to normalized hidden-circle Haar. -/
theorem initialLaw_quotient (L : ℝ) [hL : Fact (0 < L)] (d : AddCircle L →ᵇ ℝ)
    (_d0 : ∀ y, 0 ≤ d y) :
    (PhysicalExp.initialLaw L (fun y => d (y : AddCircle L))).map ((↑) : ℝ → AddCircle L) =
      (circleHaar L).withDensity (fun y => ENNReal.ofReal (d y)) := by
  let π : ℝ → AddCircle L := (↑)
  let μ := volume.restrict (Ioc 0 L)
  let w : AddCircle L → ℝ≥0∞ := fun x => ENNReal.ofReal (d x / L)
  have mapμ : μ.map π = (volume : Measure (AddCircle L)) := by
    simpa only [μ, π, zero_add] using (AddCircle.measurePreserving_mk L 0).map_eq
  have wm : Measurable w := (d.continuous.measurable.div_const L).ennreal_ofReal
  change (μ.withDensity (w ∘ π)).map π = _
  rw [map_density_pullback AddCircle.measurable_mk' wm, mapμ]
  change ((ENNReal.ofReal L) • circleHaar L).withDensity w = _
  rw [withDensity_smul_measure, ← withDensity_smul' _ _ ENNReal.ofReal_ne_top]
  congr 1
  funext y
  change ENNReal.ofReal L * ENNReal.ofReal (d y / L) = ENNReal.ofReal (d y)
  rw [← ENNReal.ofReal_mul hL.out.le]
  congr 1
  field_simp [hL.out.ne']

/-- Pack a visible start and a real representative of the hidden start. -/
def packStart (L : ℝ) (p : VisibleCircle × ℝ) : UpperCellTorus L :=
  (torusPair L).symm (p.1, (p.2 : AddCircle L))

theorem measurable_packStart (L : ℝ) : Measurable (packStart L) :=
  (torusPair L).symm.measurable.comp (measurable_id.prodMap AddCircle.measurable_mk')

@[simp]
theorem packStart_hidden (L : ℝ) (a : VisibleCircle) (y : ℝ) :
    packStart L (a, y) 1 = (y : AddCircle L) :=
  congrArg Prod.snd ((torusPair L).apply_symm_apply (a, (y : AddCircle L)))

theorem tiltedStart_push (L : ℝ) [hL : Fact (0 < L)] (d : AddCircle L →ᵇ ℝ)
    (d0 : ∀ x, 0 ≤ d x) (hd : (∫ y in 0..L, d (y : AddCircle L)) = L) :
    ((circleHaar (2 * Real.pi)).prod
            (PhysicalExp.initialLaw L (fun y => d (y : AddCircle L)))).map
        (packStart L) =
      (upperCellHaar L).withDensity (fun x => ENNReal.ofReal (d (x 1))) := by
  let η := (upperCellHaar L).withDensity (fun x => ENNReal.ofReal (d (x 1)))
  let : IsProbabilityMeasure (PhysicalExp.initialLaw L (fun y => d (y : AddCircle L))) :=
    PhysicalExp.initialLaw_probability hL.out (d.continuous.comp (AddCircle.continuous_mk' L))
      (fun y => d0 (y : AddCircle L)) hd
  have ηmap :
    η.map (torusPair L) =
      (circleHaar (2 * Real.pi)).prod
        ((circleHaar L).withDensity (fun y => ENNReal.ofReal (d y))) := by
    change
      ((upperCellHaar L).withDensity
              ((fun p : VisibleCircle × AddCircle L => ENNReal.ofReal (d p.2)) ∘
                torusPair L)).map
          (torusPair L) =
        _
    rw [map_density_pullback (g := fun p : VisibleCircle × AddCircle L =>
        ENNReal.ofReal (d p.2)) (torusPair L).measurable
        (d.continuous.measurable.comp measurable_snd).ennreal_ofReal,
      torusHaar_push, prod_withDensity_right d.continuous.measurable.ennreal_ofReal]
  apply (torusPair L).map_measurableEquiv_injective
  rw [map_map (torusPair L).measurable (measurable_packStart L), ηmap]
  have e : torusPair L ∘ packStart L = Prod.map id ((↑) : ℝ → AddCircle L) :=
    funext fun p => (torusPair L).apply_symm_apply (p.1, (p.2 : AddCircle L))
  rw [e, ← map_prod_map _ _ measurable_id AddCircle.measurable_mk', map_id,
    initialLaw_quotient L d d0]

/-- Pack the complete original driving paths into the native old-time cell state. -/
def packBase (L b m eps : ℝ) :
    (VisibleCircle × ℝ) × ScalarBrownianPath × ScalarBrownianPath → UpperCellTrajectory L :=
  Prod.map (packStart L) (upperCellDriftedPath b m eps)

attribute [-instance] torusLiftedTrajectoryMeasurableSpace in
/-- The tilt of the full source law only changes the hidden initial density.
The Brownian path pair and visible initial Haar remain independent. -/
theorem clockSource_push_exact (L b m eps : ℝ) [hL : Fact (0 < L)] (d : AddCircle L →ᵇ ℝ)
    (d0 : ∀ y, 0 ≤ d y) (hd : (∫ y in 0..L, d (y : AddCircle L)) = L) :
    @Measure.map _ (UpperCellTrajectory L) _ Prod.instMeasurableSpace (packBase L b m eps)
        (((circleHaar (2 * Real.pi)).prod
              (PhysicalExp.initialLaw L (fun y => d (y : AddCircle L)))).prod
          (nativeScalarBrownianPathLaw.prod nativeScalarBrownianPathLaw)) =
      upperCellClockSourceLaw L d b m eps := by
  let ρ : ℝ → ℝ := fun y => d (y : AddCircle L)
  let W := nativeScalarBrownianPathLaw
  let ν := (W.prod W).map (upperCellDriftedPath b m eps)
  let η := (upperCellHaar L).withDensity (fun x => ENNReal.ofReal (d (x 1)))
  let w : UpperCellTrajectory L → ℝ≥0∞ := fun p => ENNReal.ofReal (upperCellPathDensity L d p)
  let : IsProbabilityMeasure (PhysicalExp.initialLaw L ρ) :=
    PhysicalExp.initialLaw_probability hL.out (d.continuous.comp (AddCircle.continuous_mk' L))
      (fun y => d0 (y : AddCircle L)) hd
  have hη : η univ = 1 := by
    change ((upperCellHaar L).withDensity (fun x => ENNReal.ofReal (d (x 1)))) univ = 1
    rw [← tiltedStart_push L d d0 hd]
    exact measure_univ
  have eq : η.prod ν = (nativeUpperCellStationaryLaw L b m eps).withDensity w := by
    exact
      prod_withDensity_left
        ((d.continuous.comp (continuous_apply (1 : Fin 2))).measurable.ennreal_ofReal)
  have mass : ((nativeUpperCellStationaryLaw L b m eps).withDensity w) univ = 1 := by
    rw [← eq, ← univ_prod_univ, prod_prod, hη, measure_univ, mul_one]
  change
    (((circleHaar (2 * Real.pi)).prod (PhysicalExp.initialLaw L ρ)).prod (W.prod W)).map
        (Prod.map (packStart L) (upperCellDriftedPath b m eps)) =
      _
  rw [← map_prod_map _ _ (measurable_packStart L) (measurable_upperCellDriftedPath b m eps),
    tiltedStart_push L d d0 hd,
    show
      upperCellClockSourceLaw L d b m eps =
        (((nativeUpperCellStationaryLaw L b m eps).withDensity w) univ)⁻¹ •
          ((nativeUpperCellStationaryLaw L b m eps).withDensity w)
      from rfl,
    mass, inv_one, one_smul]
  exact eq

end C201.AppendixB.StationaryExp
