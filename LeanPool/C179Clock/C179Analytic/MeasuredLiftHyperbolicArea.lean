/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C179Clock.C179Analytic.NativeUpperHalfClock
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import Mathlib.MeasureTheory.Measure.WithDensity

/-! # Measured Lift Hyperbolic Area

Support for the physical clock synchronization theorem. -/

public section
noncomputable section
namespace C179Analytic.MeasuredLiftHyperbolicArea
open Set Filter Topology MeasureTheory MeasureTheory.Measure Matrix RecurrenceCountableAtlas
  NativeUpperHalfClock FourHostOriginalFitSections QuadraticClockSameMeasurement
open scoped UpperHalfPlane MatrixGroups NNReal

/-- The next two definitions are literally the two right-hand sides of the
stock hyperbolic-area instance in Mathlib.Analysis.Complex.UpperHalfPlane.Measure;
named here to avoid recompiling the determinant/Jacobian proof of invariance. -/
abbrev upperBorel : MeasurableSpace ℍ := .comap UpperHalfPlane.coe inferInstance
attribute [local instance] upperBorel
private local instance : BorelSpace ℍ := ⟨borel_comap.symm⟩
/-- Hyperbolic area on the upper half-plane, with density `1 / im²` relative to planar area. -/
@[expose] def portArea : Measure ℍ :=
  (volume.comap UpperHalfPlane.coe).withDensity fun z =>
    ↑((1 / NNReal.mk z.im z.im_pos.le : ℝ≥0)^2)

/-- Four actual lift coordinates written in order source x,y then receiver x,y. -/
@[expose] def liftCoord (p : ℍ × ℍ) : Coord 4 := ![p.1.re,p.1.im,p.2.re,p.2.im]

private def coordL : (ℂ × ℂ) ≃ₗ[ℝ] Coord 4 where
  toFun z := ![z.1.re,z.1.im,z.2.re,z.2.im]
  invFun t := (⟨t 0,t 1⟩,⟨t 2,t 3⟩)
  left_inv z := by rcases z with ⟨⟨a,b⟩,⟨c,d⟩⟩; rfl
  right_inv t := by ext i; fin_cases i <;> rfl
  map_add' u v := by ext i; fin_cases i <;> rfl
  map_smul' a u := by
    ext i
    fin_cases i <;> first | exact Complex.smul_re a _ | exact Complex.smul_im a _

private theorem measEmb : MeasurableEmbedding UpperHalfPlane.coe :=
  UpperHalfPlane.isOpenEmbedding_coe.measurableEmbedding

private local instance : SFinite (volume.comap UpperHalfPlane.coe) := by
  have : IsFiniteMeasureOnCompacts (volume.comap UpperHalfPlane.coe) :=
    .comap' _ UpperHalfPlane.continuous_coe measEmb
  have : IsLocallyFiniteMeasure (volume.comap UpperHalfPlane.coe) := inferInstance
  exact inferInstance

private local instance : SFinite portArea := by
  unfold portArea
  infer_instance

private theorem coe_quasi :
    QuasiMeasurePreserving UpperHalfPlane.coe portArea (volume : Measure ℂ) := by
  have h1 : QuasiMeasurePreserving UpperHalfPlane.coe (volume.comap UpperHalfPlane.coe)
      (volume : Measure ℂ) := by
    refine ⟨measEmb.measurable.aemeasurable,?_⟩
    rw [measEmb.map_comap]
    exact Measure.restrict_le_self.absolutelyContinuous
  have h2 : QuasiMeasurePreserving id portArea (volume.comap UpperHalfPlane.coe) := by
    refine ⟨measurable_id.aemeasurable,?_⟩
    rw [Measure.map_id]
    exact withDensity_absolutelyContinuous _ _
  exact h1.comp h2

theorem native_hyperbolic_pair_lift_quasi (μ : Measure (Coord 4)) [IsAddHaarMeasure μ] :
    QuasiMeasurePreserving liftCoord (portArea.prod portArea) μ := by
  let L := coordL.toContinuousLinearEquiv
  have hl : QuasiMeasurePreserving L ((volume : Measure ℂ).prod volume) μ := by
    refine ⟨L.continuous.measurable.aemeasurable,?_⟩
    exact absolutelyContinuous_isAddHaarMeasure _ _
  exact hl.comp (coe_quasi.prodMap coe_quasi)

/-- All ordered native deck labels and all measured clocks simultaneously
for almost every pair with the literal source/receiver hyperbolic-area
density. The two possibly different quotient representatives are not
silently replaced by a single chosen pair. This is upstairs, before quotient. -/
theorem native_hyperbolic_pair_all_deck_measured (Γ : Subgroup PGL(2, ℝ)) [Countable Γ] :
    ∀ᵐ p ∂(portArea.prod portArea), ∀ (k : Fin 13 → Γ) (v : Coord 8) (y : Fin 13 → ℝ) (τ : ℝ),
      let g := fun j => (k j).val
      let X := fun j => nativeDist (g j)
      host v = liftCoord p → host v ∈ nativeDomain g → 0 ≤ v 7 → (∀ j, 0 ≤ y j) →
      (∀ j, rhs X j v = y j+v 7*(y j)^2) → 0 < Real.cosh (y 2)-Real.cosh (y 1) →
      (∀ n, outer (Real.cosh ∘ y) n=τ*middle (Real.cosh ∘ y) n) → sameFit X v y := by
  obtain ⟨N,_,h0,hs⟩ := all_deck_labels_measured_clock Γ (addHaar : Measure (Coord 4))
  have hP : ∀ᵐ p ∂(portArea.prod portArea), liftCoord p ∉ N :=
    (native_hyperbolic_pair_lift_quasi addHaar).ae
      (show ∀ᵐ x ∂(addHaar : Measure (Coord 4)), x ∉ N from compl_mem_ae_iff.mpr h0)
  filter_upwards [hP] with p hp
  intro k v y τ
  dsimp only
  intro hv hD
  exact hs k v y τ hD (by simpa only [hv] using hp)

end C179Analytic.MeasuredLiftHyperbolicArea
