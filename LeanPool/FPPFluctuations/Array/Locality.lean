/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Array.Defs
import LeanPool.FPPFluctuations.IsotropicVariance.Infra.TimeConstant.Mean

/-!
# Locality and translation covariance of square arrays

The product law is supported almost surely on arrays of good cells and is
invariant under lattice reindexing. Gluing transfers local agreement and
translation of arrays to the planar density. See `paper/growth.tex`, lines 132–138.
-/

public section

open IsotropicVariance IsotropicVariance.Paper MeasureTheory Set

namespace FPPFluctuations.Array

universe u

attribute [local instance] NoiseModel.measurableSpace NoiseModel.isProbabilityMeasure

/-- Almost every array has good contents at every coordinate. -/
theorem SquareArray.ae_good {N : NoiseModel.{u} 1} (A : SquareArray N) :
    ∀ᵐ ξ ∂(Measure.infinitePi fun _ : ℤ × ℤ => A.ν), ∀ i, ξ i ∈ A.goodCell := by
  refine ae_all_iff.mpr fun i => ?_
  exact (measurePreserving_eval_infinitePi (fun _ : ℤ × ℤ => A.ν) i).quasiMeasurePreserving.ae
    (mem_ae_iff.mpr A.ae_goodCell)

/-- The glued array has the prescribed noise law. -/
theorem SquareArray.measurePreserving_glue {N : NoiseModel.{u} 1} (A : SquareArray N) :
    MeasurePreserving A.glue (Measure.infinitePi fun _ : ℤ × ℤ => A.ν) N.P :=
  ⟨A.measurable_glue, A.map_glue⟩

/-- Translating the lattice indices preserves the product law. -/
theorem measurePreserving_arrayShift {Ξ : Type*} [MeasurableSpace Ξ] (ν : Measure Ξ)
    [IsProbabilityMeasure ν] (v : ℤ × ℤ) :
    MeasurePreserving (fun (ξ : ℤ × ℤ → Ξ) i => ξ (i - v))
      (Measure.infinitePi fun _ => ν) (Measure.infinitePi fun _ => ν) := by
  let e : (ℤ × ℤ) ≃ (ℤ × ℤ) :=
    { toFun := fun i => i + v
      invFun := fun i => i - v
      left_inv := fun i => add_sub_cancel_right i v
      right_inv := fun i => sub_add_cancel i v }
  have hshift : (fun (ξ : ℤ × ℤ → Ξ) i => ξ (i - v)) =
      MeasurableEquiv.piCongrLeft (fun _ => Ξ) e := by
    funext ξ i
    have hi : e (i - v) = i := sub_add_cancel i v
    simpa only [hi] using
      (MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ => Ξ) e ξ (i - v)).symm
  rw [hshift]
  exact ⟨(MeasurableEquiv.piCongrLeft (fun _ => Ξ) e).measurable,
    Measure.infinitePi_map_piCongrLeft (fun _ => ν) e⟩

/-- Agreement on the cells near a point forces agreement of the density there. -/
theorem SquareArray.density_eq_of_agree (X : Setting.{u} 1) (A : SquareArray X.toNoiseModel)
    {ξ ξ' : ℤ × ℤ → A.Ξ} (hξ : ∀ i, ξ i ∈ A.goodCell) (hξ' : ∀ i, ξ' i ∈ A.goodCell) (x : Pt 1)
    (h : ∀ i, (Metric.cthickening (1 / 4) (cell i) ∩ Metric.ball x (5 / 4)).Nonempty → ξ i = ξ' i) :
    X.ρ (A.glue ξ) x = X.ρ (A.glue ξ') x := by
  have hball : Metric.closedBall x 1 ⊆ Metric.ball x (5 / 4) :=
    Metric.closedBall_subset_ball (by norm_num)
  let E := (fun ω => X.ρ ω x) ⁻¹' {X.ρ (A.glue ξ) x}
  have hE : MeasurableSet[X.info (Metric.ball x (5 / 4))] E :=
    X.info_mono hball E (X.determined x (measurableSet_singleton _))
  exact ((A.insep ξ ξ' hξ hξ' _ Metric.isOpen_ball h E hE).mp
    (mem_singleton _)).symm

/-- Translating a good array translates its glued density. -/
theorem SquareArray.density_glue_shift (X : Setting.{u} 1) (A : SquareArray X.toNoiseModel)
    (v : ℤ × ℤ) {ξ : ℤ × ℤ → A.Ξ} (hξ : ∀ i, ξ i ∈ A.goodCell) (x : Pt 1) :
    X.ρ (A.glue fun i => ξ (i - v)) (latticeShift v x) = X.ρ (A.glue ξ) x := by
  rw [A.glue_shift v ξ hξ]
  exact X.covariant (latticeShift v) (Infra.TimeConstant.isProperRigidMotion_translation _)
    (A.glue ξ) x

end FPPFluctuations.Array
