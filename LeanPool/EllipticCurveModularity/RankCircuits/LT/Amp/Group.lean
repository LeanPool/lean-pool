/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.36.0 and Mathlib port.

module

public import LeanPool.EllipticCurveModularity.RankCircuits.XL.Auto.GL2Topology
public import Mathlib.MeasureTheory.Group.Measure

/-! # Amplitudes on a locally compact group -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.LT

open Filter Topology

open MeasureTheory
open XL.Auto

scoped instance unitsSecond (M : Type*) [Monoid M] [TopologicalSpace M]
    [SecondCountableTopology M] : SecondCountableTopology Mˣ := by
  have : SecondCountableTopology Mᵐᵒᵖ := MulOpposite.opHomeomorph.symm.secondCountableTopology
  exact Units.isEmbedding_embedProduct.isInducing.secondCountableTopology

scoped instance unitsBorel (M : Type*) [Monoid M] [TopologicalSpace M]
    [ContinuousMul M] [T2Space M] [LocallyCompactSpace M] [SecondCountableTopology M]
    [MeasurableSpace M] [BorelSpace M] : BorelSpace Mˣ where
  measurable_eq := by
    apply le_antisymm
    · rw [Units.instMeasurableSpace, BorelSpace.measurable_eq (α := M), ← measurable_iff_comap_le]
      exact Units.continuous_val.borel_measurable
    rw [borel_eq_generateFrom_isClosed]
    apply MeasurableSpace.generateFrom_le
    intro s hs
    change IsClosed s at hs
    obtain ⟨K,cK,eK⟩ := isSigmaCompact_univ (X := Mˣ)
    rw [← Set.univ_inter s, ← eK, Set.iUnion_inter]
    apply MeasurableSet.iUnion
    intro n
    refine ⟨Units.val '' (K n ∩ s), ?_, Set.preimage_image_eq _ Units.val_injective⟩
    exact (((cK n).inter_right hs).image Units.continuous_val).measurableSet

variable {R : Type*} [CommRing R] [TopologicalSpace R]

/-- The Borel σ-algebra on `GL₂(R)`. -/
scoped instance glMeasurable : MeasurableSpace (GL2 R) := borel _
scoped instance glBorel : BorelSpace (GL2 R) := ⟨rfl⟩

scoped instance glSecond [SecondCountableTopology R] : SecondCountableTopology (GL2 R) := by
  have : SecondCountableTopology (Matrix (Fin 2) (Fin 2) R) :=
    inferInstanceAs (SecondCountableTopology (Fin 2 → Fin 2 → R))
  have : SecondCountableTopology (Matrix.GeneralLinearGroup (Fin 2) R) :=
    unitsSecond (Matrix (Fin 2) (Fin 2) R)
  exact GL2.homeomorph.secondCountableTopology

scoped instance glLocal [IsTopologicalRing R] [T2Space R] [LocallyCompactSpace R] :
    LocallyCompactSpace (GL2 R) := by
  have : LocallyCompactSpace (Matrix (Fin 2) (Fin 2) R) :=
    inferInstanceAs (LocallyCompactSpace (Fin 2 → Fin 2 → R))
  apply GL2.homeomorph.locallyCompactSpace_iff.mpr
  exact inferInstanceAs (LocallyCompactSpace (Matrix (Fin 2) (Fin 2) R)ˣ)

/-! Scoped fun_prop tags. -/

attribute [scoped fun_prop] GL2.continuous_a GL2.continuous_b GL2.continuous_c
  GL2.continuous_d GL2.continuous_mat GL2.continuous_upper GL2.continuous_lower
  GL2.continuous_diagA GL2.continuous_diagD GL2.continuous_scalar GL2.continuous_det
  GL2.continuous_map

end OAI.NumberTheory.RankCircuits.LT
